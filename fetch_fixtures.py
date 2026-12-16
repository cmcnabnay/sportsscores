#!/usr/bin/env python3
"""
fetch_fixtures.py

Pulls match fixtures/results from Wikipedia tournament pages and writes
them into fixtures.json, which matches.html reads to show games for a
selected day.

Wikipedia doesn't use one consistent match layout across pages, so thisthisthis
supports three parsing strategies, selected per league via the "parser"
key in LEAGUES:

  - "vevent"    : tournament bracket pages using the hCard/vevent match-box
                  layout (team name in .fn, venue in .location) - e.g.
                  Rugby World Cup / Championship pages. Referees aren't
                  scraped even though the box markup also carries one.
  - "wikitable" : plain results tables (class="wikitable") with a header
                  row naming columns like Home/Away/Score/Venue/Referee -
                  handles rowspan cells (shared date/venue across rows)
                  and works regardless of column order.
  - "fivb_template": FIVB Volleyball Nations League pages, which use a
                  bespoke {{Vb res 12|...}} template with 3-letter country
                  codes rather than any table/microdata markup - parsed
                  from wikitext directly rather than rendered HTML.
  - "cfl_schedule": CFL team-season pages (e.g. "2026 Ottawa Redblacks
                  season"), which list one team's full schedule as
                  "vs./at. Opponent" rows rather than naming both teams.
                  There's no single Wikipedia page with every CFL match,
                  so this parser is fed one page per team (via the
                  "team_pages" config key) and only keeps each team's
                  home ("vs.") rows, so every match is captured exactly
                  once even though it appears on two different pages.
  - "scores365" / "sofascore": not Wikipedia at all - 365Scores' and
                  SofaScore's public JSON APIs (see the sections above
                  fetch_scores365_json/fetch_sofascore_json). Kickoff
                  instants come back already in UTC, so no timezone
                  guessing is needed the way it is for the Wikipedia-
                  sourced parsers above. Rugby union's club leagues and
                  European cups come from SofaScore, rugby internationals
                  from 365Scores (ESPN's API was used for these until
                  2026-09-26 but was too unreliable - repeated 403 blocks).

A league can fetch from more than one Wikipedia page (e.g. a tournament
split into "Southern Hemisphere Series" / "Northern Hemisphere Series"
articles) by setting "pages": [...] instead of "page": "..." in its
LEAGUES entry; results from each page are merged under the same league
key.

Separately, every run also checks a small set of single-team results -
currently Vélez Sarsfield (Argentina Liga Profesional) and Torpedo Moscow
(Russian First League) - without going through LEAGUES/fetch_and_parse
like every other league above (see the MATRIX_TEAMS config and
update_matrix_team_results() near the bottom of this file for why).
Both now come from 365Scores rather than their league's Wikipedia
results-matrix page (see update_matrix_team_results_scores365()) - that
page was fragile to parse and slow to get updated with new results/an
upcoming fixture's date-time. Each MATRIX_TEAMS
entry can also carry its own "standings" config (same page/groups/phases
shape as a LEAGUES entry's) - see update_matrix_league_standings(), called
right alongside update_matrix_team_results() for the same reason. Argentina
Liga Profesional's standings are split into Apertura/Clausura phases (each
with a Zone A/Zone B table), which matches.html's round-picker lets the
user switch between; the Russian First League's is a single flat table.

Usage:
    python3 fetch_fixtures.py                 # fetch every configured league
    python3 fetch_fixtures.py u20-jwc-2026     # fetch just one league
    python3 fetch_fixtures.py --list           # show configured league keys

Requires: beautifulsoup4
    pip install beautifulsoup4 --break-system-packages
"""

import argparse
import copy
import hashlib
import json
import re
import ssl
import sys
import time
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen
from zoneinfo import ZoneInfo

import truststore
_SSL_CONTEXT = truststore.SSLContext(ssl.PROTOCOL_TLS_CLIENT)

from bs4 import BeautifulSoup

OUTPUT_FILE = Path(__file__).parent / "fixtures.json"
print(OUTPUT_FILE)
API_URL = "https://en.wikipedia.org/w/api.php"
HEADERS = {"User-Agent": "fixtures-fetcher/1.0 (personal project; contact: cmcnabnay)"}

# Minimum gap between consecutive Wikipedia API requests, and retry/backoff
# settings for when a burst of requests (e.g. CFL's 9 team pages) still
# trips the rate limiter and gets a 429 back.
REQUEST_DELAY_SECONDS = 1.0
MAX_RETRIES = 5
_last_request_time = 0.0


def _throttled_urlopen(req):
    """urlopen wrapped with a minimum delay between calls and retry/backoff
    on HTTP 429 (Too Many Requests), so fetching many pages back-to-back
    (e.g. CFL's 9 team-season pages) doesn't just fail outright."""
    global _last_request_time
    for attempt in range(MAX_RETRIES):
        wait = REQUEST_DELAY_SECONDS - (time.monotonic() - _last_request_time)
        if wait > 0:
            time.sleep(wait)
        try:
            resp = urlopen(req, timeout=30, context=_SSL_CONTEXT)
            _last_request_time = time.monotonic()
            return resp
        except HTTPError as e:
            _last_request_time = time.monotonic()
            if e.code == 429 and attempt < MAX_RETRIES - 1:
                retry_after = e.headers.get("Retry-After") if e.headers else None
                backoff = float(retry_after) if retry_after else (2 ** attempt) * 2
                print(f"  ... rate limited (429), retrying in {backoff:.0f}s", file=sys.stderr)
                time.sleep(backoff)
                continue
            raise

# ---------------------------------------------------------------------------
# Add new tournaments here. `page` must be the exact Wikipedia article title
# (the part after /wiki/ in the URL, spaces as underscores). `parser` picks
# which strategy above to use; `year` is needed by the "wikitable" and
# "fivb_template" parsers when the page's date columns omit the year.
# ---------------------------------------------------------------------------
# Wikipedia's spelling of a URC club -> SofaScore's (urc-2026's fixture
# source), for the Wikipedia-sourced attendances and tables.
URC_WIKI_TO_SOFASCORE = {
    "Benetton": "Benetton Treviso",
    "Cardiff": "Cardiff Rugby",
    "Zebre Parma": "Zebre",
}

# Same idea for the EPCR pool-stage pages, which supply the Champions/
# Challenge Cup attendances (SofaScore, the fixture source, has no
# attendances). The pages use short/club spellings in some places and the
# full name in others - the pool 1-4 tables' "Ranking of non-top three
# teams" section is the worst, spelling Clermont and Stade Français
# differently from every rugbybox on the same page.
EPCR_WIKI_TO_SOFASCORE = {
    "Bath": "Bath Rugby",
    "Benetton": "Benetton Treviso",
    "Bordeaux Bègles": "Bordeaux Begles",
    "Cardiff": "Cardiff Rugby",
    "Castres": "Castres Olympique",
    "Clermont": "Clermont Auvergne",
    "Gloucester": "Gloucester Rugby",
    "Stade Français Paris": "Stade Francais Paris",
    "Toulouse": "Stade Toulousain",
    "Zebre Parma": "Zebre",
}

# EuroLeague's regular-season article -> SofaScore's club spellings, for
# the attendances the SofaScore feed doesn't carry. The page is faithful
# to each round's sponsor name (and has a couple of typos: "Meridanbet",
# "Panathianikos"), so several clubs need more than one entry. Baskonia's
# "Kosner Baskonia" spelling is already resolved by TEAM_NAME_ALIASES.
EUROLEAGUE_WIKI_NAMES = {
    "Armani Olimpia Milan": "Olimpia Milano",
    "Baskonia": "Baskonia Vitoria",
    "Beşiktaş": "Beşiktaş JK",
    "Beşiktaş Fuzul": "Beşiktaş JK",
    "Crvena zvezda Meridanbet": "KK Crvena zvezda",
    "Crvena zvezda Meridianbet": "KK Crvena zvezda",
    "Dubai Basketball": "BC Dubai",
    "FC Barcelona": "Barcelona",
    "FC Bayern Munich": "Bayern Munich",
    "Hapoel IBI Tel Aviv": "Hapoel Tel-Aviv",
    "LDLC ASVEL": "ASVEL Villeurbanne",
    "Maccabi Rapyd Tel Aviv": "Maccabi Tel Aviv",
    "Olympiacos": "Olympiacos BC",
    "Panathianikos AKTOR": "Panathinaikos BC",
    "Panathinaikos AKTOR": "Panathinaikos BC",
    "Partizan Mozzart Bet": "KK Partizan Mozzart Bet",
    "Žalgiris": "Kauno Žalgiris",
    "Žalgiris Kaunas": "Kauno Žalgiris",
}

# 365Scores' spellings of the European-cup basketball clubs -> the names this
# project already stores (and teams.json files logos under). These leagues
# came from SofaScore until 2026-12-16. Applied per league ("team_aliases"
# and the standings' "name_map") rather than through TEAM_NAME_ALIASES: a
# bare "Juventus", "Benfica" or "Split" is another club in another sport.
SCORES365_EURO_BASKETBALL_NAMES = {
    "AEK": "AEK BC",
    "ASP Promitheas Patras": "Promitheas Patras BC Vikos Cola",
    "Aek Larnaca": "AEK Larnaca B.C.",
    "Benfica": "SL Benfica",
    "Besiktas": "Beşiktaş JK",
    "Bnei Hertzliya": "Bnei Penlink Herzliya",
    "CSU Craiova": "SCM Universitatea Craiova",
    "Crvena Zvezda": "KK Crvena zvezda",
    "Denizli Basket": "Denizli Basket Spor Kulübü",
    "Dinamo Bucharest": "CS Dinamo București",
    "FC Porto": "Porto",
    "Fenerbahçe": "Fenerbahçe Tarfin",
    "Fribourg Olympic": "Fribourg Olympic Basket",
    "Galatasaray": "Galatasaray MCT Technic",
    "Genève Lions": "Lions de Genève pwd by Grand-Saconnex",
    "Hapoel Holon": "Hapoel Netanel Holon",
    "Hapoel Tel Aviv": "Hapoel Tel-Aviv",
    "Iraklis": "Iraklis BC",
    "Juventus": "Utenos Juventus",
    "KK Cibona Zagreb": "KK Cibona",
    "KK Igokea": "Igokea m:tel",
    "KK Partizan": "KK Partizan Mozzart Bet",
    "Kb Bashkimi": "KB Bashkimi",
    "Keravnos": "Keravnos Strovolou",
    "King Szczecin": "King Wilki Morskie Szczecin",
    "Kk Spartak Subotica": "KK Spartak Office Shoes",
    "Kolossos Rhodes": "Kolossos Rodou",
    "Korvpalliklubi Parnu": "BC Pärnu",
    "Levice": "Patrioti Levice",
    "Lokomotiv Plovdiv": "Lokomotiv Plovdiv 1926",
    "Manchester Giants": "Manchester Basketball",
    "Manisa Basket": "Biotekno Körfez Basket",
    "Mykonos": "AO Mykonou",
    "Mzt Skopje": "MZT Skopje Aerodrom",
    "Neftchi IK": "Neftchi BC",
    "Olympiacos": "Olympiacos BC",
    "Panathinaikos": "Panathinaikos BC",
    "Pardubice": "BK JIP Pardubice",
    "Peristeri": "Peristeri BC",
    "Prievidza": "BC Prievidza",
    "Rilski Sportist": "BC Rilski Sportist",
    "Rytas": "Rytas Vilnius",
    "Sabah Baku": "BC Sabah",
    "Salon Vilpas": "Salon Vilpas Vikings",
    "Slavia Praha": "SK Slavia Praha",
    "Split": "KK Split",
    "Szolnoki Olajbanyasz": "NHSZ-Szolnoki Olajbányász",
    "Szombathely": "Falco KC-Szombathely",
    "Tartu Ülikool": "Tartu Ülikool Maks & Moorits",
    "VEF Riga": "VEF Rīga",
    "Valmiera": "Valmiera Glass VIA",
    "Zalgiris Kaunas": "Kauno Žalgiris",
    "Zwolle Landstede": "Landstede Hammers",
}
_EURO_BASKETBALL_ALIASES = {k.lower(): v for k, v in SCORES365_EURO_BASKETBALL_NAMES.items()}

LEAGUES = {
    "u20-jwc-2026": {
        "name": "World Rugby Junior World Championship 2026",
        "page": "2026_World_Rugby_Junior_World_Championship",
        "sport": "rugby",
        "parser": "vevent",
        "completed": True,
        "utc_offset": 4,  # Georgia (GET), no DST
        "tag_sections": True,  # tags each match with its enclosing Pool/
                                # bracket (h3) and round (h4) headings, so
                                # matches.html can render pool tables and a
                                # knockout bracket, not just a flat list
        "standings": {
            "page": "2026_World_Rugby_Junior_World_Championship",
            # However many pools exist this year (Pool A, Pool B, ...) -
            # each gets its own heading, so grab all of them rather than
            # hardcoding a count.
            "auto_groups": {"heading_pattern": r"^Pool_[A-Za-z0-9]+$"},
        },
    },
    "nations-championship-2026": {
        "name": "Rugby Nations Championship 2026",
        "pages": [
            "2026_Nations_Championship_Southern_Hemisphere_Series",
            "2026_Nations_Championship_Northern_Hemisphere_Series",
            # Finals weekend (Twickenham, 27-29 Nov): 1st v 1st, 2nd v 2nd, ...
            # between the two conferences, one rugbybox per placing match.
            "2026_Nations_Championship_Finals",
        ],
        "sport": "rugby",
        "parser": "rugbybox",
        "completed": True,
        # no utc_offset needed - each match states its own UTC offset directly
        "standings": {
            # The two conference tables live on the old parent page (the
            # "Championship division: Tables" section), even though
            # fixtures themselves moved to the two Series sub-articles.
            "page": "2026_Nations_Championship",
            "groups": [
                {"label": "Northern Hemisphere", "heading_id": "Northern_Hemisphere"},
                {"label": "Southern Hemisphere", "heading_id": "Southern_Hemisphere"},
            ],
        },
    },
    "nations-cup-2026": {
        "name": "World Rugby Nations Cup 2026",
        "completed": True,  # retired 2026-11-24 - final round played 21 Nov
        # Same story as Nations Championship above: the real per-match
        # kickoff times live on the two regional-series pages, not the
        # old bare summary page.
        "pages": [
            "2026_World_Rugby_Nations_Cup_Americas-Pacific_Series",
            "2026_World_Rugby_Nations_Cup_European-African-Asian_Series",
        ],
        "sport": "rugby",
        "parser": "rugbybox",
        # The two series pages list every game, so a stored unplayed game they
        # no longer list was moved (games swapped weeks once real kickoffs
        # were published, leaving 12 untimed copies) - see full_season in run().
        "full_season": True,
        # no utc_offset needed - each match states its own UTC offset directly
        "standings": {
            "page": "2026_World_Rugby_Nations_Cup",
            "groups": [
                {"label": "Americas-Pacific", "heading_id": "Americas-Pacific_pool"},
                {"label": "European-African-Asian", "heading_id": "European-African-Asian_pool"},
            ],
        },
    },
    "pacific-nations-cup-2026": {
        "name": "World Rugby Pacific Nations Cup 2026",
        "page": "2026_World_Rugby_Pacific_Nations_Cup",
        "sport": "rugby",
        # Tournament finished 
        "completed": True,
        "parser": "rugbybox",
        # no utc_offset needed - each match states its own UTC offset directly
        # No group/pool stage this edition - straight to a 4-team knockout
        # (Semi-finals -> Grand Final, plus a Third place play-off), so
        # there's no separate standings table to fetch.
        #
        # The page's "==Bracket==" section holds a {{Round4-with third}}
        # template purely for the tree diagram - it carries no scores of
        # its own (see the pipe-delimited "|date-place|team1|score1|team2|
        # score2" rows there, e.g. the Final/Third-place rows leaving
        # score1/score2 blank even once a semi-final's already been
        # played). The actual per-match date/time/score/venue lives in the
        # "==Matches==" section's own {{rugbybox}} boxes, one per named
        # round heading - so, same as Currie Cup above, read those
        # headings directly with the normal rugbybox parser instead of
        # trying to parse Round4-with third for results. See
        # build_headed_playoff_rounds()/fetch_playoffs_bracket().
        "playoffs": {
            # Order matters: Final must directly follow Semi-finals so
            # matches.html draws the normal semis->final connector, and
            # Third place play-off must come right after Final so it gets
            # stacked below it (unconnected) rather than drawn as its own
            # connected column - see build_headed_playoff_rounds()'s
            # "standalone" handling.
            "rounds": [
                {"heading": "Semi-finals", "label": "Semi-finals"},
                {"heading": "Grand Final", "label": "Final"},
                {"heading": "Third place play-off", "label": "Third place play-off", "standalone": True},
            ],
        },
    },
    "currie-cup-2026": {
        "name": "Currie Cup Premier Division 2026",
        "page": "2026_Currie_Cup_Premier_Division",
        "sport": "rugby",
        "completed": True,
        "parser": "rugbybox2",
        "utc_offset": 2,  # South Africa Standard Time (SAST), no DST -
                          # always used directly rather than via
                          # guess_utc_offset(), see parse_rugbybox2_matches.
        "standings": {
            "page": "2026_Currie_Cup_Premier_Division",
            "groups": [
                {"label": "Premier Division", "heading_ids": ["Standings", "Table"]},
            ],
        },
        # No *TeamBracket template on this page - the knockout matches
        # (set by regular-season standings, not a published bracket) are
        # just {{Rugbybox collapsible2}} boxes under their own "=== Semi
        # Finals ===" / "=== Final ===" headings, same as every other
        # round. build_headed_playoff_rounds() reads those two sections
        # directly with the normal rugbybox2 parser instead of looking
        # for a bracket template. See fetch_playoffs_bracket().
        "playoffs": {
            "rounds": [
                {"heading": "Semi Finals", "label": "Semifinals"},
                {"heading": "Final", "label": "Final"},
            ],
        },
    },
    "npc-2026": {
        "name": "2026 National Provincial Championship",
        "page": "2026_Hilux_NPC",
        "sport": "rugby",
        "completed": True,  # retired 2026-10-31 - season over
        "parser": "rugbybox3",
        # no utc_offset needed - each match's time field states its own
        # NZST/NZDT label directly, read per-match in parse_rugbybox3_matches
        "standings": {
            "page": "2026_Hilux_NPC",
            "groups": [
                {"label": "Standings", "heading_ids": ["Standings", "Table"]},
            ],
        },
        # Confirmed from the page's own wikitext: "==Play-offs==" holds a
        # single {{8TeamBracket}} template (Quarter-finals -> Semi-finals
        # -> Final). Teams are {{Rut|Team}} templates, unwrapped by
        # clean_bracket_team() via _BRACKET_WRAPPER_TEMPLATES; a not-yet-
        # decided slot is an empty {{Rut|}} and comes out as team=None
        # (shown as TBD). See fetch_playoffs_bracket().
        "playoffs": {},
    },
    "internationals-2026": {
        "name": "Rugby Internationals 2026",
        "sport": "rugby",
        # 365Scores files test matches under several competitions rather
        # than one - Friendly International (6194) carries most 2026 tests
        "parser": "scores365",
        "scores365_competition_id": "6194",
        "scores365_min_date": "2026-01-01",
        "scores365_max_date": "2026-12-31",
    },
    # --- SofaScore-sourced rugby union leagues (see the SofaScore section
    # above fetch_sofascore_json). Tournament id = SofaScore's
    # "unique-tournament" id, season id = its "26/27" season. Bump the
    # season id (and key/name) when 2027-28 starts. 365Scores was checked
    # first: it has no URC data at all, hadn't loaded either European cup,
    # only exposes the current round of Premiership/Top 14 games, and its
    # Top 14 table is still last season's (it has no Premiership table).
    "top14-2026": {
        "name": "French Top 14 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sofascore_tournament_id": 420,
        "sofascore_season_id": 98426,
        # SofaScore event pages don't expose a venue for rugby, but each
        # club's /team/{id} record carries its home stadium - fill venues
        # from those (see fill_team_venues).
        "team_venues_from_sofascore": True,
        "standings": {
            "sofascore_tournament_id": 420,
            "sofascore_season_id": 98426,
            "zones": [
                (1, 2, "#BBF3BB", "Semi-finals and European Champions Cup"),
                (3, 6, "#CCF9CC", "Qualifying finals and European Champions Cup"),
                (7, 8, "#BBF3FF", "European Champions Cup"),
                (9, 12, "#F8F9FA", "Challenge Cup"),
                (13, 13, "#FFCCCC", "Relegation play-off"),
                (14, 14, "#FFBBBB", "Relegated to Pro D2"),
            ],
        },
    },
    "prod2-2026": {
        "name": "French Pro D2 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sofascore_tournament_id": 1147,  # "France - Pro D2" on SofaScore
        "sofascore_season_id": 98440,
        "team_venues_from_sofascore": True,
        "standings": {
            "sofascore_tournament_id": 1147,
            "sofascore_season_id": 98440,
            "zones": [
                (1, 2, "#D9FFEB", "Semi-final promotion playoff place"),
                (3, 6, "#CCCCFF", "Quarter-final promotion playoff place"),
                (15, 15, "#FFCCCC", "Relegation play-off"),
                (16, 16, "#FFBBBB", "Relegation to Nationale"),
            ],
        },
    },
    "premiership-2026": {
        "name": "Gallagher Premiership 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sofascore_tournament_id": 424,  # "Prem Rugby" on SofaScore
        "sofascore_season_id": 99544,
        "standings": {"sofascore_tournament_id": 424, "sofascore_season_id": 99544},
    },
    "championship-2026": {
        # England's second tier (branded "Champ Rugby" since 2024).
        "name": "RFU Championship 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sofascore_tournament_id": 1323,  # "Champ Rugby"/"RFU Championship" on SofaScore
        "sofascore_season_id": 99546,
        "team_venues_from_sofascore": True,
        # Wikipedia's match boxes carry venues (and attendances) for the
        # rounds played so far; the source's own season feed has no venue.
        "attendance_page": {
            "page": "2026–27 Champ Rugby",
            "parser": "rugbybox3",
            "name_map": {
                "Ampthill": "Ampthill RUFC",
                "Amphilll": "Ampthill RUFC",  # page typo
                "Blackheath": "Blackheath Rugby",
                "Caldy": "Caldy RFC",
                "Cadly": "Caldy RFC",  # page typo
                "Chinnor": "Chinnor",
                "Cornish Pirates": "Cornish Pirates",
                "Coventry": "Coventry Rugby",
                "Doncaster": "Doncaster Knights",
                "Doncaster Knights": "Doncaster Knights",
                "Ealing Trailfinders": "Ealing Trailfinders",
                "Hartpury": "Hartpury College",
                "Nottingham": "Nottingham",
                "Richmond": "Richmond",
                "Rotherham Titans": "Rotherham Titans",
                "Worcester Warriors": "Worcester Warriors",
            },
        },
        # SofaScore has no venue record for four Championship clubs;
        # these are their home grounds from the season article's table.
        "team_venues": {
            "Blackheath Rugby": "Well Hall",
            "Caldy RFC": "Paton Field",
            "Chinnor": "Kingsey Road",
            "Nottingham": "Lady Bay Sports Ground",
        },
        "standings": {
            "sofascore_tournament_id": 1323,
            "sofascore_season_id": 99546,
            "zones": [
                (1, 2, "#BBF3BB", "Play-off semi-finals"),
                (3, 6, "#DDFCDD", "Play-off quarter-finals"),
                (12, 13, "#FFDDDD", "Relegation play-off"),
                (14, 14, "#FFBBBB", "Relegated"),
            ],
        },
    },
    "urc-2026": {
        "name": "United Rugby Championship 2026-27",
        "sport": "rugby",
        # Fixtures from SofaScore (it has kickoff times), but attendances
        # and every table from Wikipedia (SofaScore has neither the
        # attendances nor the four regional shield tables).
        "parser": "sofascore",
        "sofascore_tournament_id": 419,
        "sofascore_season_id": 98406,
        "attendance_page": {
            "page": "2026–27_United_Rugby_Championship",
            "parser": "rugbybox2",
            "name_map": URC_WIKI_TO_SOFASCORE,
        },
        # The page's {{rugbybox collapsible2}} dates have no year
        # ("25 September") - see parse_season_day_month.
        "season_start_year": 2026,
        "standings": {
            "page": "2026–27_United_Rugby_Championship",
            "groups": [
                {
                    # "Tab · Group" labels - matches.html shows one tab
                    # per prefix (its round-picker), so the main table and
                    # the shields get a tab each.
                    "label": "League table · Table",
                    "heading_id": "URC_league_standings",
                    "legend": {
                        "#BBF3BB": "Champions Cup and knockout stage",
                        "white": "Challenge Cup",
                    },
                },
            ],
            "split_template": {
                "template": "2026–27 United Rugby Championship Regional Shield tables",
                "label_prefix": "Regional shields",
            },
            "name_map": URC_WIKI_TO_SOFASCORE,
            "bonus_points": True,
        },
    },
    "champions-cup-2026": {
        "name": "European Rugby Champions Cup 2026-27",
        "sport": "rugby",
        # Fixtures, scores and the four pool tables from SofaScore. The
        # pool-stage Wikipedia article supplies what SofaScore doesn't:
        # per-match attendances, and the "Ranking of non-top three teams"
        # table that decides the last eight knockout places (it aggregates
        # the 4th/5th/6th-placed clubs from all four pools and has no
        # SofaScore equivalent).
        "parser": "sofascore",
        "sofascore_tournament_id": 401,
        "sofascore_season_id": 98417,
        "attendance_page": {
            "page": "2026–27 European Rugby Champions Cup pool stage",
            "parser": "rugbybox_club",
            "name_map": EPCR_WIKI_TO_SOFASCORE,
        },
        "standings": {
            "sofascore_tournament_id": 401, 
            "sofascore_season_id": 98417,
            "zones": [
                (1, 3, "#BBF3BB", "Champions Cup round of 16"),
                (4, 6, "#FFFFCC", "Champions Cup or Challenge Cup round of 16 based on table points among non-top-three teams"),
            ],
            "name_map": EPCR_WIKI_TO_SOFASCORE,
            "extra_groups": [
                {
                    # Not on SofaScore at all - scraped from the season
                    # article's own section. Its 12 rows are already in
                    # rank order, so colour them by position (the table's
                    # own Module:Sports table colours aren't scrapeable,
                    # and they're a different green/yellow to the pools
                    # anyway).
                    "label": "Ranking of non-top three teams",
                    "page": "2026–27 European Rugby Champions Cup",
                    "heading_id": "Ranking_of_non-top_three_teams",
                    "zones": [
                        (1, 4, "#BBF3BB", "Champions Cup round of 16"),
                        (5, 8, "#FFFFCC", "Challenge Cup round of 16"),
                    ],
                },
            ],
        },
    },
    "challenge-cup-2026": {
        "name": "European Rugby Challenge Cup 2026-27",
        "sport": "rugby",
        # Fixtures/scores from SofaScore, attendances from the pool-stage
        # Wikipedia article (SofaScore has no attendances).
        "parser": "sofascore",
        "sofascore_tournament_id": 752,
        "sofascore_season_id": 98408,
        "attendance_page": {
            "page": "2026–27 EPCR Challenge Cup pool stage",
            "parser": "rugbybox_club",
            "name_map": EPCR_WIKI_TO_SOFASCORE,
        },
        "standings": {
            "sofascore_tournament_id": 752, 
            "sofascore_season_id": 98408,
            "zones": [
                (1, 3, "#BBF3BB", "Home round of 16"),
                (4, 4, "#FFFFCC", "Away round of 16"),
            ],
        },
    },
    # World Rugby's top-tier sevens series: 9 two/three-day events, 29 Nov
    # 2026 (Dubai) - 30 May 2027 (Bordeaux). SofaScore calls the 2026-27
    # season "SVNS 2027" and adds each day's games only once that day's
    # draw is set, so knockout games appear as the pools finish. Team names
    # come as "Fiji 7s" etc. - "sevens": True maps them onto the plain
    # national names teams.json already has flags for (see
    # sevens_team_name). Standings deliberately do NOT come from SofaScore:
    # "svns" below drives update_svns_standings() - a "Series" tab with the
    # series points table from Wikipedia, plus one tab per leg whose pool
    # tables and Cup / 5th-place brackets are built here from the results
    # (Wikipedia's per-leg tables are too unreliable to copy).
    "svns-2027": {
        "name": "SVNS 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sevens": True,
        "sofascore_tournament_id": 10055,  # "World Rugby Sevens World Series"
        "sofascore_season_id": 107538,     # "SVNS 2027"
        "svns": {
            "series_page": "2026–27_SVNS",
            # Each leg: "label" is the tab name (the city, as the series
            # table's column headers put it); "start"/"end" are the local
            # match days, used to tell one leg's games from the next.
            # "pools" (team names as the matches store them) is only set by
            # hand when the leg's Wikipedia page doesn't exist yet - other
            # legs read pool membership off "page" once it lists the pools.
            # The last three legs are the 12-team Grand Finals (3 pools);
            # their pools get tables, but brackets are only built for the
            # 8-team 2 x 4 format.
            "legs": [
                {"label": "Dubai", "page": "2026_Dubai_Sevens",
                 "start": "2026-11-28", "end": "2026-11-29", "venue": "The Sevens Stadium, Dubai",
                 "pools": {
                     "Pool A": ["Argentina", "South Africa", "Australia", "United States"],
                     "Pool B": ["Fiji", "France", "Spain", "New Zealand"],
                 }},
                {"label": "Cape Town", "page": "2026_South_Africa_Sevens",
                 "start": "2026-12-05", "end": "2026-12-06", "venue": "DHL Stadium, Cape Town",
                 "pools": {
                     "Pool A": ["New Zealand", "France", "Fiji", "United States"],
                     "Pool B": ["South Africa", "Australia", "Argentina", "Spain"],
                 }},
                {"label": "Singapore", "page": "2027_Singapore_Sevens",
                 "start": "2027-01-30", "end": "2027-01-31", "venue": "National Stadium, Singapore"},
                {"label": "Perth", "page": "2027_Australia_Sevens",
                 "start": "2027-02-06", "end": "2027-02-07", "venue": "HBF Park, Perth"},
                {"label": "Vancouver", "page": "2027_Canada_Sevens",
                 "start": "2027-03-06", "end": "2027-03-07", "venue": "BC Place, Vancouver"},
                {"label": "New York", "page": "2027_USA_Sevens",
                 "start": "2027-03-13", "end": "2027-03-14", "venue": "Sports Illustrated Stadium, Harrison"},
                {"label": "Hong Kong", "page": "2027_Hong_Kong_Sevens",
                 "start": "2027-04-09", "end": "2027-04-11", "venue": "Kai Tak Sports Park, Hong Kong"},
                {"label": "Valladolid", "page": "2027_Spain_Sevens",
                 "start": "2027-05-21", "end": "2027-05-23", "venue": "José Zorrilla Stadium, Valladolid"},
                {"label": "Bordeaux", "page": "2027_France_Sevens",
                 "start": "2027-05-28", "end": "2027-05-30", "venue": "Stade Atlantique, Bordeaux"},
            ],
        },
    },
    # SVNS 3 (third tier, one Dubai event 27-28 Nov 2026 alongside SVNS
    # Dubai): SofaScore has the men's tour as unique-tournament 36222, but as of 2026-11-27 only the January 2026 edition (season
    # 98756) exists there - no 2027 season yet, and 365Scores and Wikipedia
    # carry no SVNS 3 games either. Add an "svns3-2027" entry here (same
    # shape as svns-2027 above) once SofaScore creates the season.
    "rugby-europe-trophy-2026": {
        # Rugby Europe's second tier of national teams (below the
        # Championship), played November-April.
        "name": "Rugby Europe Trophy 2026-27",
        "sport": "rugby",
        "parser": "sofascore",
        "sofascore_tournament_id": 25920,
        "sofascore_season_id": 104710,
        "attendance_page": {
            "page": "2026–27 Rugby Europe Trophy",
            "parser": "rugbybox",
            # The page's {{ru|CODE}} sides come out as bare codes from
            # parse_rugbybox_matches() when RUGBY_COUNTRY_CODES doesn't
            # cover them; map the six to SofaScore's full country names.
            "name_map": {
                "CZE": "Czech Republic",
                "DEN": "Denmark",
                "GER": "Germany",
                "LTU": "Lithuania",
                "MLT": "Malta",
                "SWE": "Sweden",
            },
        },
        "standings": {
            "sofascore_tournament_id": 25920,
            "sofascore_season_id": 104710,
            # SofaScore returns the same six rows twice: the current
            # season's table and the two-year aggregate used for
            # promotion/relegation. Only the season table is shown.
            "ignore_groups": ["2 Year Table"],
            # The page's own qualification colours (Module:Sports table's
            # result1 = C, result4 = RPO, result5/6 = R): one champion
            # into the promotion play-off, one into the relegation
            # play-off, the bottom two relegated to the Conference.
            "zones": [
                (1, 1, "#ccffcc", "Champions and advances to Promotion play-off"),
                (4, 4, "#ffcccc", "Advances to Relegation play-off"),
                (5, 6, "#FFBBBB", "Relegated to Rugby Europe Conference"),
            ],
        },
    },
    "nrl-2026": {
        "name": "NRL 2026",
        "page": "2026_NRL_season_results",
        "sport": "rugby-league",
        "parser": "wikitable",
        "year": 2026,
        "completed": True,
        # The page: "All times are listed in AEST (UTC+10)" - and it means
        # it year-round (the 4 Oct grand final, a 7:30pm AEDT kickoff, is
        # listed as 18:30), including Warriors/Auckland and Las Vegas games.
        # Australia/Brisbane = AEST with no DST. No venue overrides.
        "page_timezone": "Australia/Brisbane",
        "utc_offset": 10,  # fallback for the finals page (rugbyleaguebox), whose
                           # rows state their own zone anyway (AEST / NZST)
        "standings": {
            # From the page's own wikitext:
            #   ==Ladder==
            #   {{NRL2026Ladder}}
            # i.e. the season page's "Ladder" section is a bare
            # transclusion - the actual table data lives entirely on
            # Template:NRL2026Ladder, not on the season page itself.
            # Fetching that template page directly (see the "template"
            # key - tried before any heading_ids fallback below) sidesteps
            # any heading-rendering quirk on the season page entirely.
            "page": "2026_NRL_season",
            "groups": [
                {
                    "label": "Ladder",
                    "template": "NRL2026Ladder",
                    "heading_ids": ["Ladder", "Table"],
                }
            ],
        },
        # NRL's season page carries its own official per-club attendance
        # table (==Attendances== -> ===Club figures===: Team/Games/Total/
        # Average/...). Use it directly instead of computing attendance
        # from individual match records - it already excludes Magic Round
        # home games from each club's Games figure (Wikipedia marks this
        # with a footnote asterisk on the number itself), which a naive
        # "count every home fixture" computation over fixtures.json can't
        # replicate without separately knowing which fixtures were Magic
        # Round. If the heading has drifted, fetch_attendance_table()
        # falls back to a page-wide scan for a same-shaped table.
        "attendance_table": {
            "page": "2026_NRL_season",
            "heading_ids": ["Club_figures", "Attendances"],
        },
        # Confirmed from the page's own wikitext: "==Finals series==" holds
        # a {{8TeamBracket-PagePlayoff}} template. fetch_playoffs_bracket()'s
        # auto-detect regex only looks for "\d+TeamBracket" (matches up to
        # the "-PagePlayoff" suffix), and find_templates() matches by
        # "{{8TeamBracket" prefix regardless of what follows, so this
        # doesn't need an explicit "template" override - just the heading,
        # since the page calls it "Finals series" rather than the default
        # "Play-offs". NOTE: the finals bracket here isn't a straight
        # single-elimination tree (a 1v4 loser drops to the semis rather
        # than being eliminated, etc.) - build_bracket_rounds() just pairs
        # each round's slots in order and has no notion of that shape, so
        # the Playoffs tab bracket is best-effort. The per-match dates/
        # scores/venues that matter for the Fixtures tab come from the
        # separate results wikitable via parse_wikitable_matches() same as
        # every other round - NOT from this bracket template, which the
        # page leaves at "TBD" until each round is actually reached.
        "playoffs": {
            "heading": "Finals series",
        },
        # The season-results page's own "Finals series" table (used just
        # above for the Playoffs-tab bracket) sits on a stale placeholder
        # score - even a literal "-" - well after a final has actually
        # been played, because Wikipedia editors write the real result up
        # on this separate {{main|2026 NRL finals series}} sub-article
        # first and don't necessarily go back to sync the summary table on
        # this page in step. Reading that sub-article directly, via its
        # own {{rugbyleaguebox}} templates, is what actually keeps finals
        # scores current - see parse_rugbyleaguebox_matches.
        "extra_pages": [
            {"page": "2026_NRL_finals_series", "parser": "rugbyleaguebox"},
        ],
    },
    "super-league-2026": {
        "name": "Super League Rugby 2026",
        "page": "2026_Super_League_season_results",
        "sport": "rugby-league",
        "parser": "wikitable",
        "year": 2026,
        "completed": True,
        # The page: "All times (including matches played in France and the
        # USA) are UK local time; GMT until 29 March, BST thereafter" - so
        # Europe/London with DST, and no venue overrides.
        "page_timezone": "Europe/London",
        "standings": {
            # Confirmed from the page's own wikitext:
            #   == Table ==
            #   {{2026 Super League regular season table}}
            # Same story as NRL above - the table itself lives entirely
            # on the Template: page, not the season page, so that's
            # fetched directly rather than relying on the season page's
            # rendered HTML.
            "page": "2026_Super_League_season",
            "groups": [
                {
                    "label": "Table",
                    "template": "2026 Super League regular season table",
                    "heading_ids": ["Table", "League_table"],
                }
            ],
        },
        # Confirmed from the page's own wikitext: "==Play-offs==" ->
        # "===Team bracket===" holds a {{6TeamBracket}} template (this
        # page, not the "_season_results" fixtures page, so "page" is
        # given explicitly here) - auto-detected fine by
        # fetch_playoffs_bracket()'s "\d+TeamBracket" regex, no "template"
        # override needed. See fetch_playoffs_bracket().
        "playoffs": {
            "page": "2026_Super_League_season",
            "heading": "Team bracket",
        },
    },
    "rlwc-2026": {
        "name": "Rugby League World Cup 2026",
        "sport": "rugby-league",
        "completed": True,  # retired 2026-11-22 - final played 15 Nov
        # SofaScore "World Cup" (unique-tournament 431), season "World Cup
        # 2026". Its two tables are "Group A" and "Group B and C"; the
        # knockout games should appear as extra events once they're drawn.
        "parser": "sofascore",
        "sofascore_tournament_id": 431,
        "sofascore_season_id": 87548,
        # SofaScore has no attendances - copied from the Wikipedia page's
        # {{rugbyleaguebox}} templates (team names resolved from {{rl|..}}
        # codes match SofaScore's spelling, so no name_map is needed).
        "attendance_page": {
            "page": "2026_Men's_Rugby_League_World_Cup",
            "parser": "rugbyleaguebox",
        },
        # Top two of Group A and top two of the combined Group B and C
        # table go through to the semi-finals - zones apply per table.
        "standings": {
            "sofascore_tournament_id": 431,
            "sofascore_season_id": 87548,
            "zones": [(1, 2, "#BBF3BB", "Advance to knockout stage")],
        },
        # SofaScore has no bracket, so the Playoffs tab is read off the
        # {{Round4}} template in the "==Bracket==" section of Wikipedia's
        # knockout-stage sub-article (the main page only {{#lst:}}-
        # transcludes it, so there's nothing to parse there). See
        # parse_round_template().
        "playoffs": {
            "page": "2026_Men's_Rugby_League_World_Cup_knockout_stage",
            "heading": "Bracket",
            "template": "Round4",
            "year": 2026,
            "name": "Rugby League World Cup 2026 · Knockout stage",
        },
    },
    "afle-2026": {
        "name": "American Football League Europe 2026",
        "page": "2026_American_Football_League_Europe_season",
        "sport": "american-football",
        "parser": "wikitable",
        "year": 2026,
        "completed": True,
        "utc_offset": 2,  # Central European Summer Time
        # This page's results table is headed "Home"/"Away" but the actual
        # on-page convention for this sport lists Away team first, Home
        # team second (i.e. what's under "Home" is really the away side) -
        # see the swap_home_away handling in parse_wikitable_matches.
        "swap_home_away": True,
        "standings": {
            "page": "2026_American_Football_League_Europe_season",
            "groups": [
                {"label": "North/West Division", "heading_id": "North/West_Division"},
                {"label": "South/East Division", "heading_id": "South/East_Division"},
                {"label": "League Wide", "heading_id": "League_Wide"},
            ],
        },
        # Confirmed from the page's own wikitext: "== Play-offs ==" holds a
        # single {{4TeamBracket}} template (Semifinals -> Gold Bowl). See
        # fetch_playoffs_bracket().
        "playoffs": {},
    },
    "efa-2026": {
        "name": "European Football Alliance 2026",
        "page": "2026_European_Football_Alliance_season",
        "sport": "american-football",
        "parser": "wikitable",
        "year": 2026,
        "completed": True,
        "utc_offset": 2,  # Central European Summer Time
        # Same Away-team-first convention as AFLE - see afle-2026's comment.
        "swap_home_away": True,
        "standings": {
            # Confirmed from the page's own wikitext:
            #   ===Standings===
            #   {{2026 European Football Alliance standings}}
            # Same story as NRL/Super League above.
            "page": "2026_European_Football_Alliance_season",
            "groups": [
                {
                    "label": "Standings",
                    "template": "2026 European Football Alliance standings",
                    "heading_ids": ["Standings", "Table", "League_table"],
                }
            ],
        },
        # Same "== Play-offs ==" / {{4TeamBracket}} shape as afle-2026
        # above (BIG4 -> EFA Championship Game). See fetch_playoffs_bracket().
        "playoffs": {},
    },
    "fivb-nations-league-2026": {
        "name": "FIVB Men's Volleyball Nations League 2026",
        "page": "2026_FIVB_Men's_Volleyball_Nations_League",
        "sport": "volleyball",
        "parser": "fivb_template",
        "year": 2026,
        "completed": True,
        # no single utc_offset - each pool states its own timezone in the
        # wikitext ("All times are ... (UTC-04:00)"), parsed per-match
        "standings": {
            "page": "2026_FIVB_Men's_Volleyball_Nations_League",
            "groups": [{"label": "Preliminary Round", "heading_id": "Ranking"}],
        },
    },
    "cfl-2026": {
        "name": "CFL 2026",
        "sport": "canadian-football",
        "completed": True,  # retired 2026-11-22 - Grey Cup played 15 Nov
        "parser": "cfl_schedule",
        "year": 2026,
        # Kickoff times on these pages carry their own zone abbreviation
        # (EDT/CDT/MDT/PDT), which the parser reads per-row, so this is
        # only a fallback for the rare row where that's missing.
        "utc_offset": -4,
        # No single Wikipedia page lists every CFL game, so this is
        # fetched from each team's own season page instead. Only that
        # team's home ("vs.") rows are kept from each page, so every
        # match ends up in the list exactly once.
        "team_pages": {
            "2026_Saskatchewan_Roughriders_season": "Saskatchewan Roughriders",
            "2026_Edmonton_Elks_season": "Edmonton Elks",
            "2026_Calgary_Stampeders_season": "Calgary Stampeders",
            "2026_Winnipeg_Blue_Bombers_season": "Winnipeg Blue Bombers",
            "2026_BC_Lions_season": "BC Lions",
            "2026_Montreal_Alouettes_season": "Montreal Alouettes",
            "2026_Hamilton_Tiger-Cats_season": "Hamilton Tiger-Cats",
            "2026_Toronto_Argonauts_season": "Toronto Argonauts",
            "2026_Ottawa_Redblacks_season": "Ottawa Redblacks",
        },
        "standings": {
            # Each division is its OWN template - confirmed to exist as
            # separate pages, Template:2026 CFL West Division standings
            # and Template:2026 CFL East Division standings - unlike NRL/
            # Super League/EFA above there's no need to distinguish them
            # by position under a shared heading; each is fetched by its
            # own template name directly, which is unambiguous.
            "page": "2026_CFL_season",
            "groups": [
                {
                    "label": "West Division",
                    "template": "2026 CFL West Division standings",
                    "heading_ids": ["Standings", "Division_standings", "Table"],
                    "position": 0,
                },
                {
                    "label": "East Division",
                    "template": "2026 CFL East Division standings",
                    "heading_ids": ["Standings", "Division_standings", "Table"],
                    "position": 1,
                },
            ],
        },
        # Confirmed from the page's own wikitext: "==Postseason==" ->
        # "===Bracket===" holds a {{8TeamBracket|byes=1}} template -
        # Division semi-finals (RD1 slots 3/4 and 7/8 only; the division
        # winners get byes straight into RD2) -> Division finals -> Grey
        # Cup. Seeds are division-style ("E2", "W4"), and each RD label
        # carries its own date ("October 31:<br>Division semi-finals"),
        # read by split_bracket_round_label(). See fetch_playoffs_bracket().
        #
        # "insert_matches": each bracket game with both teams known is
        # added to `matches` if the team pages haven't supplied it - see
        # insert_playoff_matches(). That's what keeps the postseason
        # flowing in: a team whose regular-season home games are all
        # scored is otherwise never re-fetched, so e.g. Montreal's East
        # Final row would never be read off its page.
        "playoffs": {
            "page": "2026_CFL_season",
            "heading": "Bracket",
            "name": "CFL 2026 · Playoffs",
            "insert_matches": True,
        },
    },
    # --- FIBA World Cup 2027 qualification standings -----------------------
    # These four pages reuse the same group letters (Group A, Group B, ...)
    # across multiple different rounds/phases (e.g. Europe's Pre-Qualifiers
    # Second Round and Qualifiers First Round both have a "Group A"), so a
    # single flat "grab every heading matching Group_X" scan (the old
    # auto_groups approach) mixed unrelated rounds' tables together under
    # duplicate-looking labels. Instead, "phases" scopes the search: each
    # phase (optionally with its own "rounds" sub-list, for pages that have
    # a Pre-Qualifiers/Qualifiers split above the round level) is anchored
    # to its own heading id, and every standings-shaped table nested under
    # that heading - however many groups it actually contains, whatever
    # they're called ("Group A", "Best fourth-placed team", "Ranking of
    # second-placed teams", ...) - is picked up automatically. See
    # fetch_phased_standings()/collect_subsection_tables(). Group labels
    # come out as "Phase \u00b7 Round \u00b7 Group" breadcrumbs, which
    # matches.html splits on to build the round-picker menu.
    #
    # Heading ids below are best-effort (built from each page's documented
    # round names) - if Wikipedia's actual anchor text differs, a run will
    # print a "phase heading ... not found" warning rather than silently
    # showing nothing, so any mismatch is easy to spot and fix.
    "fiba-wcq-africa-2027": {
        "name": "FIBA Basketball World Cup 2027 Qualification - Africa",
        "page": "2027_FIBA_Basketball_World_Cup_qualification_(Africa)",
        "sport": "basketball",
        "parser": "basketballbox",
        # No single utc_offset - each match's "location" field names a host
        # country, looked up in COUNTRY_UTC_OFFSETS per-match instead.
        "standings": {
            "page": "2027_FIBA_Basketball_World_Cup_qualification_(Africa)",
            "phases": [
                {"label": "First Round", "heading_id": ["First_round", "First_Round"]},
                {"label": "Second Round", "heading_id": ["Second_round", "Second_Round"]},
            ],
        },
    },
    "fiba-wcq-americas-2027": {
        "name": "FIBA Basketball World Cup 2027 Qualification - Americas",
        "page": "2027_FIBA_Basketball_World_Cup_qualification_(Americas)",
        "sport": "basketball",
        "parser": "basketballbox",
        "standings": {
            "page": "2027_FIBA_Basketball_World_Cup_qualification_(Americas)",
            "phases": [
                {
                    "label": "Pre-Qualifiers",
                    "heading_id": ["Pre-Qualifiers", "Pre-qualifiers"],
                    "rounds": [
                        {"label": "First Round", "heading_id": ["First_round", "First_Round"]},
                        {"label": "Second Round", "heading_id": ["Second_round", "Second_Round"]},
                    ],
                },
                {
                    "label": "Qualifiers",
                    "heading_id": ["Qualifiers"],
                    "rounds": [
                        # 2nd occurrence of these heading names on the page
                        # - MediaWiki disambiguates repeated ids as _2, _3...
                        {"label": "First Round", "heading_id": ["First_round_2", "First_Round_2", "First_round", "First_Round"]},
                        {"label": "Second Round", "heading_id": ["Second_round_2", "Second_Round_2", "Second_round", "Second_Round"]},
                    ],
                },
            ],
        },
    },
    "fiba-wcq-asia-2027": {
        "name": "FIBA Basketball World Cup 2027 Qualification - Asia",
        "page": "2027_FIBA_Basketball_World_Cup_qualification_(Asia)",
        "sport": "basketball",
        "parser": "basketballbox",
        "standings": {
            "page": "2027_FIBA_Basketball_World_Cup_qualification_(Asia)",
            "phases": [
                {"label": "First Round", "heading_id": ["First_round", "First_Round"]},
                {"label": "Second Round", "heading_id": ["Second_round", "Second_Round"]},
            ],
        },
    },
    "fiba-wcq-europe-2027": {
        "name": "FIBA Basketball World Cup 2027 Qualification - Europe",
        "page": "2027_FIBA_Basketball_World_Cup_qualification_(Europe)",
        "sport": "basketball",
        "parser": "basketballbox",
        "standings": {
            "page": "2027_FIBA_Basketball_World_Cup_qualification_(Europe)",
            "phases": [
                {
                    "label": "Pre-Qualifiers",
                    "heading_id": ["Pre-Qualifiers", "Pre-qualifiers"],
                    "rounds": [
                        {"label": "First Round", "heading_id": ["First_round", "First_Round"]},
                        {"label": "Second Round", "heading_id": ["Second_round", "Second_Round"]},
                    ],
                },
                {
                    "label": "Qualifiers",
                    "heading_id": ["Qualifiers"],
                    "rounds": [
                        {"label": "First Round", "heading_id": ["First_round_2", "First_Round_2", "First_round", "First_Round"]},
                        {"label": "Second Round", "heading_id": ["Second_round_2", "Second_Round_2", "Second_round", "Second_Round"]},
                    ],
                },
            ],
        },
    },
    "bbl-2026-27": {
        "name": "Basketball Bundesliga 2026-27",
        "sport": "basketball",
        # Sourced from 365Scores' own JSON API
        "parser": "scores365",
        # 365Scores returns the whole season (306 games), so an unplayed game
        # it stops listing was moved or dropped - see full_season in run().
        "full_season": True,
        "scores365_competition_id": 27,
        # 365Scores' "current season" pointer for this competition as of
        # the 2026-09-18 season kickoff. Bump this (and the key/name above)
        # when the 2027-28 season starts - see u20-jwc-2026 for the
        # precedent of one LEAGUES entry per season rather than an
        # auto-following "current season" lookup.
        "scores365_season_num": 63,
        "standings": {
            "scores365_competition_id": 27,
        },
    },
    "bcl-2026-27": {
        "name": "Basketball Champions League 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        "scores365_competition_id": 6391,
        "scores365_season_num": 11,
        # Every game is listed, so unplayed ones that vanish are pruned.
        "full_season": True,
        "team_aliases": _EURO_BASKETBALL_ALIASES,
        "standings": {"scores365_competition_id": 6391,
                      "name_map": SCORES365_EURO_BASKETBALL_NAMES},
    },
    "khl-2026-27": {
        "name": "KHL 2026-27",
        "sport": "hockey",
        "parser": "scores365",
        "scores365_competition_id": 636,
        # 365Scores only has a rolling few weeks of KHL
        # fixtures loaded at a time (confirmed: a full-season fetch here
        # returned 74 games, not the ~600+ a 22-team KHL season actually
        # has) rather than the whole season loaded upfront - so this
        # builds up match-by-match over time rather than arriving
        # complete on day one. Each already-stored match is kept
        # regardless of whether a later fetch's (still-rolling) window
        # still includes it - see merge_league_matches() - so coverage
        # only ever grows as the season goes on, it doesn't matter that
        # any single fetch only sees a few weeks at a time.
        "scores365_season_num": 14,
        # 365Scores' KHL game detail has no venue, so take each club's home
        # arena from its SofaScore team record (SofaScore also covers the
        # KHL, tournament 268).
        "team_venues_from_sofascore": True,
        "venue_sofascore_tournament_id": 268,
        "venue_sofascore_season_id": 96550,
        "team_venue_aliases": {
            "AK Bars": "Ak Bars Kazan",
            "HC Sochi": "Sochi",
            "Salavat Yulayev Ufa": "Salavat Yulaev Ufa",
        },
        "standings": {
            "scores365_competition_id": 636,
        },
    },
    "euroleague-2026-27": {
        "name": "EuroLeague 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        "scores365_competition_id": 569,
        "scores365_season_num": 71,
        # Not full_season: 365Scores leaves out a postponed game until it has
        # a new date (Partizan v Anadolu Efes, 2027-03-11), and that would
        # prune it - see relink_changed_source().
        "scores365_corrections": {
            # Finals 365Scores has wrong (Wikipedia and SofaScore agree).
            4798469: {"score": "92-87"},   # Valencia v Virtus Bologna
            4798418: {"score": "86-104"},  # Baskonia v Real Madrid
        },
        "team_aliases": _EURO_BASKETBALL_ALIASES,
        # Fixtures/scores from 365Scores; per-match attendances, and venues
        # for games without one, from the regular-season article's
        # basketballbox templates.
        "attendance_page": {
            "page": "2026–27 EuroLeague regular season",
            "parser": "basketballbox_club",
            "name_map": EUROLEAGUE_WIKI_NAMES,
        },
        "standings": {"scores365_competition_id": 569,
                      "name_map": SCORES365_EURO_BASKETBALL_NAMES},
    },
    "eurocup-2026-27": {
        "name": "EuroCup 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        "scores365_competition_id": 329,
        "scores365_season_num": 25,
        # 365Scores returns the whole regular season here (unlike the
        # KHL's rolling window), so unplayed games it stops listing are
        # pruned - see full_season in run()
        "full_season": True,
        # AS Monaco withdrew and KK Bosna took their slot (2026-09-30),
        # but 365Scores still lists Monaco for not-yet-played games.
        # League-scoped (unlike TEAM_NAME_ALIASES) so a real Monaco game
        # in another competition is never renamed.
        "team_aliases": {"as monaco": "KK Bosna"},
        # 4 regular-season groups - split per group automatically, same
        # as bcl-2026-27's (see fetch_scores365_standings_groups).
        "standings": {"scores365_competition_id": 329},
    },
    "fiba-europe-cup-2026-27": {
        "name": "FIBA Europe Cup 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        "scores365_competition_id": 6282,
        "scores365_season_num": 12,
        # Every game is listed, so unplayed ones that vanish are pruned.
        "full_season": True,
        "scores365_corrections": {
            # Home and away the wrong way round on 365Scores. matches.html's
            # SCORES365_SWAPPED_GAMES lists the same games.
            4865037: {"swap": True},  # Wurzburg v Dziki Warszawa
            4865122: {"swap": True},  # Dziki Warszawa v Wurzburg
            4865060: {"swap": True},  # Batumi v Split
            4865131: {"swap": True},  # Split v Batumi
        },
        "team_aliases": _EURO_BASKETBALL_ALIASES,
        # Standings still from SofaScore: 365Scores' Group G table has no
        # Denizli, which puts the wrong team in a qualifying place.
        "standings": {"sofascore_tournament_id": 2165, "sofascore_season_id": 98674},
    },
    "liga-acb-2026-27": {
        "name": "Liga ACB 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        # Whole season from 365Scores - see bbl-2026-27.
        "full_season": True,
        "scores365_competition_id": 14,
        "scores365_season_num": 71,
        "standings": {"scores365_competition_id": 14},
    },
    "lega-a-2026-27": {
        "name": "Lega Basket Serie A 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        # Whole season from 365Scores - see bbl-2026-27.
        "full_season": True,
        "scores365_competition_id": 19,
        "scores365_season_num": 53,
        "standings": {"scores365_competition_id": 19},
    },
    "lnb-elite-2026-27": {
        "name": "LNB Élite 2026-27",
        "sport": "basketball",
        "parser": "scores365",
        # Whole season from 365Scores - see bbl-2026-27.
        "full_season": True,
        "scores365_competition_id": 38,
        "scores365_season_num": 105,
        "standings": {"scores365_competition_id": 38},
    },
    "liiga-2026-27": {
        "name": "Liiga 2026-27",
        "sport": "hockey",
        "parser": "sofascore",
        "sofascore_tournament_id": 134,
        "sofascore_season_id": 96425,
        "standings": {"sofascore_tournament_id": 134, "sofascore_season_id": 96425},
    },
    "shl-2026-27": {
        "name": "SHL 2026-27",
        "sport": "hockey",
        "parser": "sofascore",
        "sofascore_tournament_id": 261,
        "sofascore_season_id": 95202,
        "standings": {"sofascore_tournament_id": 261, "sofascore_season_id": 95202},
    },
    "del-2026-27": {
        "name": "DEL 2026-27",
        "sport": "hockey",
        "parser": "sofascore",
        "sofascore_tournament_id": 225,
        "sofascore_season_id": 97332,
        "standings": {"sofascore_tournament_id": 225, "sofascore_season_id": 97332},
    },
}

# ---- IIHF U20 (World Junior) Championships, every tier SofaScore carries ----
_WJC_PAGE = "2027 World Junior Ice Hockey Championships"
_WJC_GREEN, _WJC_RED = "#ccffcc", "#ffcccc"  # the pages' green1 / red1


def _wjc_league(name, tournament_id, season_id, zones, page=None, section=None,
                rounds=None, completed=False):
    cfg = {
        "name": name,
        "sport": "hockey",
        "parser": "sofascore",
        "youth": "U20",  # "Sweden U20" is stored as "Sweden"
        "completed": completed,
        "sofascore_tournament_id": tournament_id,
        "sofascore_season_id": season_id,
        "standings": {"sofascore_tournament_id": tournament_id,
                      "sofascore_season_id": season_id,
                      "youth": "U20", "zones": zones},
    }
    if rounds:
        cfg["playoffs"] = {"page": page, "parser": "ihj", "section": section, "rounds": rounds}
    return cfg


def _wjc_rounds(placement=True):
    rounds = [{"heading": "Semifinals", "label": "Semifinals"},
              {"heading": "Gold medal game", "label": "Final"},
              {"heading": "Bronze medal game", "label": "Third place", "standalone": True}]
    if placement:
        rounds.append({"heading": "Placement series", "label": "Placement series", "standalone": True})
    return rounds


_WJC_LOWER_ZONES = [(1, 2, _WJC_GREEN, "Semifinals"), (3, 3, _WJC_RED, "Placement series")]

LEAGUES.update({
    "u20-wjc-2027": _wjc_league(
        "U20 World Championship 2027", 769, 106218,
        [(1, 4, _WJC_GREEN, "Quarterfinals"), (5, 5, _WJC_RED, "Relegation round")],
        _WJC_PAGE, "Top Division",
        [{"heading": "Quarterfinals", "label": "Quarterfinals"}] + _wjc_rounds(placement=False)
        + [{"heading": "Relegation round", "label": "Relegation round", "standalone": True}]),
    "u20-wjc-d1a-2027": _wjc_league(
        "U20 Worlds 2027 Div I A", 1213, 108556, _WJC_LOWER_ZONES,
        _WJC_PAGE + " \u2013 Division I", "Division I A", _wjc_rounds(), completed=True),
    "u20-wjc-d1b-2027": _wjc_league(
        "U20 Worlds 2027 Div I B", 1215, 108356, _WJC_LOWER_ZONES,
        _WJC_PAGE + " \u2013 Division I", "Division I B", _wjc_rounds(), completed=True),
    "u20-wjc-d2a-2027": _wjc_league(
        "U20 Worlds 2027 Div II A", 11677, 108441, _WJC_LOWER_ZONES,
        _WJC_PAGE + " \u2013 Division II", "Division II A", _wjc_rounds()),
    "u20-wjc-d2b-2027": _wjc_league(
        "U20 Worlds 2027 Div II B", 11675, 108442, _WJC_LOWER_ZONES,
        _WJC_PAGE + " \u2013 Division II", "Division II B", _wjc_rounds()),
    "u20-wjc-d3a-2027": _wjc_league(
        "U20 Worlds 2027 Div III A", 11676, 108443, _WJC_LOWER_ZONES,
        _WJC_PAGE + " \u2013 Division III", "Division III A", _wjc_rounds()),
    "u20-wjc-d3b-2027": _wjc_league(
        "U20 Worlds 2027 Div III B", 31814, 108354,
        [(1, 1, _WJC_GREEN, "Promotion to Division III A"), (5, 5, _WJC_RED, "Relegation to Division IV")]),
})
# SofaScore has no venues for the lower divisions - take just those from
# their Wikipedia pages.
for _key, _division in (("d1a", "I"), ("d1b", "I"), ("d2a", "II"), ("d2b", "II"),
                        ("d3a", "III"), ("d3b", "III")):
    LEAGUES[f"u20-wjc-{_key}-2027"]["attendance_page"] = {
        "page": f"{_WJC_PAGE} \u2013 Division {_division}", "parser": "ihj", "venue_only": True}
# Attendance comes from Wikipedia for the top division only.
LEAGUES["u20-wjc-2027"]["attendance_page"] = {"page": _WJC_PAGE, "parser": "ihj"}

VENUE_UTC_OFFSETS = {
    "tbilisi": 4, "kutaisi": 4,
    "london": 1, "twickenham": 1, "cardiff": 1, "dublin": 1, "edinburgh": 1,
    "york": 1, "wigan": 1, "leeds": 1, "hull": 1, "warrington": 1, "liverpool": 1,
    "perpignan": 2, "toulouse": 2, "paris": 2, "marseille": 2, "lyon": 2,
    "turin": 2, "genoa": 2, "udine": 2,
    "johannesburg": 2, "cape town": 2, "durban": 2, "pretoria": 2,
    "buenos aires": -3, "mendoza": -3, "santiago del estero": -3,
    "cordoba": -3, "san juan": -3,
    "sydney": 10, "melbourne": 10, "brisbane": 10, "canberra": 10,
    "newcastle": 10, "perth": 8,
    "auckland": 12, "wellington": 12, "christchurch": 12,
    "tokyo": 9, "suva": 12,
    "edmonton": -6, "winnipeg": -5,
    "santiago": -4, "vina del mar": -4, "la serena": -4,
    "commerce city": -6, "charlotte": -4, "cary": -4,
    "montevideo": -3,
    "bucharest": 2, "lisbon": 0, "madrid": 1, "hong kong": 8
}

# CFL schedule pages state each kickoff's timezone as an abbreviation
# (e.g. "7:00 p.m. EDT") rather than a UTC offset, and Saskatchewan in
# particular doesn't observe DST (always CST/-6) so a single per-city
# offset wouldn't be reliable across the season anyway. This is checked
# per-match before falling back to the venue-city table above.
CFL_TZ_OFFSETS = {
    "EDT": -4, "EST": -5, "ET": -4,
    "CDT": -5, "CST": -6, "CT": -5,
    "MDT": -6, "MST": -7, "MT": -6,
    "PDT": -7, "PST": -8, "PT": -7,
}

# Fallback UTC offset by home team (daylight time - see
# cfl_team_utc_offset() for November), used only when a row has neither an
# explicit zone abbreviation ("PT") nor a recognized venue keyword.
CFL_TEAM_UTC_OFFSETS = {
    "BC Lions": -7,
    "Calgary Stampeders": -6,
    "Edmonton Elks": -6,
    "Saskatchewan Roughriders": -6,
    "Winnipeg Blue Bombers": -5,
    "Hamilton Tiger-Cats": -4,
    "Toronto Argonauts": -4,
    "Ottawa Redblacks": -4,
    "Montreal Alouettes": -4,
}

# 3-letter country codes used by the FIVB VNL page's {{vb-rt|..}}/{{vb|..}}
# sub-templates. Add more here if a league/year introduces new ones -
# unrecognised codes just get displayed as-is (e.g. "XYZ").
FIVB_COUNTRY_CODES = {
    "ARG": "Argentina", "BEL": "Belgium", "BRA": "Brazil", "BUL": "Bulgaria",
    "CAN": "Canada", "CHN": "China", "CUB": "Cuba", "FRA": "France",
    "GER": "Germany", "IRI": "Iran", "IRN": "Iran", "ITA": "Italy",
    "JPN": "Japan", "NED": "Netherlands", "POL": "Poland", "QAT": "Qatar",
    "SLO": "Slovenia", "SRB": "Serbia", "TUR": "Turkey", "UKR": "Ukraine",
    "USA": "United States", "AUS": "Australia", "CZE": "Czech Republic",
    "EGY": "Egypt", "FIN": "Finland",
}


def guess_utc_offset(venue_text, default_offset):
    """Look for a known city/venue keyword to override a league's default
    UTC offset (e.g. a Nations Championship match hosted in Auckland
    instead of the usual host country)."""
    if venue_text:
        lower = venue_text.lower()
        for keyword, offset in VENUE_UTC_OFFSETS.items():
            if keyword in lower:
                return offset
    return default_offset


def compute_utc(date_out, time_out, utc_offset):
    """Combine a local date+time with a UTC offset (hours) into an ISO 8601
    UTC datetime string, e.g. '2026-07-02T14:00:00+00:00'. Returns None if
    date, time, or offset isn't known - there's no safe way to place an
    event in UTC (or bucket it to the right calendar day for the viewer)
    without all three."""
    if not date_out or not time_out or utc_offset is None:
        return None
    try:
        local_dt = datetime.strptime(f"{date_out} {time_out}", "%Y-%m-%d %H:%M")
    except ValueError:
        return None
    utc_dt = local_dt - timedelta(hours=utc_offset)
    return utc_dt.replace(tzinfo=timezone.utc).isoformat()


# Caches each page's content (wikitext and/or rendered HTML) for the
# lifetime of one run, keyed by page title. Several leagues fetch the same
# page twice - once for matches, once for standings (e.g. u20-jwc,
# super-league, afle all point their "standings" config at the same page
# used for matches) - so without this, that's a fully duplicated network
# request for identical content every single run.
_page_cache = {}


def fetch_page_html(page_title: str) -> str:
    """Fetch the rendered HTML body of a Wikipedia article via the MediaWiki API."""
    cached = _page_cache.get(page_title, {})
    if "html" in cached:
        return cached["html"]

    params = {
        "action": "parse",
        "page": page_title,
        "prop": "text",
        "format": "json",
        "formatversion": "2",
    }
    query = "&".join(f"{k}={quote(str(v))}" for k, v in params.items())
    url = f"{API_URL}?{query}"
    req = Request(url, headers=HEADERS)
    with _throttled_urlopen(req) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    if "error" in data:
        raise RuntimeError(f"Wikipedia API error for '{page_title}': {data['error']}")
    html = data["parse"]["text"]
    _page_cache.setdefault(page_title, {})["html"] = html
    return html


def fetch_page_wikitext(page_title: str) -> str:
    """Fetch the raw wikitext source of a Wikipedia article via the
    lightweight ?action=raw endpoint, rather than action=parse&prop=wikitext.
    Both return the same underlying source, but action=parse routes through
    MediaWiki's full parser/rendering pipeline server-side even when all
    that's wanted is the raw text - that's the more expensive of the two
    operations to run, and anonymous API access gets throttled harder for
    it. action=raw skips rendering entirely and just serves the page
    content directly, which is lighter on Wikipedia's end and far less
    likely to trip a 429."""
    cached = _page_cache.get(page_title, {})
    if "wikitext" in cached:
        return cached["wikitext"]

    url = f"https://en.wikipedia.org/w/index.php?title={quote(page_title)}&action=raw"
    req = Request(url, headers=HEADERS)
    with _throttled_urlopen(req) as resp:
        wikitext = resp.read().decode("utf-8")
    if wikitext.lstrip().startswith("<") and "#REDIRECT" not in wikitext.upper():
        # A raw fetch returning HTML/XML instead of wikitext usually means
        # the page title is wrong (redirected to a login/error page rather
        # than raising a clean error) - fail loudly instead of silently
        # trying to regex-parse HTML as if it were wikitext.
        raise RuntimeError(f"Unexpected non-wikitext response for '{page_title}' via action=raw")
    _page_cache.setdefault(page_title, {})["wikitext"] = wikitext
    return wikitext


# 365Scores' own web API (the same one their embeddable widget calls) -
# public, unauthenticated JSON, no key required. Used for the basketball
# Bundesliga (competition id 27), which has no reliably-structured
# Wikipedia results page the way this project's other leagues do.
SCORES365_BASE = "https://webws.365scores.com"
SCORES365_GAMES_URL = f"{SCORES365_BASE}/web/games/"
SCORES365_GAME_URL = f"{SCORES365_BASE}/web/game/"
SCORES365_STANDINGS_URL = f"{SCORES365_BASE}/web/standings/"
# timezoneName=UTC means every date/time this API hands back is already in
# UTC - no venue-timezone guessing needed the way the Wikipedia-sourced parsers
# elsewhere in this file require.
SCORES365_COMMON_PARAMS = "appTypeId=5&langId=1&timezoneName=UTC&userCountryId=97"
SCORES365_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
}
SCORES365_MAX_RETRIES = 3
# A game's "statusGroup": 2 = scheduled, 3 = live, 4 = finished.
SCORES365_STATUS_LIVE = 3
SCORES365_STATUS_FINISHED = 4
# "Final/OT", "Final/2OT", "Final/SO" (hockey), "Final/OT" (basketball).
SCORES365_OT_STATUS_RE = re.compile(r"/\s*(?:\d*OT|SO)\b|\b(?:AET|After Pen)", re.IGNORECASE)


def fetch_scores365_json(url):
    """GET one 365Scores API URL and parse its JSON body, retrying on
    failure. A full season here means paging through
    ~15 of these calls in a row (see fetch_scores365_games), so a plain
    connection hiccup/read timeout (URLError/TimeoutError, not just an
    HTTP error status) is retried too rather than aborting the whole
    season fetch partway through."""
    req = Request(url, headers=SCORES365_HEADERS)
    last_err = None
    for attempt in range(SCORES365_MAX_RETRIES):
        try:
            with urlopen(req, timeout=30, context=_SSL_CONTEXT) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except (HTTPError, URLError, TimeoutError) as e:
            last_err = e
            if attempt < SCORES365_MAX_RETRIES - 1:
                time.sleep(2 * (attempt + 1))
    raise last_err


def fetch_scores365_games(competition_id, season_num=None, min_date=None, max_date=None):
    """Fetch every match of one 365Scores competition season.

    365Scores' "fixtures" endpoint only ever returns a window of games around
    whatever it considers the current round. The full season is assembled
    by paging outward from that window using the opaque "aftergame" game
    id cursor each response's "paging" block provides - forward via
    "nextPage" for later rounds, backward via "previousPage" for earlier
    ones - until a direction's next page comes back with no games left
    (paging otherwise keeps offering an (empty) page indefinitely), or
    (see below) every game on a page already falls outside the requested
    range. Results are keyed by game id since the forward/backward
    windows overlap at the edges, then filtered down to the requested
    season - the same competition id also carries prior/future seasons'
    games.

    Two ways to bound "the requested season", because 365Scores' season
    numbering isn't reliable for every competition:
      - `season_num`: exact match against each game's "seasonNum" - used
        where that number reliably identifies one real-world season (the
        Basketball Bundesliga, Argentina Liga Profesional).
      - `min_date`/`max_date` ("YYYY-MM-DD", inclusive): used instead
        where it doesn't - e.g. Top 14, whose "current season" number on
        365Scores hadn't incremented between the 2025-26 and 2026-27
        real-world seasons, or rugby internationals, whose games carry no
        seasonNum at all (see internationals-2026's
        scores365_min_date/scores365_max_date config).
    Also used to stop paging early in a direction once every game on a
    fetched page already falls outside the range (chronological order
    means there's nothing more to find that way) - without this, a
    competition with no true off-season gap (unlike Bundesliga/Liga
    Profesional) would page arbitrarily far into adjacent seasons before
    the empty-page check above ever kicks in."""
    games_by_id = {}

    def game_date(g):
        date_out, _ = normalize_date(g.get("startTime"), None, None)
        return date_out

    def in_range(g):
        if season_num is not None:
            return g.get("seasonNum") == season_num
        d = game_date(g)
        if d is None:
            return False
        if min_date and d < min_date:
            return False
        if max_date and d > max_date:
            return False
        return True

    def merge(resp):
        for g in resp.get("games", []):
            games_by_id[g["id"]] = g

    url = (f"{SCORES365_GAMES_URL}fixtures/?{SCORES365_COMMON_PARAMS}"
           f"&competitions={competition_id}")
    data = fetch_scores365_json(url)
    if not data.get("games"):
        # No upcoming games left (e.g. internationals-2026 after the last
        # scheduled test kicked off) - "fixtures" then returns nothing at
        # all, not even a paging block, so the just-finished games were
        # never re-fetched and their scores stayed empty (Australia vs New
        # Zealand, 2026-10-17). Start from the "results" window instead.
        url = (f"{SCORES365_GAMES_URL}results/?{SCORES365_COMMON_PARAMS}"
               f"&competitions={competition_id}")
        data = fetch_scores365_json(url)
    merge(data)

    next_page = data.get("paging", {}).get("nextPage")
    while next_page:
        time.sleep(0.3)
        page_data = fetch_scores365_json(SCORES365_BASE + next_page)
        new_games = page_data.get("games", [])
        if not new_games:
            break
        merge(page_data)
        if season_num is None and max_date and all((game_date(g) or "") > max_date for g in new_games):
            break
        next_page = page_data.get("paging", {}).get("nextPage")

    prev_page = data.get("paging", {}).get("previousPage")
    while prev_page:
        time.sleep(0.3)
        page_data = fetch_scores365_json(SCORES365_BASE + prev_page)
        new_games = page_data.get("games", [])
        if not new_games:
            break
        merge(page_data)
        if season_num is None and min_date and all((game_date(g) or "9999-99-99") < min_date for g in new_games):
            break
        prev_page = page_data.get("paging", {}).get("previousPage")

    return [g for g in games_by_id.values() if in_range(g)]


def scores365_source_id(game):
    """A match's "source_id" for a 365Scores game: the source's own game
    id, which stays the same when the game is moved or a team renamed -
    see merge_league_matches()."""
    return f"365scores:{game['id']}"


def parse_scores365_matches(games, league_key, include_live=False):
    """Turn 365Scores game objects (see fetch_scores365_games) into this
    project's usual match dict shape. A game that hasn't started yet
    carries -1 as both competitors' "score" (365Scores' sentinel for "no
    score yet"), which is treated the same as a genuinely missing score.

    `include_live` is only ever set by the dedicated live feed (see
    fetch_live_matches) - never by the season fetch. It stores a running
    score together with status="live", which is what keeps
    league_needs_fetch() re-checking the game until the real result
    lands.

    Team names go through canonicalize_team_name() - 365Scores can spell a
    club differently than another source does (short name, old sponsor
    name, official name instead of the common one), and without this the
    same real fixture reads as two different teams depending on which
    source last wrote it."""
    league_aliases = (LEAGUES.get(league_key) or {}).get("team_aliases", {})

    def team_name(raw):
        name = canonicalize_team_name(raw)
        return league_aliases.get((name or "").strip().lower(), name)

    corrections = (LEAGUES.get(league_key) or {}).get("scores365_corrections", {})

    matches = []
    for g in games:
        home_c = g.get("homeCompetitor") or {}
        away_c = g.get("awayCompetitor") or {}
        fix = corrections.get(g.get("id"), {})
        if fix.get("swap"):
            home_c, away_c = away_c, home_c
        home = team_name(home_c.get("name"))
        away = team_name(away_c.get("name"))
        if not home or not away:
            continue

        home_score, away_score = home_c.get("score"), away_c.get("score")
        score = None
        is_live = False
        # A FINISHED game's score (statusGroup 4 - "Final", "Final/OT",
        # "Final/SO", "Ended") is stored as the result. A live one
        # (statusGroup 3) is stored too, but only when include_live is
        # set - i.e. only from the live feed, never from the season fetch -
        # and always carrying status="live", which is what stops it being
        # mistaken for a final. An unmarked live score is what stuck KHL
        # Spartak vs Avangard (2026-09-24) at 1-1, the score at the end of
        # regulation, instead of the 1-2 OT final.
        status_group = g.get("statusGroup")
        has_score = (home_score is not None and away_score is not None
                     and home_score >= 0 and away_score >= 0)
        if status_group == SCORES365_STATUS_FINISHED and has_score:
            score = fix.get("score") or f"{int(home_score)}-{int(away_score)}"
        elif include_live and status_group == SCORES365_STATUS_LIVE and has_score:
            score = f"{int(home_score)}-{int(away_score)}"
            is_live = True

        date_out, time_out = normalize_date(g.get("startTime"), None, None)
        utc_out = compute_utc(date_out, time_out, utc_offset=0)  # already UTC - see SCORES365_COMMON_PARAMS

        match = {
            "league": league_key,
            "home": home,
            "away": away,
            "score": score,
            "date": date_out,
            "time": time_out,
            "utc": utc_out,
            "venue": None,  # not exposed by this API surface
            "attendance": None,
        }
        if is_live:
            match["status"] = "live"
            # Running period ("Q2", "HT") and the game clock.
            period = short_period_label(g.get("shortStatusText") or g.get("statusText"))
            if period:
                match["period"] = period
            clock = scores365_game_clock(g, (LEAGUES.get(league_key) or {}).get("sport"))
            if clock:
                match["game_clock"] = clock
        # Decided in overtime/shootout - matches.html adds an "OT" box under "Final"
        # (or "Pens" if settled on penalties). 365Scores' score already includes the deciding
        # OT goal / shootout goal (confirmed on KHL "Final/SO" games).
        if score is not None and not is_live and SCORES365_OT_STATUS_RE.search(g.get("statusText") or ""):
            match["ot"] = True
            # Shootout ("Final/SO") - matches.html shows "SO" instead of "OT".
            if (LEAGUES.get(league_key) or {}).get("sport") == "hockey" and re.search(r"/\s*SO\b", g.get("statusText") or "", re.IGNORECASE):
                match["status"] = "so"
        pens = None if is_live else _scores365_pens(g)
        if pens:
            match["pens"] = pens
        if g.get("id") is not None:
            match["source_id"] = scores365_source_id(g)
        matches.append(match)
    return matches


def fetch_scores365_standings_groups(cfg, key):
    """Resolve a "standings": {"scores365_competition_id": ...} config
    into the {group_label: {"rows": [...], "legend": {}}} shape
    fetch_standings() returns for every other league. 365Scores marks a
    qualify/relegate zone with a per-row background color the way
    Wikipedia's Module:Sports table does, but that isn't parsed here (no
    BBL-specific mapping known yet) - "highlight" is always None.

    A competition's one "standings" table entry can itself cover several
    real-world groups at once - e.g. the Basketball Champions League's 8
    Group Stage groups, or the KHL's Western/Eastern Conference - each row
    tagged with a "groupNum" and the table's own "groups": [{"num",
    "name"}, ...] naming each one (confirmed against both live: BCL's
    competition 6391 and KHL's 636). When a table names more than one
    group, rows are split into one result entry per group instead of a
    single combined table. A row with no groupNum at all (BCL: a team
    still in the separate, bracket-style Qualification stage - which
    365Scores doesn't expose as a standings table, only as its own
    "stages" metadata with hasStandings=False - hasn't been placed in a
    group yet) is dropped rather than shown with all-zero stats in a group
    it doesn't belong to; it'll appear once 365Scores assigns it one.
    A table naming zero or one group (BBL, most others) keeps the
    original single-table-under-the-competition-name behavior."""
    standings_cfg = cfg["standings"]
    competition_id = standings_cfg["scores365_competition_id"]
    url = (f"{SCORES365_STANDINGS_URL}?{SCORES365_COMMON_PARAMS}"
           f"&competitions={competition_id}")
    try:
        data = fetch_scores365_json(url)
    except Exception as e:
        print(f"  !! standings: 365Scores fetch failed for {key}: {e}", file=sys.stderr)
        return {}

    def num(x):
        return int(x) if x is not None else None

    def build_row(row):
        # Same canonicalization parse_scores365_matches applies, so a
        # table row reads the same as that team's fixtures.
        team = canonicalize_team_name((row.get("competitor") or {}).get("name"))
        if not team:
            return None
        return {
            "team": team,
            "played": num(row.get("gamePlayed")),
            "win": num(row.get("gamesWon")),
            "draw": num(row.get("gamesEven")) or None,  # basketball has no draws
            "loss": num(row.get("gamesLost")),
            "for": num(row.get("for")),
            "against": num(row.get("against")),
            "diff": num(row.get("ratio")),
            "points": num(row.get("points")),
            "highlight": None,
        }

    def finish(rows):
        # A competition ranked on wins alone (EuroLeague) comes with 0
        # points for everyone - no figure, so the column isn't shown.
        if any(r["win"] for r in rows) and not any(r["points"] for r in rows):
            for r in rows:
                r["points"] = None
        return {"rows": rows, "legend": {}}

    result = {}
    for table in data.get("standings", []):
        group_names = {
            g["num"]: g["name"] for g in (table.get("groups") or []) if g.get("num") is not None
        }
        if len(group_names) > 1:
            for group_num in sorted(group_names):
                rows_out = [
                    r for row in table.get("rows", [])
                    if row.get("groupNum") == group_num and (r := build_row(row))
                ]
                if rows_out:
                    result[group_names[group_num]] = finish(rows_out)
        else:
            rows_out = [r for row in table.get("rows", []) if (r := build_row(row))]
            if rows_out:
                result[table.get("displayName") or cfg["name"]] = finish(rows_out)
    return result


# ---------------------------------------------------------------------------
# SofaScore (used for liiga/shl/del-2026-27 - 365Scores hadn't loaded any
# 2026-27 games for those three as of 2026-09-24, SofaScore had the full
# seasons; euroleague/bcl/fiba-europe-cup-2026-27 moved to 365Scores on
# 2026-12-16, once its tables were complete). SofaScore's API rejects ordinary Python HTTP clients with a 403
# based on the TLS handshake itself (headers alone don't help - confirmed
# with browser User-Agent/Referer/Origin), so requests go through
# curl_cffi, which imitates a real Chrome connection. Installed with
# `python3 -m pip install --user curl_cffi`; imported lazily so the rest of
# this script still runs if it's ever missing - only these leagues fail.
# ---------------------------------------------------------------------------
SOFASCORE_API_URL = "https://www.sofascore.com/api/v1"
# Parsers whose fetch returns a league's entire season (not a rolling
# window like the KHL's on 365Scores) - see the pruning in run().
FULL_SEASON_PARSERS = {"sofascore"}


def is_full_season(cfg):
    """True if this league's fetch returns its entire season - every
    FULL_SEASON_PARSERS league, plus any other league that opts in with
    "full_season": True (e.g. a 365Scores competition whose feed, unlike
    the KHL's, isn't a rolling window)."""
    return cfg.get("parser") in FULL_SEASON_PARSERS or bool(cfg.get("full_season"))
SOFASCORE_MAX_RETRIES = 3
# "last"/"next" event pages - a hockey regular season is well under 20
# pages (30 events each) in either direction; this is just a runaway guard.
SOFASCORE_MAX_PAGES = 40
# Finished-status codes: 100 = regulation, 110 = after overtime, 120 =
# after penalties/shootout.
SOFASCORE_OT_STATUS_CODES = {110, 120}


def fetch_sofascore_json(path):
    """GET one SofaScore API path and parse its JSON body, retrying like
    fetch_scores365_json. Returns None on a 404 - SofaScore's answer for
    an events page past the last one, not an error."""
    from curl_cffi import requests as cffi_requests
    last_err = None
    for attempt in range(SOFASCORE_MAX_RETRIES):
        try:
            resp = cffi_requests.get(SOFASCORE_API_URL + path, impersonate="chrome", timeout=30)
            if resp.status_code == 404:
                return None
            resp.raise_for_status()
            return resp.json()
        except Exception as e:
            last_err = e
            if attempt < SOFASCORE_MAX_RETRIES - 1:
                time.sleep(2 * (attempt + 1))
    raise last_err


def fetch_sofascore_events(tournament_id, season_id):
    """Every event of one SofaScore tournament season: pages backward
    ("last" - already played) and forward ("next" - upcoming) until a page
    reports hasNextPage false. Keyed by event id since a game going final
    between two page requests can show up in both directions."""
    events_by_id = {}
    for direction in ("last", "next"):
        for page in range(SOFASCORE_MAX_PAGES):
            data = fetch_sofascore_json(
                f"/unique-tournament/{tournament_id}/season/{season_id}/events/{direction}/{page}")
            if not data:
                break
            for e in data.get("events", []):
                events_by_id[e["id"]] = e
            if not data.get("hasNextPage"):
                break
            time.sleep(0.3)
    return list(events_by_id.values())


# Sevens national-team names on SofaScore, once the " 7s" suffix is off,
# that don't match the name teams.json files that country under.
SEVENS_TEAM_NAMES = {
    "USA": "United States",
    "New Zealand All Blacks": "New Zealand",
    "Hong Kong China": "Hong Kong",
}


def sevens_team_name(name):
    """"Fiji 7s" -> "Fiji", "USA 7s" -> "United States": the same national
    names (and so the same teams.json flags) the 15s internationals use."""
    if not name:
        return name
    name = re.sub(r"\s+(?:7s|Sevens)$", "", name.strip(), flags=re.IGNORECASE)
    return SEVENS_TEAM_NAMES.get(name, name)


def youth_team_name(name, tag):
    """"Sweden U20" -> "Sweden", using the national names teams.json has."""
    if not name:
        return name
    name = re.sub(rf"\s+{tag}$", "", name.strip())
    return {"USA": "United States", "T\u00fcrkiye": "Turkey"}.get(name, name)


def parse_sofascore_matches(events, league_key, cfg=None, include_live=False):
    """Turn SofaScore events into this project's usual match dict shape.
    A score is only recorded once the game's status is "finished" - a live
    game's running score would otherwise be stored as if final, and
    league_needs_fetch() would then never re-check it. "display" is the
    final score including an overtime/shootout winner.

    `include_live` is only ever set by the dedicated live feed (see
    fetch_live_matches) - never by the season fetch. It stores a running
    score ("current") together with status="live", which is what keeps
    league_needs_fetch() re-checking the game until the real result lands.

    Postponed/canceled events are skipped: SofaScore leaves a postponed
    game listed at its ORIGINAL date and adds the rescheduled one as a
    separate event (confirmed: SHL Timrå vs Frölunda, 2027-02-03 postponed
    alongside its new 2027-03-02 date), so keeping both would show the game
    twice."""
    matches = []
    for e in events:
        if (e.get("status") or {}).get("type") in ("postponed", "canceled"):
            continue
        home = (e.get("homeTeam") or {}).get("name")
        away = (e.get("awayTeam") or {}).get("name")
        if (cfg or {}).get("sevens"):
            home, away = sevens_team_name(home), sevens_team_name(away)
        if (cfg or {}).get("youth"):
            home, away = youth_team_name(home, cfg["youth"]), youth_team_name(away, cfg["youth"])
        home, away = canonicalize_team_name(home), canonicalize_team_name(away)
        if not home or not away:
            continue

        score = None
        is_live = False
        status = e.get("status") or {}
        if status.get("type") == "finished":
            hs = (e.get("homeScore") or {}).get("display")
            as_ = (e.get("awayScore") or {}).get("display")
            if hs is not None and as_ is not None:
                hs, as_ = int(hs), int(as_)
                # SofaScore can mark a shootout game finished before the
                # deciding shootout goal is added to "display" (DEL
                # Iserlohn vs Augsburg, 2026-09-24, was stored 2-2 instead
                # of 2-3) - winnerCode (1 home, 2 away) is already right,
                # so credit the winner the deciding goal.
                if hs == as_ and e.get("winnerCode") == 1:
                    hs += 1
                elif hs == as_ and e.get("winnerCode") == 2:
                    as_ += 1
                score = f"{hs}-{as_}"
        elif include_live and status.get("type") == "inprogress":
            # "current" is the running score; "display" is only filled in
            # once the game is over.
            hs = (e.get("homeScore") or {}).get("current")
            as_ = (e.get("awayScore") or {}).get("current")
            if hs is not None and as_ is not None:
                score = f"{int(hs)}-{int(as_)}"
                is_live = True

        start = e.get("startTimestamp")
        date_out = time_out = utc_out = None
        if start:
            dt = datetime.fromtimestamp(start, tz=timezone.utc)
            date_out, time_out = dt.strftime("%Y-%m-%d"), dt.strftime("%H:%M")
            utc_out = dt.isoformat()

        match = {
            "league": league_key,
            "home": home,
            "away": away,
            "score": score,
            "date": date_out,
            "time": time_out,
            "utc": utc_out,
            "venue": (e.get("venue") or {}).get("name"),
            "attendance": None,
        }
        if is_live:
            match["status"] = "live"
            period = short_period_label(status.get("description"))
            if period:
                match["period"] = period
            clock = sofascore_game_clock(e, (LEAGUES.get(league_key) or {}).get("sport"),
                                         sevens=bool((cfg or {}).get("sevens")))
            if clock:
                match["game_clock"] = clock
        # Decided in overtime (status code 110, "AOT"/"AET") or a shootout
        # (120, "AP") - matches.html adds an "OT" box under "Final".
        if score is not None and not is_live and status.get("code") in SOFASCORE_OT_STATUS_CODES:
            match["ot"] = True
            # Shootout (code 120) - matches.html shows "SO" instead of "OT".
            if (LEAGUES.get(league_key) or {}).get("sport") == "hockey" and status.get("code") == 120:
                match["status"] = "so"
        if e.get("id") is not None:
            match["source_id"] = f"sofascore:{e['id']}"
        matches.append(match)
    return matches


# ---------------------------------------------------------------------------
# Live scores
# ---------------------------------------------------------------------------
# Neither season feed above ever returns an in-progress game: 365Scores'
# fixtures/results pagers only carry games that haven't started or have
# finished, and SofaScore's "last"/"next" pages are the same (confirmed:
# while DEL had live games, last/0 returned 30 finished and next/0 30
# not-started, with nothing in progress between them). Live games only
# appear on the dedicated live endpoints, so they're fetched once per run
# by fetch_live_matches() and overlaid onto whatever the season fetch
# produced - see apply_live_state().
SOFASCORE_SPORT_SLUGS = {
    "hockey": "ice-hockey",
    "basketball": "basketball",
    "rugby": "rugby",
    "rugby-league": "rugby",
}
# How long a live score may keep standing in for a final that never arrives
# (see apply_live_state). A source that showed a game live should publish
# its result within this - far longer than any real game, however many
# overtimes. Past it, the last running score is dropped rather than kept
# forever: the match then reads as finished-but-scoreless, so the league
# keeps being re-checked (rather than being pinned open by a permanently
# "live" flag) and nobody is shown a provisional score as if it were final.
LIVE_SCORE_MAX_AGE = timedelta(hours=12)


# --- live period / clock labels -------------------------------------------
# Shown in place of "LIVE" on a running game: "period" ("Q4", "P2", "HT")
# plus "game_clock", ready to display: time left in the period ("8:13") for
# hockey/basketball, the match minute ("64'") for rugby/soccer. These are a
# reading taken at fetch time; matches.html also polls both sources itself
# and mirrors scores365_game_clock() / sofascore_game_clock() (see its
# pollLiveGames()). They are dropped the moment a game stops being live
# (apply_live_state / the final merge).
MINUTE_CLOCK_SPORTS = {"rugby", "rugby-league", "football"}
_PERIOD_ORD_RE = re.compile(r"^(\d)(?:st|nd|rd|th)\s+(quarter|period|half|inning)$", re.IGNORECASE)
_PERIOD_LETTER = {"quarter": "Q", "period": "P", "half": "H", "inning": "I"}


def short_period_label(text):
    """'4th quarter' -> 'Q4', '2nd period' -> 'P2', '1st half' -> '1H',
    'Halftime' -> 'HT', 'Pause' -> 'Break', 'Overtime' -> 'OT'. Anything
    already short (365Scores' 'Q2', 'HT') or unrecognised passes through;
    empty -> None so the page falls back to plain LIVE."""
    t = (text or "").strip()
    if not t:
        return None
    m = _PERIOD_ORD_RE.match(t)
    if m:
        n, kind = m.group(1), m.group(2).lower()
        return f"{n}H" if kind == "half" else f"{_PERIOD_LETTER[kind]}{n}"
    low = t.lower()
    if low in ("halftime", "half time"):
        return "HT"
    if low in ("pause", "break", "intermission"):
        return "Break"
    if low in ("overtime", "extra time"):
        return "OT"
    return t[:12]


def scores365_game_clock(g, sport):
    """The "game_clock" for a live 365Scores game, or None on a break or
    when the feed has no time. Its hockey/basketball gameTimeDisplay
    ("08:13") already counts down; gameTime is the match minute in soccer
    and rugby. gameTimeAndStatusDisplayType 1 means "status only" (HT)."""
    if g.get("gameTimeAndStatusDisplayType") == 1:
        return None
    if sport in MINUTE_CLOCK_SPORTS:
        minute = int(g.get("gameTime") or 0)
        return f"{minute}'" if minute > 0 else None
    m = re.match(r"^(\d+):(\d\d)$", g.get("gameTimeDisplay") or "")
    return f"{int(m.group(1))}:{m.group(2)}" if m else None


def sofascore_game_clock(e, sport, sevens=False, now=None):
    """The "game_clock" for a live SofaScore event, or None on a break or
    when the feed has no usable timing. Worked out from "played" (seconds
    of game time so far, across all periods), not from when the period
    started: stoppages make those two drift many minutes apart."""
    t = e.get("time") or {}
    played = t.get("played")
    desc = ((e.get("status") or {}).get("description") or "").lower()
    if played is None:
        return None
    nth = re.match(r"^(\d)(?:st|nd|rd|th)\s+(?:quarter|period|half)$", desc)
    if sport in MINUTE_CLOCK_SPORTS:
        if not nth and "extra" not in desc:
            return None
        updated = t.get("playedLastUpdatedTimestamp")
        if updated:
            played += max(0, int((time.time() if now is None else now) - updated))
        minute = int(played) // 60 + 1
        if nth:  # don't run past the end of the half
            minute = min(minute, int(nth.group(1)) * (7 if sevens else 40))
        return f"{minute}'"
    length = t.get("periodLength")
    if not length:
        return None
    if nth:
        elapsed = played - (int(nth.group(1)) - 1) * length
    elif "overtime" in desc and t.get("overtimeLength"):
        elapsed = played - (t.get("totalPeriodCount") or 0) * length
        length = t["overtimeLength"]
        if elapsed > length:  # second overtime onwards
            elapsed %= length
    else:
        return None
    left = int(max(0, min(length, length - elapsed)))
    return f"{left // 60}:{left % 60:02d}"


def fetch_scores365_live_games(competition_ids):
    """Every currently-live 365Scores game in the given competitions. One
    request covers all of them - the endpoint takes a comma-separated
    competition list."""
    comps = ",".join(sorted({str(c) for c in competition_ids if c is not None}))
    if not comps:
        return []
    data = fetch_scores365_json(
        f"{SCORES365_GAMES_URL}current/?{SCORES365_COMMON_PARAMS}&competitions={comps}")
    return [g for g in (data or {}).get("games", [])
            if g.get("statusGroup") == SCORES365_STATUS_LIVE]


def fetch_sofascore_live_events(sports):
    """Every currently-live SofaScore event for the given sports ("hockey",
    "basketball", ...). One request per distinct sport; the endpoint returns
    ALL live events in that sport, not just this project's, so callers
    filter by tournament id.

    Only "inprogress" events are returned: the live feed can still list a
    game for a moment after it ends, and a finished event must be left to
    the season fetch - otherwise apply_live_state() would re-flag a real
    final as live."""
    slugs = {SOFASCORE_SPORT_SLUGS.get(s) for s in sports} - {None}
    events = []
    for slug in sorted(slugs):
        data = fetch_sofascore_json(f"/sport/{slug}/events/live")
        events.extend((data or {}).get("events", []))
    return [e for e in events if (e.get("status") or {}).get("type") == "inprogress"]


def fetch_live_matches(league_keys):
    """One pass over both live feeds, limited to the leagues in this run.
    Returns {league_key: [match, ...]}, each match in the usual dict shape
    with a running score and status="live"."""
    live_by_league = {}

    comp_to_key = {}
    for key in league_keys:
        cid = (LEAGUES.get(key) or {}).get("scores365_competition_id")
        if cid is not None:
            comp_to_key[str(cid)] = key
    if comp_to_key:
        try:
            games = fetch_scores365_live_games(comp_to_key.keys())
        except Exception as e:
            print(f"  !! live 365Scores fetch failed: {e}", file=sys.stderr)
            games = []
        for g in games:
            key = comp_to_key.get(str(g.get("competitionId")))
            if key:
                live_by_league.setdefault(key, []).extend(
                    parse_scores365_matches([g], key, include_live=True))

    tournament_to_key = {}
    for key in league_keys:
        tid = (LEAGUES.get(key) or {}).get("sofascore_tournament_id")
        if tid is not None:
            tournament_to_key[int(tid)] = key
    if tournament_to_key:
        sports = {LEAGUES[k].get("sport") for k in tournament_to_key.values()}
        try:
            events = fetch_sofascore_live_events(sports)
        except Exception as e:
            print(f"  !! live SofaScore fetch failed: {e}", file=sys.stderr)
            events = []
        for e in events:
            tid = ((e.get("tournament") or {}).get("uniqueTournament") or {}).get("id")
            key = tournament_to_key.get(tid)
            if key:
                live_by_league.setdefault(key, []).extend(
                    parse_sofascore_matches([e], key, LEAGUES[key], include_live=True))
    return live_by_league


def report_live_state(updated, awaiting):
    """One line per league whose live scores moved this run, or that's
    still holding a running score while waiting for the final - the
    per-game detail behind "-> live:" in the run output."""
    if not (updated or awaiting):
        return
    note = f"{updated} live score(s) updated"
    if awaiting:
        note += f", {awaiting} still awaiting the final score"
    print(f"  -> live: {note}")


def apply_live_state(matches, live_matches, previous_live=(), now=None):
    """Overlay this run's live scores onto a league's freshly merged
    matches, in place.

    `previous_live` is the league's stored matches that were flagged live
    before this run: a game that has dropped out of the live feed, but
    whose real result the season parse still doesn't have, keeps its last
    known score and stays flagged live - so the league keeps being
    re-fetched until the final lands, and the flag clears itself the moment
    a fresh parse supplies one (merge_league_matches() replaces the whole
    dict). That carry-over is dropped once the game is LIVE_SCORE_MAX_AGE
    old with still no final, rather than pinning the league open forever.
    Returns (updated, awaiting_final)."""
    now = now or datetime.now(timezone.utc)
    by_source = {}
    for m in matches:
        sid = m.get("source_id")
        if sid:
            by_source[sid] = m

    live_ids = set()
    updated = 0
    for lm in live_matches:
        if lm.get("status") != "live":
            # Only a genuinely in-progress game belongs here. A final that
            # leaked in from the live feed must not be flagged live (nor
            # overwrite the season fetch's result), or the league would be
            # re-fetched for hours over a game that's already over.
            continue
        sid = lm.get("source_id")
        if not sid:
            continue
        live_ids.add(sid)
        stored = by_source.get(sid)
        if stored is None:
            # A live game the season feed never handed us at all (a
            # rolling-window source that hasn't published it yet) - add it
            # outright rather than losing it.
            matches.append(lm)
            by_source[sid] = lm
            updated += 1
            continue
        if lm.get("score") != stored.get("score"):
            updated += 1
        stored["score"] = lm.get("score")
        stored["status"] = "live"
        stored.pop("clock", None)  # older runs' format
        for k in ("period", "game_clock"):
            if lm.get(k) is not None:
                stored[k] = lm[k]
            else:
                stored.pop(k, None)
        # A running score isn't decided in overtime yet, whatever an
        # earlier run left behind on this match.
        stored.pop("ot", None)
        stored.pop("pens", None)

    awaiting = 0
    for m in previous_live:
        sid = m.get("source_id")
        if not sid or sid in live_ids or not m.get("score"):
            continue
        stored = by_source.get(sid)
        if stored is None or stored.get("score") is not None:
            continue
        instant = _match_instant(m)
        if instant is not None and now - instant > LIVE_SCORE_MAX_AGE:
            # The source went quiet with no result - let the match read as
            # finished-but-scoreless instead (see LIVE_SCORE_MAX_AGE).
            continue
        stored["score"] = m["score"]
        stored["status"] = "live"
        awaiting += 1
    return updated, awaiting


def fetch_sofascore_standings_groups(cfg, key):
    """Resolve a "standings": {"sofascore_tournament_id", "sofascore_season_id"}
    config into the same {group_label: {"rows": [...], "legend": {}}} shape
    fetch_scores365_standings_groups() returns. Hockey tables here count
    overtime/shootout losses inside "losses" (SofaScore's own
    normaltimeLosses splits them out), matching how 365Scores' KHL table
    is shown."""
    standings_cfg = cfg["standings"]
    data = fetch_sofascore_json(
        f"/unique-tournament/{standings_cfg['sofascore_tournament_id']}"
        f"/season/{standings_cfg['sofascore_season_id']}/standings/total")
    ignore = [s.lower() for s in (standings_cfg.get("ignore_groups") or [])]
    result = {}
    for table in (data or {}).get("standings", []):
        rows_out = []
        for row in table.get("rows", []):
            # Skip placeholder slots for a not-yet-decided qualifier
            # ("Winner BC Prievidza / Kk Samobor" in Europe Cup Group G):
            # flagged disabled, no position, sorted to the top of the table.
            if (row.get("team") or {}).get("disabled") is True or row.get("position") is None:
                continue
            team = canonicalize_team_name((row.get("team") or {}).get("name"))
            if not team:
                continue
            scored, conceded = row.get("scoresFor"), row.get("scoresAgainst")
            rows_out.append({
                "team": team,
                "played": row.get("matches"),
                "win": row.get("wins"),
                "draw": row.get("draws") or None,
                "loss": row.get("losses"),
                "for": scored,
                "against": conceded,
                "diff": scored - conceded if scored is not None and conceded is not None else None,
                "points": row.get("points"),
                "highlight": None,
            })
        if rows_out:
            # A multi-group competition names each table "Champions
            # League 26/27, Group A" etc. - keep just the group part.
            label = table.get("name") or cfg["name"]
            if len(data["standings"]) > 1:
                label = label.rsplit(", ", 1)[-1]
            # Some feeds repeat the same competition as an extra table
            # (Rugby Europe Trophy's "2 Year Table") - ignored by name.
            if any(s in label.lower() for s in ignore):
                continue
            result[label] = {"rows": rows_out, "legend": {}}
    return result


def apply_standings_zones(group, zones):
    """Colour a table's rows by position from a "zones" list of (first,
    last, colour, label) - for sources like SofaScore/365Scores whose
    tables carry no highlight colours of their own."""
    for first, last, color, label in zones:
        for row in group["rows"][first - 1:last]:
            row["highlight"] = color
        group["legend"][color] = label
    return group


def normalize_date(iso_date, date_text, time_text):
    """Best-effort conversion of Wikipedia's date/time fields to YYYY-MM-DD / HH:MM."""
    date_out, time_out = None, None

    if iso_date:
        m = re.match(r"(\d{4}-\d{2}-\d{2})", iso_date)
        if m:
            date_out = m.group(1)
        tm = re.search(r"T(\d{2}:\d{2})", iso_date)
        if tm:
            time_out = tm.group(1)

    if not date_out and date_text:
        cleaned = re.sub(r"\[.*?\]", "", date_text).strip()
        for fmt in ("%d %B %Y", "%B %d, %Y", "%d %b %Y"):
            try:
                date_out = datetime.strptime(cleaned, fmt).strftime("%Y-%m-%d")
                break
            except ValueError:
                continue

    if not time_out and time_text:
        tm = re.search(r"(\d{1,2}:\d{2})", time_text)
        if tm:
            time_out = tm.group(1)

    return date_out, time_out


# A handful of clubs get written under two different names across the same
# league's own pages - typically its regular fixtures table using the short
# form while a less-frequently-edited section (e.g. a finals/bracket row)
# spells out the full official name. Left unmapped, a match scraped from
# each spelling reads as two different teams, so a since-resolved playoff
# slot (e.g. "Warrington Wolves" vs "Hull Kingston Rovers") sits alongside
# the same fixture scraped from the regular table ("Warrington Wolves" vs
# "Hull KR") as a ghost duplicate rather than the same stored match getting
# overwritten. Canonicalize to whichever spelling is this dataset's
# prevailing form for that club.
TEAM_NAME_ALIASES = {
    "hull kingston rovers": "Hull KR",
    "hull fc": "Hull F.C.",
    # Rugby union clubs: fixtures.json's stored names (originally from
    # ESPN) are the canonical short forms. 365Scores and SofaScore both
    # spell several clubs differently (short name, old sponsor name, or
    # official name instead of the common one). Without these, the same
    # real fixture reads as two different teams depending on which source
    # last wrote it, and shows up as a duplicate instead of one match
    # getting its score/date updated in place - and a club would read
    # differently in its domestic league than in the European cups.
    "bordeaux": "Bordeaux Begles",
    "rc vannes": "Vannes",
    "aviron bayonnais": "Bayonne",
    "clermont": "Clermont Auvergne",
    "lyon ou": "Lyon",
    "montpellier": "Montpellier Herault",
    "section paloise": "Pau",
    "racing-metro 92": "Racing 92",
    "stade français": "Stade Francais Paris",
    # SofaScore spellings (Top 14 / Premiership / URC / European cups).
    "asm clermont auvergne": "Clermont Auvergne",
    "lyon olympique universitaire": "Lyon",
    "montpellier hérault rugby": "Montpellier Herault",
    "rc toulon": "Toulon",
    "stade français paris": "Stade Francais Paris",
    "stade rochelais": "La Rochelle",
    "us arlequins perpignanais": "Perpignan",
    "union bordeaux bègles": "Bordeaux Begles",
    "harlequin fc": "Harlequins",
    "connacht rugby": "Connacht",
    "edinburgh rugby": "Edinburgh",
    "leinster rugby": "Leinster",
    "ulster rugby": "Ulster",
    "zebre rugby": "Zebre",
    "fidelity adt lions": "Lions",
    "vodacom bulls xv": "Bulls",
    "toyota cheetahs": "Cheetahs",
    # LNB Élite: 365Scores' "Chalon/Saone" (Chalon-sur-Saône) otherwise
    # matches the "Winner A/Winner B" placeholder pattern (see
    # PLACEHOLDER_TEAM_NAME_PATTERNS) and every one of its games gets
    # dropped as a not-yet-decided slot.
    "chalon/saone": "Chalon-sur-Saône",
    # Renamed mid-season by SofaScore (sponsor change). The games already
    # played were stored under the old name and are never re-matched (match
    # identity is the team pair + date), so each sat beside its re-fetched
    # copy as a duplicate. Mapped to the name SofaScore uses now.
    "glint korfez basket": "Biotekno Körfez Basket",
    "yukatel merkezefendi belediyesi basket": "Denizli Basket Spor Kulübü",
    "gence bc": "Gence BK Ganja",
    # 365Scores filed Fiji's 2026-10-24 Test in Tokyo under its sevens side,
    # next to the same game already stored as "Fiji".
    "fiji 7's": "Fiji",
    # FIBA qualifier standings say "Czechia", its matches "Czech Republic".
    "czechia": "Czech Republic",
    # Basketball clubs that SofaScore's European cups spell differently from
    # their domestic league (365Scores), so one club showed under two
    # names. Mapped to one stored name per club, without a sponsor where
    # there's a choice. A generic city name ("Strasbourg", "Cholet") is
    # kept as the target rather than used as a key: these aliases apply to
    # every sport, and a football Strasbourg must not be renamed.
    "alba berlin": "Alba Berlin",  # also "ALBA Berlin" - lookups are lowercased
    "bàsquet girona": "Basquet Girona",
    "bayern münchen": "Bayern Munich",
    "bamberg baskets": "Brose Bamberg",
    "barça basket": "Barcelona",
    "kosner baskonia": "Baskonia Vitoria",
    "surne bilbao basket": "Bilbao Basket",
    "río breogán": "Breogán",
    "élan chalon": "Chalon-sur-Saône",
    "cholet basket": "Cholet",
    # SofaScore added the sponsor mid-season, splitting the club in two.
    "kk crvena zvezda meridianbet": "KK Crvena zvezda",
    "tbb trier": "Gladiators Trier",  # renamed in 2015; 365Scores still has the old name
    "joventut badalona": "Joventut de Badalona",
    "sluc nancy basket": "Nancy",
    "nanterre 92": "Nanterre",
    "ea7 emporio armani milano": "Olimpia Milano",
    "ldlc asvel lyon-villeurbanne": "ASVEL Villeurbanne",
    "unahotels reggio emilia": "Pallacanestro Reggiana",
    "openjobmetis varese": "Pallacanestro Varese",
    "rasta vechta": "SC Rasta Vechta",
    "sig strasbourg": "Strasbourg",
    "unicaja": "Unicaja Málaga",
    "fitness first würzburg baskets": "Wurzburg Baskets",
    "roma basketball": "BC Roma SPQR"
}


def canonicalize_team_name(name: str) -> str:
    if not name:
        return name
    return TEAM_NAME_ALIASES.get(name.strip().lower(), name)


def clean_team_name(raw: str) -> str:
    """Strip bonus-point annotations like '(2 BP)' that get glued onto team names,
    wherever they land (prefix or suffix), and tidy whitespace."""
    cleaned = re.sub(r"\(\s*\d+\s*BP\s*\)", "", raw)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return canonicalize_team_name(cleaned)


# Literal placeholder text Wikipedia pages use in a team-name slot for a
# not-yet-determined playoff qualifier (e.g. NRL's wikitable rows, or
# Currie Cup's {{Rugbybox collapsible2|home={{Rut|TBC}}|...}} - unlike NPC's
# {{rugbybox}} usage, which leaves the {{Rut|}} argument empty instead of
# writing placeholder text into it, so it's already caught by the "empty
# team name" check in parse_rugbybox3_matches). A parser that finds one of
# these as a scraped team name should skip the row entirely rather than
# storing it - see is_placeholder_team_name() callers.
PLACEHOLDER_TEAM_NAMES = {"TBD", "TBC"}

# Some pages (e.g. Super League Rugby's results wikitable, for its
# Eliminators/semis before the regular season decides seeding) spell a
# not-yet-determined slot as a standings-position reference instead of a
# bare "TBD"/"TBC" - "4th place", "highest ranked winner", or a combined
# "Winner-of-game-A/Winner-of-game-B" slot like "Wigan/Leeds" - rather than
# literal placeholder text. Same story as PLACEHOLDER_TEAM_NAMES: once the
# real qualifier is known, the page rewrites that cell to the actual team
# name, which parses to a different (home, away) identity from the
# placeholder row, so merge_league_matches() would otherwise add it as a
# ghost duplicate alongside the real fixture instead of replacing it.
PLACEHOLDER_TEAM_NAME_PATTERNS = (
    re.compile(r"^\d+(?:st|nd|rd|th) place$", re.IGNORECASE),
    re.compile(r"^(?:highest|lowest) ranked (?:winner|loser)$", re.IGNORECASE),
    re.compile(r"^[^/]+/[^/]+$"),
    # NRL finals-week pages write a not-yet-decided slot as "Sydney
    # Roosters or Cronulla-Sutherland Sharks" until the earlier game is
    # played, then rewrite it to the winner - same ghost-duplicate story.
    re.compile(r"^.+\s+or\s+.+$", re.IGNORECASE),
    re.compile(r"^(?:winner|loser)s?\s+of\b", re.IGNORECASE),
)


# Real club names that happen to look like the "A/B" placeholder pattern
# above (sponsor-joined names, common in Estonian/Baltic basketball).
# Without this, every game they play is silently dropped - BC Kalev/Cramo's
# whole FIBA Europe Cup Group F schedule was missing from fixtures.json.
REAL_SLASH_TEAM_NAMES = {
    "bc kalev/cramo", "kalev/cramo", "taltech/alexela",
}


def is_placeholder_team_name(name: str) -> bool:
    if not name:
        return False
    cleaned = name.strip()
    if cleaned.lower() in REAL_SLASH_TEAM_NAMES:
        return False
    if cleaned.upper() in PLACEHOLDER_TEAM_NAMES:
        return True
    return any(p.match(cleaned) for p in PLACEHOLDER_TEAM_NAME_PATTERNS)


def strip_citations(text: str) -> str:
    """Strip inline citation markup that sometimes gets glued onto a venue
    field, e.g. a '<ref>{{cite news |url=...|title=...}}</ref>' or a bare
    '{{cite news|...}}' template with no surrounding <ref> tags. Wikipedia
    articles often source a venue change (e.g. a "home" team playing a
    neutral-venue game abroad) with an inline citation right after the
    venue name, which we don't want showing up in the UI."""
    if not text:
        return text
    # <ref ...>...</ref> and self-closing <ref ... />
    cleaned = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.DOTALL | re.IGNORECASE)
    cleaned = re.sub(r"<ref[^>]*/>", "", cleaned, flags=re.IGNORECASE)
    # Bare {{cite ...}} / {{Cite ...}} templates not wrapped in <ref> tags
    cleaned = re.sub(r"\{\{\s*[Cc]ite[^{}]*\}\}", "", cleaned)
    cleaned = strip_venue_templates(cleaned)
    # Rendered footnote references, e.g. "Allegiant Stadium [ b ]"
    cleaned = re.sub(r"\s*\[\s*[a-zA-Z0-9]{1,3}\s*\]", "", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    # "Gladsaxe Stadium , Søborg" - a stray space before a comma
    return re.sub(r"\s+,", ",", cleaned)


# Footnote-style templates glued onto a venue (e.g. "Xiaomi Arena, Riga,
# Latvia{{refn|group=note|name=Ukraine|...}}") - dropped entirely.
VENUE_NOTE_TEMPLATES = {"refn", "efn", "notetag", "note tag", "efn-ua", "efn-lr",
                        "efn-lg", "sfn", "ref label", "#tag:ref", "r", "rp"}
# Decorative templates with no useful visible text - dropped entirely.
VENUE_DROP_TEMPLATES = {"flagicon", "flagdeco", "flag icon"}


def strip_venue_templates(text):
    """Resolve the {{...}} templates left in a venue string to their
    visible text, innermost first so nested ones work: note templates
    ({{refn}}, {{NoteTag}}, {{efn}}...) vanish, {{ill|Stade Chanzy|lt=...|fr|...}}
    becomes its lt= text (else the first argument), and any other template
    (e.g. {{rus|Western Springs Stadium}}) becomes its first argument."""
    if not text or "{{" not in text:
        return text

    def repl(m):
        parts = m.group(1).split("|")
        name = parts[0].strip().lower()
        args = parts[1:]
        if name in VENUE_NOTE_TEMPLATES or name in VENUE_DROP_TEMPLATES:
            return ""
        named = {a.split("=", 1)[0].strip().lower(): a.split("=", 1)[1].strip()
                 for a in args if "=" in a}
        positional = [a.strip() for a in args if "=" not in a]
        if name in ("ill", "interlanguage link") and named.get("lt"):
            return named["lt"]
        return positional[0] if positional else ""

    prev = None
    while prev != text:
        prev = text
        text = re.sub(r"\{\{([^{}]*)\}\}", repl, text)
    return text


def clean_stored_venues(matches):
    """Re-run strip_citations() over venues already in fixtures.json, so
    ones stored before a cleanup rule existed (incl. completed leagues
    that are never re-fetched) get fixed too."""
    for m in matches:
        venue = m.get("venue")
        if isinstance(venue, str) and re.search(r"\{\{|\[|\s,", venue):
            m["venue"] = strip_citations(venue) or None


def strip_team_note_markers(name: str) -> str:
    """Strip Wikipedia's own footnote/marker annotations off a team name
    scraped from a fixtures/standings/attendance table:
      - a leading "x-"/"y-"/"z-" clinched-status marker (common on North
        American standings pages)
      - a trailing "[a]"-style footnote reference (e.g. Super League's
        Warrington Wolves/Hull KR groundshare notes)
      - a trailing short parenthetical marker like "(H)", "(A)", "(E)"
        (host/away designation on an international qualifying page, or a
        reserve/academy-side flag on a rugby league table)

    Left in place, any of these makes an otherwise-identical row read as a
    second, different-looking team for a club that already has its own
    proper row/fixtures elsewhere - which is exactly the kind of thing
    that silently double-counts a team (e.g. the Attendance tab groups
    fixtures.json matches by team name string, so "Warrington Wolves" and
    "Warrington Wolves [a]" become two separate rows for the same club)."""
    if not name:
        return name
    if name.strip().lower() in REAL_PARENTHETICAL_TEAM_NAMES:
        return canonicalize_team_name(name.strip())
    name = re.sub(r"^[xyz]\s*[-\u2013]\s*", "", name, flags=re.IGNORECASE)
    # Any single lowercase status letter, e.g. EFA/AFLE's "e – Raiders Tirol"
    name = re.sub(r"^[a-z]\s*[-\u2013]\s+", "", name)
    name = re.sub(r"\s*\[\s*[a-zA-Z0-9]{1,3}\s*\]\s*$", "", name)
    # Deliberately only these known footnote letters (Home/Away/reserves-
    # or-Expansion side/Reserves), not any short parenthetical - some
    # leagues' real team names legitimately end in a short parenthetical
    # disambiguator (e.g. Argentina's "Estudiantes (LP)"), which must
    # NOT be stripped here.
    name = re.sub(r"\s*\((?:H|A|E|R)\)\s*$", "", name, flags=re.IGNORECASE)
    # Table status markers: (C)hampions, (P)remiers, (L)eague leaders,
    # (Y) leaders' shield, (Q)ualified, NPC's (RU) runner-up / (RS)
    # Ranfurly Shield holder. Case-sensitive, and real club names that end
    # the same way are protected by REAL_PARENTHETICAL_TEAM_NAMES above.
    name = re.sub(r"\s*\((?:C|P|L|Y|Q|RU|RS)\)\s*$", "", name)
    return canonicalize_team_name(name.strip())


# Real club names whose disambiguator looks like a table status marker
# (Argentina: Talleres de Córdoba is written "Talleres (C)").
REAL_PARENTHETICAL_TEAM_NAMES = {"talleres (c)"}


def clean_stored_standings(data):
    """Re-run strip_team_note_markers() over every stored standings row, so
    tables stored before a marker rule existed (incl. completed leagues
    that are never re-fetched) get fixed too."""
    for groups in (data.get("standings") or {}).values():
        if not isinstance(groups, dict):
            continue
        for group in groups.values():
            for row in (group.get("rows") or []) if isinstance(group, dict) else []:
                if isinstance(row.get("team"), str):
                    row["team"] = strip_team_note_markers(row["team"])


def preceding_heading_breadcrumb(element, levels):
    """Return {level: heading_text} for the nearest heading at each given
    level that appears before `element` in document order - i.e. which
    section(s) this element sits inside, most specific included. Used to
    tag which pool/bracket and round a knockout match belongs to, straight
    from the page's own heading structure (e.g. h3 "Thirteenth-place
    bracket" > h4 "Thirteenth-place semi-finals") rather than hardcoding
    bracket shapes per tournament."""
    breadcrumb = {}
    remaining = set(levels)
    for h in element.find_all_previous(re.compile(r"^h[2-6]$")):
        level = int(h.name[1])
        if level in remaining:
            breadcrumb[level] = h.get_text(" ", strip=True)
            remaining.discard(level)
        if not remaining:
            break
    return breadcrumb


def parse_matches(html: str, league_key: str, cfg: dict):
    """
    Parse match boxes on the page. These are divs with
    itemtype="http://schema.org/SportsEvent" and class "vevent", using
    hCard-style markup: team names in .fn spans, venue in .location. No
    itemprop attributes are present, and the score is plain text between
    the two team names rather than its own element, so it's pulled out
    with a regex over the box's text. The box also carries a referee name
    in .attendee, but that isn't scraped/displayed.
    """
    soup = BeautifulSoup(html, "html.parser")
    matches = []

    for box in soup.select('[itemtype="http://schema.org/SportsEvent"]'):
        team_els = box.select(".fn")
        if len(team_els) < 2:
            continue

        home = clean_team_name(team_els[0].get_text(" ", strip=True))
        away = clean_team_name(team_els[1].get_text(" ", strip=True))
        if not home or not away:
            continue

        box_text = box.get_text(" ", strip=True)

        # Date, e.g. "27 June 2026"
        date_match = re.search(r"\b(\d{1,2} [A-Z][a-z]+ \d{4})\b", box_text)
        date_text = date_match.group(1) if date_match else None

        # Kick-off time, e.g. "18:00" (grab the first one - the box also
        # repeats times inside try/con-scoring detail like "40+3'", which
        # won't match this HH:MM pattern)
        time_match = re.search(r"\b(\d{1,2}:\d{2})\b", box_text)
        time_text = time_match.group(1) if time_match else None

        # Score sits as plain text between the two team names, before any
        # try/con/penalty detail - e.g. "25–24" or "104–7". Not present
        # for matches that haven't been played yet.
        score_match = re.search(r"\b(\d{1,3})\s*[–-]\s*(\d{1,3})\b", box_text)
        score = f"{score_match.group(1)}-{score_match.group(2)}" if score_match else None

        venue_el = box.select_one(".location")
        venue = venue_el.get_text(" ", strip=True) if venue_el else None
        if venue:
            venue = strip_citations(re.sub(r"\s+", " ", venue).strip())

        # Attendance shows up as plain text like "Attendance: 45,123" inside
        # the box, not its own element - same free-text situation as the
        # date/time/score fields above.
        attendance_match = re.search(r"Attendance:?\s*([\d,]+)", box_text, re.IGNORECASE)
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        date_out, time_out = normalize_date(None, date_text, time_text)
        offset = guess_utc_offset(venue, cfg.get("utc_offset"))
        utc = compute_utc(date_out, time_out, offset)

        group, round_name = None, None
        if cfg.get("tag_sections"):
            breadcrumb = preceding_heading_breadcrumb(box, levels=(3, 4))
            group = breadcrumb.get(3)
            round_name = breadcrumb.get(4)

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue,
                "attendance": attendance,
                "group": group,
                "round": round_name,
            }
        )

    return matches


def _safe_span(value):
    """Parse a colspan/rowspan attribute value as an int, defaulting to 1
    for anything missing or non-numeric (e.g. a legend row's
    colspan="100%")."""
    try:
        return int(value or 1)
    except ValueError:
        return 1


def table_to_grid(table):
    """
    Expand an HTML <table> into a full rectangular grid of cell text,
    resolving rowspan/colspan so that cells "carried down" from an earlier
    row (e.g. a venue shared by two matches) show up in every row they
    logically belong to, instead of only their originating row.

    Before reading each cell's text, strips any embedded "v t e" (view-
    talk-edit) navbar box - the standard Wikipedia widget (class contains
    "navbar", e.g. on many standings templates like NRL2026Ladder or
    2026 Super League regular season table) that lets editors jump to/
    edit the template, usually planted right in the header row's corner
    cell alongside "Team". Left in, its text ("v t e") glues onto that
    cell's real text (e.g. "Team" becomes "Team v t e"), which silently
    breaks _standings_column_role()'s exact-match lookup and makes the
    whole table look like it has no recognizable team column at all.
    """
    grid = []
    carry = {}  # col_index -> [remaining_rows, text]

    for row in table.find_all("tr"):
        cells = row.find_all(["td", "th"])
        cell_idx = 0
        row_out = {}
        col = 0

        while cell_idx < len(cells) or any(v[0] > 0 for v in carry.values()):
            if carry.get(col, [0])[0] > 0:
                row_out[col] = carry[col][1]
                carry[col][0] -= 1
                col += 1
                continue
            if cell_idx >= len(cells):
                break
            cell = cells[cell_idx]
            cell_idx += 1
            for navbar in cell.select(".navbar"):
                navbar.decompose()
            text = cell.get_text(" ", strip=True)
            # colspan/rowspan are occasionally non-numeric in the wild
            # (e.g. a legend row's colspan="100%") - not a valid HTML
            # table attribute value, but browsers/MediaWiki just render it
            # as a single column rather than erroring, so fall back to 1
            # here too instead of crashing the whole parse over one row.
            colspan = _safe_span(cell.get("colspan"))
            rowspan = _safe_span(cell.get("rowspan"))
            for i in range(colspan):
                row_out[col + i] = text
                if rowspan > 1:
                    carry[col + i] = [rowspan - 1, text]
            col += colspan

        width = (max(row_out.keys()) + 1) if row_out else 0
        grid.append([row_out.get(i, "") for i in range(width)])

    return grid


def find_header_row(grid):
    """Find the row that names the columns. With two-tier headers (e.g. a
    'Home/Score/Away/Match information' row above a 'Day & Time/Venue/
    Referee/Attendance' row), rowspan carries 'Home'/'Score'/'Away' down
    into the second row too, so both rows can look like candidates - pick
    whichever candidate row maps to the most distinct column roles.
    Returns (row_index, row) or (None, None) if no header row is found."""
    best_idx, best_row, best_score = None, None, -1
    for idx, row in enumerate(grid):
        lower = [c.lower() for c in row]
        has_home = any("home" in c for c in lower)
        has_away = any("away" in c for c in lower)
        if not (has_home and has_away):
            continue
        roles = map_columns(row)
        if len(roles) > best_score:
            best_idx, best_row, best_score = idx, row, len(roles)
    return best_idx, best_row


def map_columns(header_row):
    """Map semantic roles to column indices based on header text, so this
    works regardless of column order or exact header wording."""
    roles = {}
    for i, raw in enumerate(header_row):
        h = raw.lower()
        if "home" in h:
            roles["home"] = i
        elif "away" in h:
            roles["away"] = i
        elif "score" in h or "result" in h:
            roles["score"] = i
        elif "venue" in h:
            roles["venue"] = i
        elif "attendance" in h:
            roles["attendance"] = i
        elif ("day" in h and "time" in h) or ("date" in h and "time" in h):
            roles["datetime"] = i
        elif "date" in h:
            roles["date"] = i
        elif "time" in h:
            roles["time"] = i
    return roles


def to_24h(time_str):
    """Convert '5:00 pm' / '5:00 p.m.' / '17:00' style text to 'HH:MM'."""
    m = re.search(r"(\d{1,2}):(\d{2})\s*(a\.?m\.?|p\.?m\.?)?", time_str, re.IGNORECASE)
    if not m:
        return None
    hour, minute, ampm = int(m.group(1)), m.group(2), m.group(3)
    if ampm:
        ampm = ampm.lower().replace(".", "")
        if ampm == "pm" and hour != 12:
            hour += 12
        if ampm == "am" and hour == 12:
            hour = 0
    return f"{hour:02d}:{minute}"


def parse_day_month(text, year):
    """Parse '23 May' / 'Sat, 23 May' / '1 March' style text (no year) into
    YYYY-MM-DD using the league's configured year. Returns None if no
    day+month pattern is found (e.g. text is just a weekday like
    'Thursday' with the actual date only implied by a round heading)."""
    m = re.search(r"(\d{1,2})\s+([A-Za-z]+)", text)
    if not m:
        return None
    day, month = m.group(1), m.group(2)
    for fmt in ("%d %B %Y", "%d %b %Y"):
        try:
            return datetime.strptime(f"{day} {month} {year}", fmt).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return None


def parse_season_day_month(text, start_year):
    """parse_day_month() for a season that crosses New Year (e.g. the URC,
    September-June) and gives only "25 September"/"2 January": July-December
    dates fall in start_year, January-June in the year after."""
    date_out = parse_day_month(text, start_year)
    if date_out and int(date_out[5:7]) < 7:
        date_out = parse_day_month(text, start_year + 1)
    return date_out


WEEKDAYS = ("Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday")


def find_round_date_range(table, year):
    """
    Later rounds on pages like NRL's often give only a weekday name
    ('Thursday, 7:00 pm') rather than a full date, relying on a nearby
    heading like 'March 12-15' for context. Look at the text immediately
    preceding the table for that kind of range and return a
    {weekday_name: 'YYYY-MM-DD'} map covering every date in it.

    The range can cross a month boundary (e.g. 'July 30 - August 2'),
    in which case the second month name is present and applies to the
    end day instead of the start day's month.
    """
    date_range_re = re.compile(
        r"([A-Z][a-z]+)\s+(\d{1,2})\s*[–-]\s*(?:([A-Z][a-z]+)\s+)?(\d{1,2})\b"
    )
    preceding_text = table.find_previous(string=date_range_re)
    if not preceding_text:
        return {}
    m = date_range_re.search(preceding_text)
    if not m:
        return {}
    start_month, d1, end_month, d2 = m.groups()
    end_month = end_month or start_month
    d1, d2 = int(d1), int(d2)
    try:
        start = datetime.strptime(f"{d1} {start_month} {year}", "%d %B %Y")
        end = datetime.strptime(f"{d2} {end_month} {year}", "%d %B %Y")
    except ValueError:
        return {}
    if end < start:
        # end_month defaulted to start_month but the range actually wraps
        # into the next calendar year (e.g. a 'December 29 - 2' round) -
        # not expected for NRL specifically, but cheap to guard against.
        end = end.replace(year=end.year + 1)
    mapping = {}
    for offset in range((end - start).days + 1):
        dt = start + timedelta(days=offset)
        mapping[dt.strftime("%A")] = dt.strftime("%Y-%m-%d")
    return mapping


def resolve_date(combined_text, year, round_dates):
    """Try a full day+month first; if that's absent, fall back to matching
    a weekday name against the round's date range."""
    date_out = parse_day_month(combined_text, year)
    if date_out:
        return date_out
    wd_match = re.search(r"\b(" + "|".join(WEEKDAYS) + r")\b", combined_text)
    if wd_match and round_dates:
        return round_dates.get(wd_match.group(1))
    return None
BARE_ROW_RE = re.compile(
    r"\|align=right\|([^|]+)\|\|align=right\|\{\{ru-rt\|([A-Za-z]+)[^}]*\}\}"
    r"\|\|align=center\|(.+?)\|\|\{\{ru\|([A-Za-z]+)[^}]*\}\}\|\|(.*)"
)

# 3-letter country codes used by the {{ru|..}}/{{ru-rt|..}} templates on
# Nations Championship / Nations Cup style pages. Add more as needed -
# unrecognised codes just get displayed as-is (e.g. "XYZ").
RUGBY_COUNTRY_CODES = {
    "NZL": "New Zealand", "FRA": "France", "JPN": "Japan", "ITA": "Italy",
    "JAP": "Japan",  # non-standard, but what the 2026 Nations Championship Finals page uses
    "AUS": "Australia", "IRE": "Ireland", "FIJ": "Fiji", "WAL": "Wales",
    "RSA": "South Africa", "ENG": "England", "ARG": "Argentina", "SCO": "Scotland",
    "CAN": "Canada", "CHI": "Chile", "SAM": "Samoa", "TON": "Tonga",
    "USA": "United States", "ESP": "Spain", "ROM": "Romania", "ROU": "Romania",
    "URU": "Uruguay", "ZIM": "Zimbabwe", "GEO": "Georgia", "HKG": "Hong Kong",
    "POR": "Portugal",
    # Rugby league World Cup sides ({{rl|..}} codes)
    "COK": "Cook Islands", "LEB": "Lebanon", "PNG": "Papua New Guinea",
}


# 3-letter codes used by the {{bk|..}}/{{bk-rt|..}} templates on FIBA
# World Cup qualifying pages. These are FIBA/IOC-style codes and don't
# always match ISO-3166 (e.g. Nigeria is "NGR" not "NGA", DR Congo is
# "COD"). Unrecognised codes just display as-is (e.g. "XYZ").
BASKETBALL_COUNTRY_CODES = {
    # Africa
    "CPV": "Cape Verde", "SSD": "South Sudan", "LBA": "Libya", "CMR": "Cameroon",
    "TUN": "Tunisia", "NGR": "Nigeria", "GUI": "Guinea", "RWA": "Rwanda",
    "EGY": "Egypt", "ANG": "Angola", "SEN": "Senegal", "MAD": "Madagascar",
    "CIV": "Ivory Coast", "MLI": "Mali", "UGA": "Uganda", "COD": "DR Congo",
    "MAR": "Morocco", "ALG": "Algeria", "KEN": "Kenya", "BEN": "Benin",
    "MOZ": "Mozambique", "GAB": "Gabon", "GHA": "Ghana", "CGO": "Congo",
    "TAN": "Tanzania", "ZAM": "Zambia", "RSA": "South Africa",
    # Americas
    "USA": "United States", "CAN": "Canada", "MEX": "Mexico", "ARG": "Argentina",
    "BRA": "Brazil", "PUR": "Puerto Rico", "DOM": "Dominican Republic",
    "VEN": "Venezuela", "BAH": "Bahamas", "URU": "Uruguay", "PAN": "Panama",
    "COL": "Colombia", "CHI": "Chile", "PAR": "Paraguay", "IVB": "Virgin Islands",
    "JAM": "Jamaica", "BER": "Bermuda", "NCA": "Nicaragua", "CUB": "Cuba",
    "ECU": "Ecuador", "BOL": "Bolivia", "CRC": "Costa Rica", "HON": "Honduras",
    "ESA": "El Salvador", "GUA": "Guatemala", "BAR": "Barbados",
    "TRI": "Trinidad and Tobago", "ARU": "Aruba", "GUY": "Guyana",
    "SUR": "Suriname", "HAI": "Haiti", "ISV": "U.S. Virgin Islands",
    # Asia / Oceania
    "CHN": "China", "JPN": "Japan", "PHI": "Philippines", "IRI": "Iran",
    "LBN": "Lebanon", "JOR": "Jordan", "IND": "India", "KOR": "South Korea",
    "KAZ": "Kazakhstan", "AUS": "Australia", "NZL": "New Zealand",
    "TPE": "Chinese Taipei", "QAT": "Qatar", "KSA": "Saudi Arabia",
    "BRN": "Bahrain", "SYR": "Syria", "IRQ": "Iraq", "INA": "Indonesia",
    "HKG": "Hong Kong", "THA": "Thailand", "GUM": "Guam",
    # Europe
    "FRA": "France", "GER": "Germany", "ESP": "Spain", "ITA": "Italy",
    "GRE": "Greece", "TUR": "Turkey", "POL": "Poland", "SRB": "Serbia",
    "LTU": "Lithuania", "LAT": "Latvia", "BEL": "Belgium", "NED": "Netherlands",
    "ISL": "Iceland", "FIN": "Finland", "SWE": "Sweden", "POR": "Portugal",
    "GBR": "Great Britain", "ISR": "Israel", "MNE": "Montenegro",
    "BIH": "Bosnia and Herzegovina", "CRO": "Croatia", "SLO": "Slovenia",
    "UKR": "Ukraine", "HUN": "Hungary", "CZE": "Czech Republic", "EST": "Estonia",
    "GEO": "Georgia", "MKD": "North Macedonia", "ROU": "Romania", "BUL": "Bulgaria",
    "SUI": "Switzerland", "AUT": "Austria", "DEN": "Denmark", "NOR": "Norway",
    "LUX": "Luxembourg", "CYP": "Cyprus", "MLT": "Malta", "SVK": "Slovakia",
    "AZE": "Azerbaijan", "KOS": "Kosovo", "IRL": "Ireland", "ARM": "Armenia",
    "ALB": "Albania", "MDA": "Moldova", "AND": "Andorra", "SMR": "San Marino",
}

# Country name (lowercase, as it appears in a match's "location" field, or
# derived from the home team when location has no country) -> IANA
# timezone name. Using real timezone names (not a fixed UTC-offset number)
# is what lets Python's zoneinfo correctly apply daylight saving time for
# whatever specific date each match falls on - many of these countries
# (all of Europe, Canada, the Bahamas, etc.) are +1 hour different in
# summer vs winter, which a single hardcoded offset can't represent.
COUNTRY_TIMEZONES = {
    # Africa (little/no DST observed across these, but IANA handles it if so)
    "tunisia": "Africa/Tunis", "cameroon": "Africa/Douala", "egypt": "Africa/Cairo",
    "senegal": "Africa/Dakar", "angola": "Africa/Luanda", "mali": "Africa/Bamako",
    "ivory coast": "Africa/Abidjan", "côte d'ivoire": "Africa/Abidjan",
    "kenya": "Africa/Nairobi", "nigeria": "Africa/Lagos", "south africa": "Africa/Johannesburg",
    "morocco": "Africa/Casablanca", "algeria": "Africa/Algiers", "rwanda": "Africa/Kigali",
    "uganda": "Africa/Kampala", "south sudan": "Africa/Juba", "cape verde": "Atlantic/Cape_Verde",
    "libya": "Africa/Tripoli", "guinea": "Africa/Conakry", "mozambique": "Africa/Maputo",
    "dr congo": "Africa/Kinshasa", "democratic republic of the congo": "Africa/Kinshasa",
    "gabon": "Africa/Libreville", "ghana": "Africa/Accra", "congo": "Africa/Brazzaville",
    "tanzania": "Africa/Dar_es_Salaam", "zambia": "Africa/Lusaka", "madagascar": "Indian/Antananarivo",
    # Americas (many of these DO observe DST - this matters a lot in summer)
    "united states": "America/New_York", "canada": "America/Toronto",
    "mexico": "America/Mexico_City", "argentina": "America/Argentina/Buenos_Aires",
    "brazil": "America/Sao_Paulo", "puerto rico": "America/Puerto_Rico",
    "dominican republic": "America/Santo_Domingo", "venezuela": "America/Caracas",
    "bahamas": "America/Nassau", "uruguay": "America/Montevideo", "panama": "America/Panama",
    "colombia": "America/Bogota", "chile": "America/Santiago", "paraguay": "America/Asuncion",
    "virgin islands": "America/St_Thomas", "jamaica": "America/Jamaica",
    "bermuda": "Atlantic/Bermuda", "nicaragua": "America/Managua", "cuba": "America/Havana",
    "ecuador": "America/Guayaquil", "bolivia": "America/La_Paz", "costa rica": "America/Costa_Rica",
    "honduras": "America/Tegucigalpa", "el salvador": "America/El_Salvador",
    "guatemala": "America/Guatemala", "barbados": "America/Barbados",
    "trinidad and tobago": "America/Port_of_Spain", "aruba": "America/Aruba",
    "guyana": "America/Guyana", "suriname": "America/Paramaribo", "haiti": "America/Port-au-Prince",
    # Asia / Oceania (no DST in these countries)
    "china": "Asia/Shanghai", "japan": "Asia/Tokyo", "philippines": "Asia/Manila",
    "iran": "Asia/Tehran", "lebanon": "Asia/Beirut", "jordan": "Asia/Amman",
    "india": "Asia/Kolkata", "south korea": "Asia/Seoul", "kazakhstan": "Asia/Almaty",
    "australia": "Australia/Sydney", "new zealand": "Pacific/Auckland",
    "chinese taipei": "Asia/Taipei", "taiwan": "Asia/Taipei", "qatar": "Asia/Qatar",
    "saudi arabia": "Asia/Riyadh", "bahrain": "Asia/Bahrain", "syria": "Asia/Damascus",
    "iraq": "Asia/Baghdad", "indonesia": "Asia/Jakarta", "hong kong": "Asia/Hong_Kong",
    "thailand": "Asia/Bangkok", "united arab emirates": "Asia/Dubai", "kuwait": "Asia/Kuwait",
    "palestine": "Asia/Gaza", "guam": "Pacific/Guam",
    # Common neutral hosts for FIBA Asia qualifying windows (e.g. the Nov 2026
    # window in Seremban, Malaysia). Without these, guess_timezone() fell back
    # to the home team's country and shifted kickoffs by several hours.
    "malaysia": "Asia/Kuala_Lumpur", "singapore": "Asia/Singapore",
    "vietnam": "Asia/Ho_Chi_Minh", "mongolia": "Asia/Ulaanbaatar",
    "uzbekistan": "Asia/Tashkent", "oman": "Asia/Muscat",
    "macau": "Asia/Macau", "macao": "Asia/Macau",
    # Europe (all of these observe EU-wide DST, roughly late March - late October)
    "france": "Europe/Paris", "germany": "Europe/Berlin", "spain": "Europe/Madrid",
    "italy": "Europe/Rome", "greece": "Europe/Athens", "turkey": "Europe/Istanbul",
    "poland": "Europe/Warsaw", "serbia": "Europe/Belgrade", "lithuania": "Europe/Vilnius",
    "latvia": "Europe/Riga", "belgium": "Europe/Brussels", "netherlands": "Europe/Amsterdam",
    "iceland": "Atlantic/Reykjavik", "finland": "Europe/Helsinki", "sweden": "Europe/Stockholm",
    "portugal": "Europe/Lisbon", "great britain": "Europe/London", "united kingdom": "Europe/London",
    "israel": "Asia/Jerusalem", "montenegro": "Europe/Podgorica",
    "bosnia and herzegovina": "Europe/Sarajevo", "croatia": "Europe/Zagreb",
    "slovenia": "Europe/Ljubljana", "ukraine": "Europe/Kyiv", "hungary": "Europe/Budapest",
    "czech republic": "Europe/Prague", "czechia": "Europe/Prague", "estonia": "Europe/Tallinn",
    "georgia": "Asia/Tbilisi", "north macedonia": "Europe/Skopje", "romania": "Europe/Bucharest",
    "bulgaria": "Europe/Sofia", "switzerland": "Europe/Zurich", "austria": "Europe/Vienna",
    "denmark": "Europe/Copenhagen", "norway": "Europe/Oslo", "luxembourg": "Europe/Luxembourg",
    "cyprus": "Asia/Nicosia", "malta": "Europe/Malta", "slovakia": "Europe/Bratislava",
    "azerbaijan": "Asia/Baku", "kosovo": "Europe/Belgrade", "ireland": "Europe/Dublin",
    "armenia": "Asia/Yerevan", "albania": "Europe/Tirane", "moldova": "Europe/Chisinau",
    "andorra": "Europe/Andorra", "san marino": "Europe/Rome",
}

# Host-city overrides for countries that span multiple timezones, where the
# country-level default above would be wrong for certain cities (e.g. Perth
# is UTC+8 while the rest of Australia used for the country default is
# UTC+10/+11). Matched by substring against the match's combined
# venue+location text, checked BEFORE falling back to the country default.
CITY_TIMEZONE_OVERRIDES = {
    "perth": "Australia/Perth", "adelaide": "Australia/Adelaide",
    "darwin": "Australia/Darwin", "brisbane": "Australia/Brisbane",
    "vancouver": "America/Vancouver", "calgary": "America/Edmonton",
    "edmonton": "America/Edmonton",
    "winnipeg": "America/Winnipeg", "honolulu": "Pacific/Honolulu",
    "anchorage": "America/Anchorage", "denver": "America/Denver",
    "phoenix": "America/Phoenix", "los angeles": "America/Los_Angeles",
    "oakland": "America/Los_Angeles", "san diego": "America/Los_Angeles",
    "seattle": "America/Los_Angeles", "chicago": "America/Chicago",
    "manaus": "America/Manaus",
    # World Rugby Nations Cup / Nations Championship Americas-Pacific Series
    # host cities. Most of these are neutral venues for Samoa/Tonga (neither
    # of which has a COUNTRY_TIMEZONES entry, since they aren't playing in
    # their own country), so a city-level override is the only reliable way
    # to get these right - the home-team-country fallback in guess_timezone()
    # would otherwise silently guess wrong (or fail outright for Samoa/Tonga).
    "montevideo": "America/Montevideo",
    "vina del mar": "America/Santiago", "viña del mar": "America/Santiago",
    "santiago": "America/Santiago",
    "charlotte": "America/New_York",
    # Not Santiago, Chile - matched longest-first in guess_timezone(), so
    # these win over the bare "santiago" entry above.
    "santiago de compostela": "Europe/Madrid",
    "santiago del estero": "America/Argentina/Cordoba",
    # Canary Islands are an hour behind mainland Spain. "la laguna" also
    # has to beat "santiago" for "Pabellón Insular Santiago Martín, La Laguna".
    "la laguna": "Atlantic/Canary", "tenerife": "Atlantic/Canary",
    "las palmas": "Atlantic/Canary", "gran canaria": "Atlantic/Canary",
    "lanzarote": "Atlantic/Canary",
}


def _find_keyword_tz(text, table):
    """Longest keyword first, whole words only - so "oman" can't match
    inside "Romania" and "santiago de compostela" beats "santiago"."""
    for key in sorted(table, key=len, reverse=True):
        if re.search(rf"(?<!\w){re.escape(key)}(?!\w)", text):
            return table[key]
    return None


def guess_timezone(location_text, venue_text, home_country_name):
    """Work out the IANA timezone for a match: prefer a specific city
    override if one of our known multi-timezone cities appears in the
    venue/location text, then a country named directly in the location
    text, then fall back to the home team's own country (reliable for
    genuine home-and-away fixtures; less so for neutral-venue tournament
    windows, but those pages tend to state the host country explicitly
    in 'location' anyway, so the first check already covers them)."""
    combined = f"{venue_text or ''} {location_text or ''}".lower()
    tz_name = _find_keyword_tz(combined, CITY_TIMEZONE_OVERRIDES)
    if tz_name:
        return tz_name
    if location_text:
        tz_name = _find_keyword_tz(location_text.lower(), COUNTRY_TIMEZONES)
        if tz_name:
            return tz_name
    if home_country_name:
        return COUNTRY_TIMEZONES.get(home_country_name.lower())
    return None


def compute_utc_from_timezone(date_out, time_out, tz_name):
    """Like compute_utc(), but takes a real IANA timezone name instead of a
    fixed numeric offset, so DST is applied correctly for the specific
    date of each match."""
    if not date_out or not time_out or not tz_name:
        return None
    try:
        local_dt = datetime.strptime(f"{date_out} {time_out}", "%Y-%m-%d %H:%M")
        local_dt = local_dt.replace(tzinfo=ZoneInfo(tz_name))
    except Exception:
        return None
    return local_dt.astimezone(timezone.utc).isoformat()


def strip_wikilinks(text):
    """Turn '[[Article|Display text]]' / '[[Article]]' into just the
    visible display text."""
    def repl(m):
        inner = m.group(1)
        return inner.split("|")[-1]
    return re.sub(r"\[\[([^\]]+)\]\]", repl, text).strip()


def extract_bare_score(cell):
    """Pull the visible score out of a cell that's either a wikilink
    ('[[...|34-32]]') or plain text ('v' for not yet played)."""
    cell = cell.strip()
    if cell.startswith("[["):
        inner = cell[2:-2] if cell.endswith("]]") else cell[2:]
        visible = inner.split("|")[-1].strip()
    else:
        visible = cell
    if visible.lower() in ("v", "vs", "", "tba", "tbc", "tbd"):
        return None
    return visible.replace("–", "-").strip()


def parse_full_date(text):
    """Parse a date that already includes its year, e.g. '4 July 2026'."""
    m = re.search(r"(\d{1,2})\s+([A-Za-z]+)\s+(\d{4})", text)
    if not m:
        return None
    day, month, year = m.group(1), m.group(2), m.group(3)
    for fmt in ("%d %B %Y", "%d %b %Y"):
        try:
            return datetime.strptime(f"{day} {month} {year}", fmt).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return None


def parse_bare_table_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse the header-less pipe-table fixture format used by pages like
    '2026 Nations Championship' and '2026 World Rugby Nations Cup':

        |align=right|DATE||align=right|{{ru-rt|HOME}}||align=center|
        [[...|SCORE]]||{{ru|AWAY}}||VENUE [Attendance: N]

    (ru-rt = home/host team, ru = away team). No kickoff time is given in
    this format, only a date, so "time"/"utc" stay None for every match
    parsed this way.
    """
    default_offset = cfg.get("utc_offset")
    matches = []

    for line in wikitext.splitlines():
        m = BARE_ROW_RE.search(line)
        if not m:
            continue
        date_text, code1, score_cell, code2, venue_raw = m.groups()

        home = RUGBY_COUNTRY_CODES.get(code1.upper(), code1.upper())
        away = RUGBY_COUNTRY_CODES.get(code2.upper(), code2.upper())

        score = extract_bare_score(score_cell)
        date_out = parse_full_date(date_text)

        venue = strip_wikilinks(venue_raw)
        attendance_match = re.search(r"Attendance:\s*([\d,]+)", venue, re.IGNORECASE)
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None
        venue = re.sub(r"\s*Attendance:\s*[\d,]+", "", venue).strip()
        venue = strip_citations(venue) if venue else None

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": None,
                "utc": None,
                "venue": venue,
                "attendance": attendance,
            }
        )

    return matches


def parse_wikitable_matches(html: str, league_key: str, cfg: dict):
    """
    Parse plain wikitable-based results pages (NRL, Super League, AFLE,
    EFA style). Column order and exact header wording vary between pages,
    so columns are located by keyword rather than position - see
    map_columns(). Rowspan cells (shared date/venue across matches) are
    resolved via table_to_grid() before we ever look at column indices.
    """
    year = cfg.get("year", datetime.now().year)
    default_offset = cfg.get("utc_offset")
    soup = BeautifulSoup(html, "html.parser")
    matches = []

    for table in soup.find_all("table"):
        grid = table_to_grid(table)
        header_idx, header_row = find_header_row(grid)
        if not header_row:
            continue
        roles = map_columns(header_row)
        if "home" not in roles or "away" not in roles:
            continue

        round_dates = find_round_date_range(table, year)

        for row in grid[header_idx + 1:]:
            if len(row) <= max(roles.values()):
                continue

            home = row[roles["home"]].strip()
            away = row[roles["away"]].strip()
            # See strip_team_note_markers() - without this, a club that
            # picks up a footnote marker on some fixture rows (e.g. Super
            # League's Warrington Wolves/Hull KR groundshare note) ends up
            # stored under two different name strings across matches. The
            # Attendance tab groups fixtures.json matches by exact team
            # name, so that club would silently get split into two rows.
            home = strip_team_note_markers(home)
            away = strip_team_note_markers(away)
            if not home or not away:
                continue
            # Skip "Bye:" / "Source:" rows, which end up with identical
            # (colspan-merged) text repeated across every column.
            if home == away or "bye" in home.lower() or "source" in home.lower():
                continue
            # Skip not-yet-determined playoff slots (e.g. NRL finals rows
            # published before the bracket locks in, with "TBD"/"TBC"
            # standing in for the actual qualifier - see
            # PLACEHOLDER_TEAM_NAMES). Storing that literal text as a team
            # name creates a ghost fixture: once the real team is known, it
            # parses to a different (home, away, date) identity from the
            # placeholder row, so merge_league_matches() adds it as a new
            # match alongside rather than replacing the placeholder - see
            # parse_rugbybox3_matches()'s equivalent guard for the
            # rugbybox-template leagues.
            if is_placeholder_team_name(home) or is_placeholder_team_name(away):
                continue

            score = row[roles["score"]].strip() if "score" in roles else None
            score = re.sub(r"\*+$", "", score).strip() if score else None
            if score in ("", "–", "-", "v"):
                score = None

            venue = row[roles["venue"]].strip() if "venue" in roles else None
            venue = strip_citations(venue) if venue else None

            attendance = row[roles["attendance"]].strip() if "attendance" in roles else None
            attendance_match = re.search(r"([\d,]+)", attendance) if attendance else None
            attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

            date_out, time_out = None, None
            if "datetime" in roles:
                combined = row[roles["datetime"]]
                date_out = resolve_date(combined, year, round_dates)
                time_out = to_24h(combined)
            else:
                if "date" in roles:
                    date_cell = row[roles["date"]]
                    date_out = resolve_date(date_cell, year, round_dates)
                    if "time" not in roles:
                        # Some pages fold the kickoff time into the same
                        # "Date" column without a separate Time column or a
                        # "date/time"-worded header for map_columns to key
                        # off of - e.g. Super League's playoffs summary
                        # table heads it just "Date" with an HTML comment
                        # "<!--and time-->" that's invisible in the
                        # rendered header text, while the cells themselves
                        # read "18 September 2026, 20:00". Fall back to
                        # pulling a time out of the same cell rather than
                        # leaving it permanently None; to_24h() finds
                        # nothing (and stays a no-op) on a cell that really
                        # is date-only.
                        time_out = to_24h(date_cell)
                if "time" in roles:
                    time_out = to_24h(row[roles["time"]])

            if cfg.get("page_timezone"):
                # The page states one timezone for every row, wherever the
                # game was played - a venue override would double-convert.
                utc = compute_utc_from_timezone(date_out, time_out, cfg["page_timezone"])
            else:
                offset = guess_utc_offset(venue, default_offset)
                utc = compute_utc(date_out, time_out, offset)

            # American football pages (AFLE, EFA) use away-score-first in the
            # Result column. Older table layouts also invert the Home/Away
            # column labels (what's headed "Home" is actually the away team).
            # Newer table layouts correctly label columns "Away team"/"Home
            # team", so only the score direction needs fixing, not the teams.
            # Detect which format this table uses by checking whether the
            # "away" column header includes the word "team" - if it does, the
            # labels are correct and we only flip the score; if not, we also
            # swap the team assignments. Both formats then produce the same
            # home/away attribution so duplicates merge naturally.
            if cfg.get("swap_home_away"):
                away_header = header_row[roles["away"]].lower()
                if "team" not in away_header:
                    home, away = away, home
                if score:
                    sm = re.match(r"^\s*(\d{1,3})\s*[-\u2013]\s*(\d{1,3})\s*$", score)
                    if sm:
                        score = f"{sm.group(2)}-{sm.group(1)}"

            matches.append(
                {
                    "league": league_key,
                    "home": home,
                    "away": away,
                    "score": score,
                    "date": date_out,
                    "time": time_out,
                    "utc": utc,
                    "venue": venue if venue else None,
                    "attendance": attendance,
                }
            )

    return matches


def _extract_wikitable_cells(row_chunk):
    """Pull cell text out of one wikitext table row (the lines between two
    "|-" row markers). Each cell lives on its own "!..." or "|..." line;
    an attribute list before the last "|" on that line (align=, style=,
    colspan=, etc.) is dropped, HTML tags and wikilinks are stripped, and
    external links like "[https://... Recap]" are reduced to their
    display text. Returns cell text in on-page order."""
    cells = []
    for line in row_chunk.split("\n"):
        line = line.strip()
        if not line or line.startswith("{|") or line.startswith("|}"):
            continue
        if line[0] not in "!|":
            continue
        rest = line[1:]
        content = rest.split("|", 1)[1] if "|" in rest else rest
        content = re.sub(r"<[^>]+>", "", content)
        content = re.sub(r"\[https?://\S+\s+([^\]]+)\]", r"\1", content)
        content = strip_wikilinks(content)
        cells.append(content.strip())
    return cells


def cfl_team_utc_offset(team_name, date_out, default_offset):
    """CFL_TEAM_UTC_OFFSETS, an hour earlier once daylight time ends (the
    first Sunday of November) - the playoffs run into mid-November, and
    their rows' zone labels aren't always real abbreviations (e.g.
    Edmonton's "5:30 p.m. ABT"). Saskatchewan stays on CST all year."""
    offset = CFL_TEAM_UTC_OFFSETS.get(team_name, default_offset)
    if offset is None or not date_out or team_name == "Saskatchewan Roughriders":
        return offset
    d = datetime.strptime(date_out, "%Y-%m-%d").date()
    nov1 = d.replace(month=11, day=1)
    dst_end = nov1 + timedelta(days=(6 - nov1.weekday()) % 7)
    return offset - 1 if d >= dst_end else offset


def parse_cfl_date(text, year):
    """Parse CFL schedule dates like 'Sat, June 6' / 'Fri, Jul 31' /
    'Sat, Sept 19' (weekday prefix, full or abbreviated month, no year -
    the year comes from the league config instead)."""
    if not text:
        return None
    cleaned = re.sub(r"^[A-Za-z]+,\s*", "", text.strip())
    cleaned = re.sub(r"\bSept\b", "Sep", cleaned)
    m = re.search(r"([A-Za-z]+)\.?\s+(\d{1,2})", cleaned)
    if not m:
        return None
    month, day = m.group(1), m.group(2)
    for fmt in ("%b %d", "%B %d"):
        try:
            dt = datetime.strptime(f"{month} {day}", fmt)
            return dt.replace(year=year).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return None


def extract_cfl_time(text):
    """Parse '7:00 p.m. EDT' style text into ('19:00', utc_offset_hours).
    Either element can come back None if that part isn't present/known."""
    if not text:
        return None, None
    # Postseason rows write the gap as "1:00&nbsp;p.m. EDT".
    text = text.replace("&nbsp;", " ").replace("\xa0", " ")
    time_out = None
    m = re.search(r"(\d{1,2}):(\d{2})\s*([ap])\.?\s*m\.?", text, re.IGNORECASE)
    if m:
        hour, minute, ampm = int(m.group(1)), m.group(2), m.group(3).lower()
        if ampm == "p" and hour != 12:
            hour += 12
        if ampm == "a" and hour == 12:
            hour = 0
        time_out = f"{hour:02d}:{minute}"
    tzm = re.search(r"\b(EDT|EST|ET|CDT|CST|CT|MDT|MST|MT|PDT|PST|PT)\b", text)
    offset = CFL_TZ_OFFSETS.get(tzm.group(1)) if tzm else None
    return time_out, offset


def parse_cfl_schedule(wikitext: str, league_key: str, cfg: dict, team_name: str):
    """
    Parse one CFL team's season-schedule table. Each row names only the
    *opponent* ("vs. Toronto Argonauts" / "at. Toronto Argonauts"), not
    both teams, so this only keeps "vs." (home) rows - the corresponding
    "at." row on the opponent's own page is skipped - so each match is
    produced exactly once no matter how many team pages get parsed.
    Column positions aren't assumed to be fixed; each field is located by
    matching its own shape (a date-like cell, a HH:MM am/pm cell, a
    vs./at. cell, a W/L-scoreline cell) so minor per-page layout
    differences don't break parsing.
    """
    year = cfg.get("year", datetime.now().year)
    default_offset = cfg.get("utc_offset")
    matches = []

    # CFL team-season pages put Preseason / Regular season / Postseason
    # games in their own separate schedule tables, each under its own big
    # section heading (e.g. "==Preseason==" ... "===Schedule===" ... {|
    # ... |} ... "==Regular season==" ... "===Standings===" ... "===Schedule==="
    # ... {| ... |}). The nearest heading right above a given table is
    # usually the "Schedule"/"Standings" subheading, not the Preseason/
    # Regular season one - so rather than just taking whatever heading
    # comes right before the table, only headings whose own text names an
    # actual section (Preseason/Regular season/Postseason) update which
    # section we're in; a "Schedule" or "Standings" subheading in between
    # is simply ignored, and the state carries through it. "=" counts on
    # each side aren't assumed to match (some pages have malformed heading
    # markup like "=Preseason==").
    section_headings = []
    for m in re.finditer(r"^={1,6}\s*([^=\n]+?)\s*={1,6}\s*$", wikitext, re.MULTILINE):
        text = m.group(1).strip()
        if re.search(r"pre[- ]?season", text, re.IGNORECASE):
            section_headings.append((m.start(), "preseason"))
        elif re.search(r"regular[- ]?season", text, re.IGNORECASE):
            section_headings.append((m.start(), "regular"))
        elif re.search(r"post[- ]?season|play-?offs?", text, re.IGNORECASE):
            section_headings.append((m.start(), "postseason"))

    def section_at(pos):
        section = None
        for hpos, sec in section_headings:
            if hpos >= pos:
                break
            section = sec
        return section

    # Postseason schedule tables name the opponent bare ("Winnipeg Blue
    # Bombers", no "vs."/"at") on the host's page, while the visitor's page
    # may or may not say "at ...". So a bare-opponent postseason row is only
    # read as a home game if its venue is one this team hosted at in the
    # regular season (collected from its "vs." rows below) - or, for the
    # neutral-site Grey Cup, if the row names it. Those rows wait in
    # `postseason_rows` until every "vs." row's venue is known.
    league_teams = set((cfg.get("team_pages") or {}).values())
    home_venues = set()
    postseason_rows = []

    for block_match in re.finditer(r"\{\|.*?\n\|\}", wikitext, re.DOTALL):
        block = block_match.group(0)
        block_section = section_at(block_match.start())
        if block_section == "preseason":
            continue  # preseason games don't count as part of the season schedule
        if not re.search(r"\|\s*(?:vs\.|at)\s+\S", block) and block_section != "postseason":
            continue  # not the schedule table (draft picks, standings, roster, ...)

        current_section = None
        for chunk in re.split(r"\n\|-[^\n]*\n", block):
            cells = _extract_wikitable_cells(chunk)
            has_opponent = any(re.match(r"^(vs\.|at)\s+\S", c) for c in cells)
            bare_opponent = block_section == "postseason" and not has_opponent and any(
                c in league_teams for c in cells)
            has_opponent = has_opponent or bare_opponent

            if not has_opponent:
                # Not a game row - possibly a section-divider row (e.g. a
                # colspan'd "'''Preseason'''" / "'''Regular Season'''"
                # sub-header sitting inside this same table, rather than a
                # separate table under its own wiki heading, on pages laid
                # out that way instead). Track which section we're in so
                # preseason rows can be skipped even though they live in
                # the same {| ... |} block as the regular-season rows.
                divider_text = " ".join(cells)
                if re.search(r"pre[- ]?season", divider_text, re.IGNORECASE):
                    current_section = "preseason"
                elif re.search(r"regular[- ]?season|post[- ]?season|play-?offs?", divider_text, re.IGNORECASE):
                    current_section = None
                continue

            if current_section == "preseason":
                continue  # preseason games don't count as part of the season schedule

            if len(cells) < 4 or any("bye" in c.lower() for c in cells):
                continue

            if bare_opponent:
                opp_idx = next(i for i, c in enumerate(cells) if c in league_teams)
                prefix, opponent = None, cells[opp_idx]
            else:
                opp_idx = next(
                    (i for i, c in enumerate(cells) if re.match(r"^(vs\.|at)\s+\S", c)), None
                )
                if opp_idx is None:
                    continue
                prefix, opponent = re.match(r"^(vs\.|at)\s+(.*)", cells[opp_idx]).groups()
            opponent = opponent.strip()
            home, away = (opponent, team_name) if prefix == "at" else (team_name, opponent)
            if home != team_name:
                continue  # this same match shows up as an "at." row on the away team's page

            date_text = next(
                (c for c in cells[:opp_idx] if re.search(r"[A-Za-z]{3,9}\.?\s*\d{1,2}\b", c)), None
            )
            time_text = next(
                (c for c in cells if re.search(r"\d{1,2}:\d{2}(?:\s|&nbsp;)*[ap]\.?\s*m\.?", c, re.IGNORECASE)),
                None,
            )
            score_text = next(
                (c for c in cells[opp_idx + 1:] if re.search(r"\b\d{1,3}\s*[-–]\s*\d{1,3}\b", c)),
                None,
            )

            venue_text = None
            attendance = None
            for c in cells[opp_idx + 1:]:
                if not c or c == score_text:
                    continue
                if re.match(r"^[\d,]+$", c):  # attendance
                    attendance = c.replace(",", "")
                    continue
                if re.match(r"^\d{1,2}[-–]\d{1,2}$", c):  # W-L record
                    continue
                if re.search(r"\b(TSN|RDS|CBSSN|ESPN|CBS)\b", c):  # TV networks
                    continue
                if "http" in c.lower() or c.lower().startswith("recap"):
                    continue
                if venue_text is None:
                    venue_text = c

            date_out = parse_cfl_date(date_text, year)
            time_out, tz_offset = extract_cfl_time(time_text)

            score = None
            if score_text:
                sm = re.search(r"(\d{1,3})\s*[-–]\s*(\d{1,3})", score_text)
                if sm:
                    score = f"{sm.group(1)}-{sm.group(2)}"

            offset = tz_offset if tz_offset is not None else guess_utc_offset(
            venue_text, cfl_team_utc_offset(team_name, date_out, default_offset)
            )

            utc = compute_utc(date_out, time_out, offset)

            match = {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue_text,
                "attendance": attendance,
            }
            if bare_opponent:
                postseason_rows.append((match, " ".join(cells)))
                continue
            if prefix == "vs." and venue_text:
                home_venues.add(venue_text)
            matches.append(match)

    for match, row_text in postseason_rows:
        if match["venue"] in home_venues or re.search(r"grey\s+cup", row_text, re.IGNORECASE):
            matches.append(match)

    return matches


def find_templates(wikitext, name):
    """Find all {{name|...}} calls in wikitext (brace-depth aware, so
    nested templates like {{vb-rt|TUR}} inside don't confuse matching).
    Returns the raw inner text of each call (without the outer {{ }})."""
    results = []
    search_str = "{{" + name
    idx = 0
    while True:
        start = wikitext.find(search_str, idx)
        if start == -1:
            break
        depth = 0
        i = start
        end = None
        while i < len(wikitext) - 1:
            if wikitext[i:i + 2] == "{{":
                depth += 1
                i += 2
                continue
            if wikitext[i:i + 2] == "}}":
                depth -= 1
                i += 2
                if depth == 0:
                    end = i
                    break
                continue
            i += 1
        if end is None:
            break
        results.append(wikitext[start + 2:end - 2])
        idx = end
    return results


def split_template_params(inner):
    """Split a template's inner content on top-level pipes, ignoring pipes
    nested inside {{...}} sub-templates or [[...]] links."""
    params = []
    brace_depth = 0
    bracket_depth = 0
    current = []
    i = 0
    while i < len(inner):
        two = inner[i:i + 2]
        if two == "{{":
            brace_depth += 1
            current.append(two)
            i += 2
            continue
        if two == "}}":
            brace_depth -= 1
            current.append(two)
            i += 2
            continue
        if two == "[[":
            bracket_depth += 1
            current.append(two)
            i += 2
            continue
        if two == "]]":
            bracket_depth -= 1
            current.append(two)
            i += 2
            continue
        if inner[i] == "|" and brace_depth == 0 and bracket_depth == 0:
            params.append("".join(current))
            current = []
            i += 1
            continue
        current.append(inner[i])
        i += 1
    params.append("".join(current))
    return params


_HEADING_RE = re.compile(r"^(={2,6})\s*(.+?)\s*\1\s*$", re.MULTILINE)


def find_wikitext_section(wikitext, heading_text):
    """Find the first heading (any level 2-6) whose text matches
    `heading_text` (case-insensitive, after stripping wikilinks/templates
    off the heading itself), and return (level, content) where content
    spans from just after that heading line to the start of the next
    heading whose level is <= it (or the end of the document). Returns
    (None, None) if no heading matches.

    Used to slice out one section (e.g. "Play-offs") from a full article,
    and again to slice a single round (e.g. "BIG4") out of that section,
    so match-box templates get attributed to the right round without
    hardcoding byte offsets."""
    headings = list(_HEADING_RE.finditer(wikitext))
    for i, m in enumerate(headings):
        level = len(m.group(1))
        title = strip_wikilinks(re.sub(r"\{\{[^{}]*\}\}", "", m.group(2))).strip()
        if title.lower() != heading_text.lower():
            continue
        start = m.end()
        end = len(wikitext)
        for nxt in headings[i + 1:]:
            if len(nxt.group(1)) <= level:
                end = nxt.start()
                break
        return level, wikitext[start:end]
    return None, None


_BRACKET_PARAM_RE = re.compile(r"^RD(\d+)(?:-(seed|team|score)(\d+))?$")


def parse_bracket_template(inner):
    """Parse the inner params of an {{NTeamBracket}}-family template
    (e.g. {{4TeamBracket|RD1=...|RD1-seed1=1|RD1-team1=...|RD1-score1=...
    |RD2=...|...}}) into {round_number: {"label": str, "seed": {slot:
    val}, "team": {slot: val}, "score": {slot: val}}}. Slot numbers are
    1-based and pair up (1,2), (3,4), ... into matches - see
    build_bracket_rounds()."""
    rounds = {}
    for raw_param in split_template_params(inner):
        if "=" not in raw_param:
            continue
        key, val = raw_param.split("=", 1)
        key = key.strip()
        # A round-transition comment (e.g. "<!-- Semi-finals -->", used to
        # mark where the next RD block starts) sits on its own line right
        # after the last param of the previous round, with no "|" between
        # it and that param's value - so it gets swept into that value
        # otherwise (e.g. an empty RD1-score8 ends up as literally
        # "<!-- Semi-finals -->", and a round's RD*-label like
        # "[[#Final|Final]]" picks up the *next* round's leading comment).
        val = re.sub(r"<!--.*?-->", "", val, flags=re.S).strip()
        m = _BRACKET_PARAM_RE.match(key)
        if not m:
            continue
        rd = int(m.group(1))
        field, idx = m.group(2), m.group(3)
        rnd = rounds.setdefault(rd, {"label": None, "seed": {}, "team": {}, "score": {}})
        if field is None:
            rnd["label"] = val
        else:
            rnd[field][int(idx)] = val
    return rounds


# Bracket-team templates whose argument is the actual text to keep (just a
# formatting wrapper) rather than an icon/flag to drop outright - e.g.
# Super League's "{{nowrap|{{leagueicon|Warrington|12}} [[Warrington
# Wolves|Warrington]]}}" uses {{nowrap|...}} purely so the longer team
# names don't awkwardly line-wrap in the rendered bracket. NPC's bracket
# likewise wraps each team as {{Rut|Canterbury}} and each venue as
# {{Rus|Semenoff Stadium}} - the argument is the name itself, not an icon.
_BRACKET_WRAPPER_TEMPLATES = {"nowrap", "rut", "rus"}


def clean_bracket_team(raw):
    """Strip a bracket template's team cell (e.g. '{{flagicon|DEN}}
    [[Nordic Storm]]') down to the plain display name."""
    if raw is None:
        return None
    text = raw
    # Repeatedly resolve the innermost {{...}} template (one with no
    # further {{ }} nested inside it) until none remain, so a wrapper
    # template around an icon template (both are {{...}}) gets unwrapped
    # one layer at a time instead of a single non-recursive pass either
    # missing the outer one or - if it deleted wholesale like the icon
    # case below - taking the wrapper's actual text content down with it.
    while True:
        m = re.search(r"\{\{([^{}|]+)(\|[^{}]*)?\}\}", text)
        if not m:
            break
        name = m.group(1).strip().lower()
        if name in _BRACKET_WRAPPER_TEMPLATES:
            arg = m.group(2) or ""
            replacement = arg[1:] if arg.startswith("|") else ""
        else:
            replacement = ""
        text = text[:m.start()] + replacement + text[m.end():]
    text = strip_wikilinks(text)
    # Bold/italic wiki markup ('''Sydney''' = the team that advanced) -
    # two or more apostrophes, so a real one like "Hawke's Bay" survives.
    text = re.sub(r"'{2,}", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    return text or None


def clean_bracket_score(raw):
    if raw is None:
        return None
    text = strip_wikilinks(raw).strip()
    if not text:
        return None
    try:
        return int(text)
    except ValueError:
        return text


def clean_bracket_seed(raw):
    """Numeric seeds come back as ints; a division-style seed like CFL's
    "E2"/"W4" is kept as its text rather than dropped."""
    if raw is None:
        return None
    text = strip_wikilinks(raw).strip()
    if not text:
        return None
    return int(text) if text.isdigit() else text


_LABEL_DATE_RE = re.compile(r"^([A-Za-z]+)\.?\s+(\d{1,2}):?$")


def split_bracket_round_label(raw, year):
    """Split a round label that packs its date (and venue) in with the
    round name using <br>s - CFL's "October 31:<br>Division semi-finals"
    or "November 15:<br>[[113th Grey Cup]]<br>[[McMahon Stadium]] –
    [[Calgary]]" - into (label, date, venue). A label with no leading
    "Month Day:" piece (every other bracket so far) comes back as just
    (label, None, None)."""
    pieces = [clean_bracket_team(p) for p in re.split(r"<br\s*/?>", raw or "", flags=re.I)]
    pieces = [p for p in pieces if p]
    date_out = None
    if year and len(pieces) > 1:
        m = _LABEL_DATE_RE.match(pieces[0])
        if m:
            for fmt in ("%B %d", "%b %d"):
                try:
                    date_out = datetime.strptime(f"{m.group(1)} {m.group(2)}", fmt).replace(
                        year=year).strftime("%Y-%m-%d")
                    break
                except ValueError:
                    continue
            if date_out:
                pieces = pieces[1:]
    if not date_out:
        return (" ".join(pieces) or None), None, None
    return pieces[0], date_out, (", ".join(pieces[1:]) or None)


_ROUND_TEMPLATE_RE = re.compile(r"^Round(\d+)$")
_ROUND_DATE_PLACE_RE = re.compile(r"^(\d{1,2})\s+([A-Za-z]+)")


def parse_round_template(inner, n_teams, year):
    """Parse a {{Round4}}/{{Round8}}/... bracket - unlike {{NTeamBracket}}
    its matches are unnamed positional params, five per match in bracket
    order ("|7 November – [[Venue|City]]|{{rl|NZL}}|34|{{rl|TON}}|10"),
    with the round labels as named RD1=/RD2=/... params. Round r holds
    n_teams / 2**r matches. Returns the same [{label, matches}] shape as
    build_bracket_rounds(). Teams written as {{rl|CODE}} flag templates
    are resolved to country names (see _resolve_rl_flag_team)."""
    labels = {}
    positional = []
    # Strip comments first - the "<!-- Date-Place|Team 1|... -->" legend
    # has pipes of its own that would otherwise be split as params.
    inner = re.sub(r"<!--.*?-->", "", inner, flags=re.S)
    for raw in split_template_params(inner)[1:]:  # [0] is "Round4" itself
        val = raw.strip()
        m = re.match(r"^\s*RD(\d+)\s*=(.*)$", val, flags=re.S)
        if m:
            labels[int(m.group(1))] = m.group(2).strip()
        elif "=" in val.split("{{")[0].split("[[")[0]:
            continue  # other named params (3rdplace=, bold_winner=, ...)
        else:
            positional.append(val)
    rounds = []
    pos = 0
    rd = 1
    n_matches = n_teams // 2
    while n_matches >= 1:
        matches = []
        for _ in range(n_matches):
            row = positional[pos:pos + 5]
            pos += 5
            row += [""] * (5 - len(row))
            date_place, t1, s1, t2, s2 = row
            date_out = venue = None
            parts = re.split(r"\s+[–—-]\s+", date_place, maxsplit=1)
            dm = _ROUND_DATE_PLACE_RE.match(clean_bracket_team(parts[0]) or "")
            if dm and year:
                try:
                    date_out = datetime.strptime(
                        f"{dm.group(1)} {dm.group(2)} {year}", "%d %B %Y").strftime("%Y-%m-%d")
                except ValueError:
                    pass
            if len(parts) > 1:
                venue = clean_bracket_team(parts[1])
            matches.append({
                "seed1": None,
                "team1": clean_bracket_team(_resolve_rl_flag_team(t1)),
                "score1": clean_bracket_score(s1),
                "seed2": None,
                "team2": clean_bracket_team(_resolve_rl_flag_team(t2)),
                "score2": clean_bracket_score(s2),
                "date": date_out,
                "venue": venue,
            })
        label = clean_bracket_team(labels.get(rd)) or f"Round {rd}"
        rounds.append({"label": label, "matches": matches})
        rd += 1
        n_matches //= 2
    return rounds


def build_bracket_rounds(rounds_by_num, year=None):
    """Turn parse_bracket_template()'s {round_number: {...}} dict into the
    ordered [{label, matches: [{seed1,team1,score1,seed2,team2,score2},
    ...]}] shape matches.html's Playoffs tab expects. Slots are paired
    (1,2), (3,4), ... in ascending order; a round with an odd slot left
    over (a bye) just drops that trailing slot rather than guessing an
    opponent for it. A bracket with byes (CFL: only RD1 slots 3/4 and
    7/8 are filled) just has fewer RD1 matches, each feeding the RD2
    match at the same position. `year` lets a round label's own date
    (see split_bracket_round_label) be read onto its matches."""
    rounds = []
    for rd in sorted(rounds_by_num):
        r = rounds_by_num[rd]
        label, label_date, label_venue = split_bracket_round_label(r["label"], year)
        slots = sorted(r["team"])
        matches = []
        for i in range(0, len(slots) - 1, 2):
            s1, s2 = slots[i], slots[i + 1]
            matches.append({
                "seed1": clean_bracket_seed(r["seed"].get(s1)),
                "team1": clean_bracket_team(r["team"].get(s1)),
                "score1": clean_bracket_score(r["score"].get(s1)),
                "seed2": clean_bracket_seed(r["seed"].get(s2)),
                "team2": clean_bracket_team(r["team"].get(s2)),
                "score2": clean_bracket_score(r["score"].get(s2)),
                "date": label_date,
                "venue": label_venue,
            })
        rounds.append({"label": label or f"Round {rd}", "matches": matches})
    return rounds


_BOX_TEMPLATE_NAME_RE = re.compile(r"\{\{\s*([A-Za-z][A-Za-z0-9 _-]*?[Bb]ox)\b")


def enrich_bracket_round_dates_venues(section_text, round_label, matches):
    """Fill in date/venue on a round's matches from the individual
    '{{...box}}' match templates (e.g. {{Americanfootballbox}}) under that
    round's own subheading, matched to bracket slots positionally - on
    every page seen so far, a round's box templates appear in the same
    seed-pair order as its bracket slots (RD1 seed1-vs-seed2, then
    seed3-vs-seed4, etc.). If the box count doesn't match the match count,
    date/venue are left as None rather than risk mis-assigning them."""
    _level, content = find_wikitext_section(section_text, round_label)
    if content is None:
        return
    name_match = _BOX_TEMPLATE_NAME_RE.search(content)
    if not name_match:
        return
    boxes = find_templates(content, name_match.group(1))
    if len(boxes) != len(matches):
        return
    for m, inner in zip(matches, boxes):
        kv = {}
        for p in split_template_params(inner):
            if "=" not in p:
                continue
            k, v = p.split("=", 1)
            kv[k.strip().lower()] = v.strip()
        date_out = parse_full_date(kv.get("date", ""))
        if date_out:
            m["date"] = date_out
        venue_raw = kv.get("stadium") or kv.get("venue")
        if venue_raw:
            venue = clean_bracket_team(strip_citations(venue_raw))
            if venue:
                m["venue"] = venue


def _parse_wikitext_section_matches(cfg, key, section_text):
    """Parse a chunk of wikitext (already narrowed to one heading's
    section) with whichever of the wikitext-based match-box parsers this
    league's "parser" config names - i.e. the same parser fetch_and_parse()
    would use on the full page, just handed a section instead. Used by
    build_headed_playoff_rounds() to read a knockout round's matches
    directly off the page the same way the regular season is read,
    without needing a *TeamBracket template. Returns [] for a "parser"
    that isn't one of the wikitext (as opposed to HTML-vevent) parsers -
    those pages don't have wikitext sections to hand this in the first
    place. A "playoffs": {"parser": ...} overrides the league's own parser
    (rlwc-2026: SofaScore fixtures, but a Wikipedia knockout stage)."""
    parser_type = (cfg.get("playoffs") or {}).get("parser") or cfg.get("parser", "vevent")
    if parser_type == "rugbyleaguebox":
        return parse_rugbyleaguebox_matches(section_text, key, cfg)
    if parser_type == "rugbybox":
        return parse_rugbybox_matches(section_text, key, cfg)
    if parser_type == "rugbybox2":
        return parse_rugbybox2_matches(section_text, key, cfg)
    if parser_type == "rugbybox3":
        return parse_rugbybox3_matches(section_text, key, cfg)
    if parser_type == "bare_table":
        return parse_bare_table_matches(section_text, key, cfg)
    if parser_type == "basketballbox":
        return parse_basketballbox_matches(section_text, key, cfg)
    if parser_type == "ihj":
        return parse_ihj_matches(section_text, key, cfg)
    return []


_SCORE_RE = re.compile(r"^(\d+)-(\d+)$")


_IHJ_NAMES = {
    "AUS": "Australia", "AUT": "Austria", "BEL": "Belgium", "BIH": "Bosnia & Herzegovina",
    "BGR": "Bulgaria", "BUL": "Bulgaria", "CAN": "Canada", "CHN": "China", "CRO": "Croatia", "CZE": "Czechia",
    "DEN": "Denmark", "ESP": "Spain", "EST": "Estonia", "FIN": "Finland", "FRA": "France",
    "GBR": "Great Britain", "GER": "Germany", "HKG": "Hong Kong", "HUN": "Hungary",
    "ISL": "Iceland", "ISR": "Israel", "ITA": "Italy", "JPN": "Japan", "KAZ": "Kazakhstan",
    "KGZ": "Kyrgyzstan", "KOR": "South Korea", "LAT": "Latvia", "LTU": "Lithuania",
    "LUX": "Luxembourg", "MEX": "Mexico", "NED": "Netherlands", "NOR": "Norway",
    "NZL": "New Zealand", "POL": "Poland", "ROU": "Romania", "RSA": "South Africa",
    "SRB": "Serbia", "SLO": "Slovenia", "SVN": "Slovenia", "SUI": "Switzerland",
    "SVK": "Slovakia", "SWE": "Sweden", "THA": "Thailand", "TPE": "Chinese Taipei",
    "TUR": "Turkey", "UKR": "Ukraine", "USA": "United States",
}


def parse_ihj_matches(wikitext, league_key, cfg):
    """The {{Ice hockey box}} templates of an IIHF tournament article. A
    side not decided yet comes out as None, with its slot ("5A") in
    "home_seed"/"away_seed" where the box states one."""
    matches = []
    for inner in find_templates(re.sub(r"<!--.*?-->", "", wikitext, flags=re.DOTALL), "Ice hockey box"):
        params = {}
        for p in split_template_params(inner):
            if "=" in p:
                k, v = p.split("=", 1)
                params[k.strip()] = v.strip()

        def side(value):
            code = re.search(r"\{\{\s*ihj(?:-rt)?\s*\|\s*([A-Z]{3})", value)
            if code:
                return _IHJ_NAMES.get(code.group(1), code.group(1)), None
            seed = value.strip("' ")
            return None, seed if re.fullmatch(r"\d[A-Z]|[WL]\d+", seed) else None

        home, home_seed = side(params.get("team1", ""))
        away, away_seed = side(params.get("team2", ""))
        date = None
        for fmt in ("%d %B %Y", "%B %d, %Y"):
            try:
                date = datetime.strptime(params.get("date", ""), fmt).strftime("%Y-%m-%d")
                break
            except ValueError:
                pass
        score = re.match(r"\D*(\d+)\s*[\u2013-]\s*(\d+)", params.get("score", ""))
        attendance = re.sub(r"\D", "", re.split(r"<|\{\{", params.get("attendance", ""))[0])
        venue = strip_wikilinks(params.get("stadium", "")).strip() or None
        matches.append({
            "home": home, "away": away, "home_seed": home_seed, "away_seed": away_seed,
            "score": f"{score.group(1)}-{score.group(2)}" if score else None,
            "date": date, "venue": venue, "attendance": attendance or None,
        })
    return matches


def build_headed_playoff_rounds(cfg, key, wikitext, rounds_cfg):
    """Build playoff bracket rounds for a league whose knockout matches
    are just plain match-box templates under their own headings (e.g.
    "=== Semi Finals ===", "=== Final ==="), with no *TeamBracket
    template on the page at all to read seeding from (Currie Cup:
    knockout matches are set purely by regular-season standings, and the
    page publishes them exactly like any other round's fixtures - see
    parse_rugbybox2_matches). Reuses the league's normal match parser on
    each heading's own section, then reshapes {home,away,score,date,venue}
    into the {seed1,team1,score1,seed2,team2,score2,date,venue} shape
    build_bracket_rounds() produces from an actual bracket template
    (seed1/seed2 always None here - the page doesn't state one)."""
    rounds = []
    section = (cfg.get("playoffs") or {}).get("section")
    if section:
        _level, wikitext = find_wikitext_section(wikitext, section)
        if wikitext is None:
            print(f"  !! playoffs: couldn't find {section!r} section for {key}", file=sys.stderr)
            return []
    for entry in rounds_cfg:
        heading = entry["heading"]
        _level, content = find_wikitext_section(wikitext, heading)
        if content is None:
            print(f"  !! playoffs: couldn't find {heading!r} section on page "
                  f"for {key} - heading may need updating", file=sys.stderr)
            continue
        section_matches = _parse_wikitext_section_matches(cfg, key, content)
        matches = []
        for sm in section_matches:
            score1 = score2 = None
            m = _SCORE_RE.match(sm.get("score") or "")
            if m:
                score1, score2 = int(m.group(1)), int(m.group(2))
            matches.append({
                "seed1": sm.get("home_seed"),
                "team1": sm.get("home"),
                "score1": score1,
                "seed2": sm.get("away_seed"),
                "team2": sm.get("away"),
                "score2": score2,
                "date": sm.get("date"),
                "venue": sm.get("venue"),
            })
        round_out = {"label": entry.get("label", heading), "matches": matches}
        # A consolation match (e.g. a Third place play-off) doesn't feed
        # from/into the standard elimination line the way every other
        # round does - matches.html's renderBracket() uses this to stack
        # it below the previous round in the same column, unconnected,
        # rather than drawing it as its own connected column. See the
        # Pacific Nations Cup entry above for the ordering this depends on
        # (this round must come right after the round it's stacked under).
        if entry.get("standalone"):
            round_out["standalone"] = True
        rounds.append(round_out)
    return rounds


def fetch_playoffs_bracket(cfg, key):
    """Fetch and parse a league's Wikipedia-hosted playoff bracket into
    the {name, rounds: [{label, matches: [{seed1,team1,score1,seed2,
    team2,score2,date,venue}, ...]}]} shape matches.html's Playoffs tab
    reads from fixtures.json's "playoffs" key. Returns None if the league
    has no "playoffs" config, or if the configured heading/bracket
    template can't be located on the page (heading text/template choice
    can drift the same way a standings heading id can - see
    fetch_standings)."""
    playoffs_cfg = cfg.get("playoffs")
    if playoffs_cfg is None:
        return None

    page = playoffs_cfg.get("page") or cfg["page"]
    wikitext = fetch_page_wikitext(page)

    rounds_cfg = playoffs_cfg.get("rounds")
    if rounds_cfg:
        rounds = build_headed_playoff_rounds(cfg, key, wikitext, rounds_cfg)
        if not rounds:
            return None
        name = playoffs_cfg.get("name", f'{cfg["name"]} · Play-offs')
        return {"name": name, "rounds": rounds}

    heading = playoffs_cfg.get("heading", "Play-offs")
    _level, section = find_wikitext_section(wikitext, heading)
    if section is None:
        print(f"  !! playoffs: couldn't find {heading!r} section on page {page!r} "
              f"for {key} - heading may need updating", file=sys.stderr)
        return None

    template_name = playoffs_cfg.get("template")
    if not template_name:
        m = re.search(r"\{\{\s*(\d+TeamBracket)\b", section)
        if not m:
            print(f"  !! playoffs: no *TeamBracket template found in {heading!r} "
                  f"section on page {page!r} for {key}", file=sys.stderr)
            return None
        template_name = m.group(1)

    templates = find_templates(section, template_name)
    if not templates:
        print(f"  !! playoffs: {template_name!r} template not found in {heading!r} "
              f"section on page {page!r} for {key}", file=sys.stderr)
        return None

    round_m = _ROUND_TEMPLATE_RE.match(template_name)
    if round_m:
        rounds = parse_round_template(templates[0], int(round_m.group(1)),
                                      playoffs_cfg.get("year") or cfg.get("year"))
        name = playoffs_cfg.get("name", f'{cfg["name"]} · Play-offs')
        return {"name": name, "rounds": rounds}

    rounds_by_num = parse_bracket_template(templates[0])
    if not rounds_by_num:
        return None
    rounds = build_bracket_rounds(rounds_by_num, year=cfg.get("year"))

    for r in rounds:
        if r["matches"]:
            enrich_bracket_round_dates_venues(section, r["label"], r["matches"])

    name = playoffs_cfg.get("name", f'{cfg["name"]} · Play-offs')
    return {"name": name, "rounds": rounds}


def split_by_timezone_sections(wikitext):
    """
    FIVB's page states each pool's/week's timezone inline, e.g.
    '* All times are Eastern Daylight Time (UTC-04:00).' - split the
    wikitext on these markers so matches in each section can be converted
    using the correct offset rather than a single guess for the whole
    tournament. Returns a list of (utc_offset_hours_or_None, chunk_text).
    """
    pattern = re.compile(r"All times are.*?UTC\s*([+\u2212-])\s*(\d{1,2})(?::(\d{2}))?", re.IGNORECASE)
    found = list(pattern.finditer(wikitext))
    if not found:
        return [(None, wikitext)]

    segments = []
    if found[0].start() > 0:
        segments.append((None, wikitext[:found[0].start()]))
    for idx, m in enumerate(found):
        sign = -1 if m.group(1) in ("-", "\u2212") else 1
        hours = int(m.group(2))
        minutes = int(m.group(3)) if m.group(3) else 0
        offset = sign * (hours + minutes / 60)
        start = m.end()
        end = found[idx + 1].start() if idx + 1 < len(found) else len(wikitext)
        segments.append((offset, wikitext[start:end]))
    return segments


def parse_fivb_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse FIVB Volleyball Nations League match results, which use a
    bespoke {{Vb res 12|date|time|{{vb-rt|CODE}}|setscore|{{vb|CODE}}|
    set1|set2|set3|set4|set5|attendance|12=refs}} template rather than
    any table or microdata markup that could be parsed generically. Each
    pool/week states its own timezone inline, so matches are converted to
    UTC per-section rather than with one offset for the whole page.
    """
    year = cfg.get("year", datetime.now().year)
    matches = []
    code_pattern = re.compile(r"\{\{vb-?r?t?\|([A-Za-z]{2,4})\}\}")

    for section_offset, chunk in split_by_timezone_sections(wikitext):
        for inner in find_templates(chunk, "Vb res 12"):
            params = split_template_params(inner)[1:]  # drop template name
            positional = [p for p in params if not re.match(r"^\s*\d+\s*=", p)]

            if len(positional) < 5:
                continue

            date_text, time_text, team1_raw, score, team2_raw = positional[:5]

            m1 = code_pattern.search(team1_raw)
            m2 = code_pattern.search(team2_raw)
            if not m1 or not m2:
                continue  # placeholder slot for a not-yet-determined knockout match

            home = FIVB_COUNTRY_CODES.get(m1.group(1).upper(), m1.group(1).upper())
            away = FIVB_COUNTRY_CODES.get(m2.group(1).upper(), m2.group(1).upper())

            score = score.strip()
            score = score.replace("–", "-") if score and score.strip("- ") else None

            date_out = parse_day_month(date_text, year)
            time_out = to_24h(time_text) if time_text.strip() else None
            utc = compute_utc(date_out, time_out, section_offset)

            # Unlike the other match-box templates, Vb res 12 (and its
            # documented sibling Vb res 51) doesn't carry a per-match
            # attendance parameter at all - the page-level infobox instead
            # hand-tallies a single running total via a giant #expr sum of
            # literal numbers in HTML comments per pool, with no reliable
            # link back to individual matches. So there's no attendance to
            # extract here.
            attendance = None

            matches.append(
                {
                    "league": league_key,
                    "home": home,
                    "away": away,
                    "score": score,
                    "date": date_out,
                    "time": time_out,
                    "utc": utc,
                    "venue": None,
                    "attendance": attendance,
                }
            )

    return matches


def parse_rugbybox_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse {{rugbybox|...}} template instances, used by the Nations
    Championship / Nations Cup "Series" sub-articles (as opposed to the
    header-less bare_table format on their old parent pages). Each match
    is EXPECTED to give an explicit date, time, AND UTC offset - e.g.
    'time = 14:00 [[Uruguay Time|UYT]] ([[UTC-3]])' - so ideally no
    venue-based offset guessing is needed: the page tells us the true UTC
    offset directly.

    In practice these "Series" sub-articles are new pages that don't
    always follow that exact format (e.g. the offset annotation is
    missing, worded differently, or the venue is a neutral one for
    Samoa/Tonga rather than the home team's own country), and a silent
    failure here means the match falls all the way back in matches.html
    to displaying the raw *venue-local* kickoff time unconverted - which
    looks fine at a glance but is wrong for anyone not in that venue's
    timezone. So this now has two layers: try the page-stated offset
    first (checked against both the date and time fields, and tolerant of
    a couple of extra UTC/GMT spellings), then fall back to a real IANA
    timezone guessed from the venue city (guess_timezone/CITY_TIMEZONE_OVERRIDES)
    so DST is still applied correctly. A stderr warning is printed if
    neither works, so a bad/unrecognized page format shows up immediately
    instead of silently mis-displaying kickoff times.
    """
    matches = []
    code_pattern = re.compile(r"\{\{(?:ru-rt|ru)\|([A-Za-z]+)")
    # Accepts "UTC-3", "UTC−3:00", "UTC +3", and "GMT-3" style annotations.
    tz_pattern = re.compile(r"(?:UTC|GMT)\s*([+\u2212-])\s*(\d{1,2})(?::(\d{2}))?")

    for inner in find_templates(wikitext, "rugbybox"):
        params = split_template_params(inner)[1:]  # drop template name
        field = {}
        for p in params:
            if "=" in p:
                k, v = p.split("=", 1)
                field[k.strip().lower()] = v.strip()

        # Different pages/editors spell the two team slots differently -
        # Nations Championship/Nations Cup use "team1"/"team2", while the
        # 2026 World Rugby Pacific Nations Cup page instead uses "home"/
        # "away" (same {{rugbybox}} template, just filled in with the
        # other of its two documented param-name conventions).
        team1_raw = field.get("team1") or field.get("home", "")
        team2_raw = field.get("team2") or field.get("away", "")
        m1 = code_pattern.search(team1_raw)
        m2 = code_pattern.search(team2_raw)
        if not m1 or not m2:
            continue

        home = RUGBY_COUNTRY_CODES.get(m1.group(1).upper(), m1.group(1).upper())
        away = RUGBY_COUNTRY_CODES.get(m2.group(1).upper(), m2.group(1).upper())

        score = field.get("score", "").strip()
        score = score.replace("–", "-") if score else None
        score = score if score else None

        date_field = field.get("date", "")
        date_out = parse_full_date(date_field)

        time_field = field.get("time", "")
        time_match = re.search(r"(\d{1,2}):(\d{2})", time_field)
        time_out = time_match.group(0) if time_match else None

        venue = strip_citations(strip_wikilinks(field.get("stadium", "")))
        venue = venue if venue else None

        offset = None
        tz_match = tz_pattern.search(time_field) or tz_pattern.search(date_field)
        if tz_match:
            sign = -1 if tz_match.group(1) in ("-", "\u2212") else 1
            hours = int(tz_match.group(2))
            minutes = int(tz_match.group(3)) if tz_match.group(3) else 0
            offset = sign * (hours + minutes / 60)

        utc = compute_utc(date_out, time_out, offset)

        if utc is None and date_out and time_out:
            # No usable explicit offset on the page - fall back to a real
            # timezone guessed from the venue city (falls back further to
            # the home team's own country, though that's unreliable for
            # Samoa/Tonga neutral-venue games with no country tz entry).
            tz_name = guess_timezone(None, venue, home)
            if tz_name:
                utc = compute_utc_from_timezone(date_out, time_out, tz_name)
            if utc is None:
                print(
                    f"  !! rugbybox: couldn't resolve a UTC offset for "
                    f"{home} v {away} ({date_out} {time_out}, venue={venue!r}) "
                    f"- displaying venue-local time uncorrected",
                    file=sys.stderr,
                )

        attendance = strip_wikilinks(field.get("attendance", "")).strip()
        attendance_match = re.search(r"([\d,]+)", attendance) if attendance else None
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue,
                "attendance": attendance,
            }
        )

    return matches


RUT_TEAM_RE = re.compile(r"\{\{Rut\|([^}|]*)")


def strip_flag_templates(text):
    """Drop {{flagicon|...}}/{{flagdeco|...}} templates from a team cell."""
    return re.sub(r"\{\{\s*flag(?:icon|deco)\s*\|[^{}]*\}\}", "", text, flags=re.I)


def parse_rugbybox2_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse {{Rugbybox collapsible2|...}} template instances, used by the
    Currie Cup page. Unlike the {{rugbybox}} template (Nations Championship/
    Nations Cup - team1=/team2= fields, {{ru|CODE}} 3-letter country codes,
    score derived implicitly), this template gives team names directly via
    home=/away= fields wrapping a {{Rut|Team Name}} template (sometimes with
    a trailing bonus-point annotation like "(2 BP)"), and states the final
    score directly in a score= field (e.g. "24\u201326") rather than needing
    it inferred from try/con/penalty detail.

    All Currie Cup venues are inside South Africa, which is UTC+2 year-round
    (no DST) - so this always uses the league's configured utc_offset
    directly rather than guess_utc_offset()'s venue-keyword lookup, which
    would otherwise misfire on e.g. "Wellington" (mapped there to New
    Zealand, UTC+12) when the actual venue is Wellington, South Africa.
    """
    # Currie Cup capitalizes the template name, the URC page doesn't -
    # MediaWiki treats the first letter as case-insensitive, so both are
    # the same template.
    return _parse_club_rugbybox_matches(
        wikitext, league_key, cfg,
        ("Rugbybox collapsible2", "rugbybox collapsible2"))


def parse_rugbybox_club_matches(wikitext: str, league_key: str, cfg: dict):
    """Parse plain {{rugbybox|...}} instances for CLUB sides, as used on
    the EPCR pool-stage pages ("home = [[Sale Sharks]] {{flagicon|ENG}}",
    "score = 27\u201347", "attendance = 4,582").

    Distinct from both other rugbybox parsers: parse_rugbybox_matches()
    expects the Nations Championship/Nations Cup {{ru|CODE}} country-code
    spelling, and parse_rugbybox2_matches() expects the Currie Cup's
    {{Rugbybox collapsible2}} template name. This one is only wired up as
    an attendance_page parser (see fill_match_details_from_page): the pool
    fixtures themselves come from SofaScore, so all that's wanted here is
    the per-match attendance figure and the team names/dates to pair it by.
    """
    return _parse_club_rugbybox_matches(
        wikitext, league_key, cfg, ("rugbybox", "Rugbybox"))


def _parse_club_rugbybox_matches(wikitext, league_key, cfg, template_names):
    """Shared body of parse_rugbybox2_matches()/parse_rugbybox_club_matches():
    read home=/away=/score=/stadium=/attendance= out of each matching
    template. template_names are searched case-sensitively (find_templates
    is a literal string search), then filtered to that exact template, so
    searching "rugbybox" doesn't also pick up every {{rugbybox
    collapsible2}} on the page."""
    matches = []
    offset = cfg.get("utc_offset")

    boxes = []
    for name in template_names:
        for inner in find_templates(wikitext, name):
            if inner.split("|", 1)[0].strip().lower() == name.lower():
                boxes.append(inner)

    for inner in boxes:
        params = split_template_params(inner)[1:]  # drop template name
        field = {}
        for p in params:
            if "=" in p:
                k, v = p.split("=", 1)
                field[k.strip().lower()] = v.strip()

        home_raw = field.get("home", "")
        away_raw = field.get("away", "")
        m1 = RUT_TEAM_RE.search(home_raw)
        m2 = RUT_TEAM_RE.search(away_raw)
        # No {{Rut}}: a plain wikilink beside a {{flagicon|...}} (URC).
        home = clean_team_name(m1.group(1)) if m1 else clean_team_name(strip_wikilinks(strip_flag_templates(home_raw)))
        away = clean_team_name(m2.group(1)) if m2 else clean_team_name(strip_wikilinks(strip_flag_templates(away_raw)))
        if not home or not away:
            continue
        # Not-yet-determined playoff slot: unlike parse_rugbybox3_matches's
        # NPC pages (which leave the {{Rut|}} argument empty), Currie Cup
        # writes the placeholder text directly into it - e.g.
        # "home={{Rut|TBC}}" - so home/away come out non-empty here and
        # need their own check. See PLACEHOLDER_TEAM_NAMES.
        if is_placeholder_team_name(home) or is_placeholder_team_name(away):
            continue

        score = field.get("score", "").strip()
        score = score.replace("\u2013", "-").replace("\u2212", "-") if score else None
        score = score if score else None

        date_out = parse_full_date(field.get("date", ""))
        if not date_out and cfg.get("season_start_year"):
            date_out = parse_season_day_month(field.get("date", ""), cfg["season_start_year"])
        time_field = field.get("time", "")
        time_match = re.search(r"(\d{1,2}):(\d{2})", time_field)
        time_out = time_match.group(0) if time_match else None

        venue = strip_citations(strip_wikilinks(field.get("stadium", "")))
        venue = venue if venue else None

        utc = compute_utc(date_out, time_out, offset)

        attendance = strip_wikilinks(field.get("attendance", "")).strip()
        attendance_match = re.search(r"([\d,]+)", attendance) if attendance else None
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue,
                "attendance": attendance,
            }
        )

    return matches


RUS_VENUE_RE = re.compile(r"\{\{Rus\|([^}|]+)")

# NPC match boxes state the kickoff zone directly (NZDT during the playoffs/
# finals, NZST for the rest of the regular season) rather than a fixed UTC
# offset - New Zealand observes DST (NZDT, UTC+13) from late September, so a
# single hardcoded offset for the whole season would be wrong for the
# quarter-finals onward.
NZ_TZ_OFFSETS = {"NZST": 12, "NZDT": 13}


def parse_rugbybox3_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse {{rugbybox|...}} template instances used by the National
    Provincial Championship page. Unlike the Nations Championship/Nations
    Cup {{rugbybox}} usage (team1=/team2= fields, {{ru|CODE}} 3-letter
    country codes), this page gives team names directly via home=/away=
    fields wrapping a {{Rut|Team Name}} template - the same convention as
    Currie Cup's {{Rugbybox collapsible2}} (see parse_rugbybox2_matches) -
    and wraps the venue in its own {{Rus|Venue Name}} template rather than
    a wikilink. Placeholder boxes for not-yet-determined playoff matches
    (e.g. 'home = {{Rut|}}TBD') have an empty team name and are skipped.

    Kickoff zone is read per-match from the time= field's NZST/NZDT label
    (see NZ_TZ_OFFSETS) rather than a fixed league-level utc_offset, since
    the NPC season crosses New Zealand's DST transition (NZDT from late
    September) during the playoffs.
    """
    matches = []

    for inner in find_templates(wikitext, "rugbybox"):
        params = split_template_params(inner)[1:]  # drop template name
        field = {}
        for p in params:
            if "=" in p:
                k, v = p.split("=", 1)
                field[k.strip().lower()] = v.strip()

        home_raw = field.get("home", "")
        away_raw = field.get("away", "")
        m1 = RUT_TEAM_RE.search(home_raw)
        m2 = RUT_TEAM_RE.search(away_raw)
        home = clean_team_name(m1.group(1)) if m1 else clean_team_name(strip_wikilinks(home_raw))
        away = clean_team_name(m2.group(1)) if m2 else clean_team_name(strip_wikilinks(away_raw))
        if not home or not away:
            continue  # placeholder slot for a not-yet-determined playoff match

        score = field.get("score", "").strip()
        score = score.replace("–", "-").replace("−", "-") if score else None
        score = score if score else None

        date_out = parse_full_date(field.get("date", ""))

        time_field = re.sub(r"<!--.*?-->", "", field.get("time", ""), flags=re.DOTALL)
        time_match = re.search(r"(\d{1,2}):(\d{2})", time_field)
        time_out = time_match.group(0) if time_match else None
        tz_match = re.search(r"\b(NZST|NZDT)\b", time_field)
        offset = NZ_TZ_OFFSETS.get(tz_match.group(1)) if tz_match else cfg.get("utc_offset")

        venue_m = RUS_VENUE_RE.search(field.get("stadium", ""))
        venue = clean_team_name(venue_m.group(1)) if venue_m else strip_wikilinks(field.get("stadium", ""))
        venue = strip_citations(venue) if venue else None

        utc = compute_utc(date_out, time_out, offset)

        attendance = strip_wikilinks(field.get("attendance", "")).strip()
        attendance_match = re.search(r"([\d,]+)", attendance) if attendance else None
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue,
                "attendance": attendance,
            }
        )

    return matches


def parse_basketballbox_matches(wikitext: str, league_key: str, cfg: dict):
    """
    Parse {{basketballbox collapsible|...}} template instances used by
    FIBA World Cup qualifying pages (Africa/Americas/Asia/Europe). Teams
    are given as {{bk-rt|CODE}} (home) / {{bk|CODE}} (away) 3-letter codes,
    sometimes wrapped in '''bold''' to mark the winner - stripped before
    use. Unlike rugbybox, there's no explicit UTC offset field; instead a
    real IANA timezone is derived (see guess_timezone()) from the venue
    city, the 'location' field's country, or the home team's country, so
    DST is applied correctly for each match's actual date.
    """
    return _parse_basketballbox_matches(wikitext, league_key, cfg, club_names=False)


def parse_basketballbox_club_matches(wikitext: str, league_key: str, cfg: dict):
    """Parse the same {{basketballbox collapsible}} template as it's
    written on club-competition pages (EuroLeague's regular-season
    article): teamA/teamB hold full club names through ordinary wikilinks
    - "'''[[Dubai Basketball]]''' {{#invoke:bka|icon|UAE}}" - instead of
    the {{bk|CODE}} country codes, and the host city is in "place" rather
    than "location".

    Only wired up as an attendance_page parser (see
    fill_match_details_from_page): the fixtures and scores come from
    SofaScore, and the article supplies the per-match attendances it
    doesn't have.
    """
    return _parse_basketballbox_matches(wikitext, league_key, cfg, club_names=True)


BASKETBALL_INVOKE_ICON_RE = re.compile(r"\{\{#invoke:[^{}]*\}\}")


def _clean_basketball_club_cell(raw):
    """Team name from a club-competition basketballbox cell: an ordinary
    wikilink, sometimes bolded as the winner, beside an
    {{#invoke:bka|icon|XXX}} flag template."""
    raw = BASKETBALL_INVOKE_ICON_RE.sub("", raw)
    raw = strip_flag_templates(raw)
    return clean_team_name(strip_wikilinks(raw).replace("'''", ""))


def _parse_basketballbox_matches(wikitext, league_key, cfg, club_names):
    """Shared body of the two public parsers above - see
    parse_basketballbox_matches() for the template's shape."""
    matches = []
    code_pattern = re.compile(r"\{\{bk(?:-rt)?\|([A-Za-z]{2,4})")

    for inner in find_templates(wikitext, "basketballbox"):
        params = split_template_params(inner)[1:]  # drop template name
        field = {}
        for p in params:
            if "=" in p:
                k, v = p.split("=", 1)
                field[k.strip().lower()] = v.strip()

        teamA_raw = field.get("teama", "")
        teamB_raw = field.get("teamb", "")
        if club_names:
            home = _clean_basketball_club_cell(teamA_raw)
            away = _clean_basketball_club_cell(teamB_raw)
            if not home or not away:
                continue
        else:
            mA = code_pattern.search(teamA_raw)
            mB = code_pattern.search(teamB_raw)
            if not mA or not mB:
                continue
            home = BASKETBALL_COUNTRY_CODES.get(mA.group(1).upper(), mA.group(1).upper())
            away = BASKETBALL_COUNTRY_CODES.get(mB.group(1).upper(), mB.group(1).upper())

        score_a = field.get("scorea", "").replace("'''", "").strip()
        score_b = field.get("scoreb", "").replace("'''", "").strip()
        score = f"{score_a}-{score_b}" if score_a and score_b else None

        date_out = parse_full_date(field.get("date", ""))
        time_text = field.get("time", "").strip()
        time_out = to_24h(time_text) if time_text else None

        venue = strip_citations(strip_wikilinks(field.get("arena", "")))
        venue = venue if venue else None

        # Country pages say "location"; club pages put the host city in
        # "place".
        location = strip_citations(strip_wikilinks(
            field.get("place" if club_names else "location", "")))

        # Prefer a specific host city (handles multi-timezone countries
        # like Australia/Perth), then a country named directly in the
        # location text (e.g. the Africa page's "Radès, Tunisia" for its
        # single-venue tournament windows), then fall back to the home
        # team's own country - reliable for genuine home-and-away fixtures
        # (e.g. Europe/Americas pages, which only give a bare city like
        # "Fribourg" with no country attached).
        tz_name = guess_timezone(location, venue, home)
        utc = compute_utc_from_timezone(date_out, time_out, tz_name)

        # Combine arena + host country/city into one venue string for display
        venue_display = ", ".join(v for v in (venue, location) if v) or None

        attendance = strip_wikilinks(field.get("attendance", "")).strip()
        attendance_match = re.search(r"([\d,]+)", attendance) if attendance else None
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        matches.append(
            {
                "league": league_key,
                "home": home,
                "away": away,
                "score": score,
                "date": date_out,
                "time": time_out,
                "utc": utc,
                "venue": venue_display,
                "attendance": attendance,
            }
        )

    return matches


def split_wikitext_subsections(text):
    """Split `text` (already the content of some outer heading, e.g.
    "Play-offs") into (title, chunk) pairs on whichever heading level
    appears first inside it (its own "=== Semifinals ===" / "=== Gold
    Bowl ===" subheadings, say) - each pair's chunk runs up to the next
    heading of that same level. Any text before the first such heading is
    dropped, since there's no title to tag it with. Returns [] if `text`
    has no headings at all."""
    heads = list(_HEADING_RE.finditer(text))
    if not heads:
        return []
    top_level = min(len(m.group(1)) for m in heads)
    top_heads = [m for m in heads if len(m.group(1)) == top_level]
    sections = []
    for i, m in enumerate(top_heads):
        title = strip_wikilinks(re.sub(r"\{\{[^{}]*\}\}", "", m.group(2))).strip()
        start = m.end()
        end = top_heads[i + 1].start() if i + 1 < len(top_heads) else len(text)
        sections.append((title, text[start:end]))
    return sections


_TITLE_VS_RE = re.compile(r"^(.*?)\s+vs\.?\s+(.*)$", re.IGNORECASE)


def parse_americanfootballbox_matches(section_text, league_key, cfg, group="Playoffs"):
    """Parse {{Americanfootballbox|...}} template instances - how AFLE/EFA-
    style pages write up each individual playoff game (Semifinals, Gold
    Bowl/Championship Game), a completely different shape from the plain
    Results wikitable the regular season uses (parse_wikitable_matches) -
    so these games need their own parser rather than being reconstructed
    from the {{4TeamBracket}} template fetch_playoffs_bracket() reads for
    the Playoffs-tab bracket display (that template only ever carries a
    seed/team/final-score summary, not a real fixture - no kickoff time,
    and its date/venue are themselves backfilled from these same box
    templates, see enrich_bracket_round_dates_venues).

    `section_text` is expected to already be narrowed to the page's
    "Play-offs" heading (or whatever `cfg["playoffs"]["heading"]" names) -
    each subheading inside it (split via split_wikitext_subsections)
    becomes the `round` tag on that subsection's matches, with `group`
    applied to all of them (e.g. "Playoffs"/"Semifinals", "Playoffs"/
    "Gold Bowl").

    The template's own 'home'/'road' params are just short nicknames
    ('Vikings', 'Fire') used to label the H*/R* quarter-score fields - the
    full team names are read off the 'title' param instead ("Home vs.
    Away"), which always lists them in the same order as H*/R*: H1-H4 are
    the home team's per-quarter points, R1-R4 ("road") the away team's -
    summed for the final score only once all four of a side's quarters
    are filled in (a game with some but not all quarters posted is still
    in progress; leave its score None rather than under-count it)."""
    matches = []
    for round_label, chunk in split_wikitext_subsections(section_text):
        for inner in find_templates(chunk, "Americanfootballbox"):
            kv = {}
            for p in split_template_params(inner):
                if "=" not in p:
                    continue
                k, v = p.split("=", 1)
                kv[k.strip().lower()] = v.strip()

            title = re.sub(r"'{2,3}", "", strip_wikilinks(kv.get("title", ""))).strip()
            title_match = _TITLE_VS_RE.match(title)
            if not title_match:
                continue
            home = title_match.group(1).strip()
            away = title_match.group(2).strip()
            if not home or not away:
                continue

            def quarter_total(prefix):
                total = 0
                for i in range(1, 5):
                    raw = kv.get(f"{prefix}{i}", "").strip()
                    if not raw:
                        return None
                    try:
                        total += int(raw)
                    except ValueError:
                        return None
                return total

            home_score = quarter_total("h")
            away_score = quarter_total("r")
            score = f"{home_score}-{away_score}" if home_score is not None and away_score is not None else None

            date_out = parse_full_date(kv.get("date", ""))
            time_raw = kv.get("time", "")
            time_out = to_24h(strip_wikilinks(time_raw)) if time_raw else None

            venue_raw = kv.get("stadium") or kv.get("venue")
            venue = None
            if venue_raw:
                venue = strip_citations(strip_wikilinks(venue_raw))
                venue = re.sub(r"\s+", " ", venue).strip() or None

            offset = guess_utc_offset(venue, cfg.get("utc_offset"))
            utc = compute_utc(date_out, time_out, offset)

            attendance_raw = kv.get("attendance", "")
            attendance_match = re.search(r"([\d,]+)", attendance_raw) if attendance_raw else None
            attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

            matches.append(
                {
                    "league": league_key,
                    "home": home,
                    "away": away,
                    "score": score,
                    "date": date_out,
                    "time": time_out,
                    "utc": utc,
                    "venue": venue,
                    "attendance": attendance,
                    "group": group,
                    "round": round_label,
                }
            )
    return matches


_RL_FLAG_TEAM_RE = re.compile(r"\{\{\s*rl(?:-rt)?\s*\|\s*([^|}]+?)\s*(?:\|[^}]*)?\}\}", re.IGNORECASE)


def _resolve_rl_flag_team(raw):
    """International rugby league pages (e.g. the World Cup) write a team
    as {{rl|NZL}} / {{rl-rt|AUS}} or {{rl|Lebanon}} - a flag template
    clean_bracket_team() would otherwise delete outright. Swap it for the
    country name (3-letter codes via RUGBY_COUNTRY_CODES) first."""
    if not raw:
        return raw

    def repl(m):
        arg = m.group(1).strip()
        return RUGBY_COUNTRY_CODES.get(arg.upper(), arg) if len(arg) == 3 else arg
    return _RL_FLAG_TEAM_RE.sub(repl, raw)


def parse_rugbyleaguebox_matches(wikitext: str, league_key: str, cfg: dict):
    """Parse {{rugbyleaguebox|...}} template instances - how a rugby
    league finals series is written up on its own dedicated sub-article
    (e.g. "2026 NRL finals series", which the parent season-results page
    only links to via {{main|...}} rather than keeping in sync itself -
    the parent page's own finals table can sit on a stale placeholder
    score, or even "-", long after a final has actually been played and
    written up in full on this sub-article). See nrl-2026's "extra_pages".

    NOT the same template as the {{8TeamBracket-PagePlayoff}} the parent
    page's Playoffs-tab bracket is built from (build_bracket_rounds) -
    that one abbreviates club names for display (e.g.
    "[[Sydney Roosters|Sydney]]"). team1/team2 here use the club's full
    wikilink name, matching parse_wikitable_matches's own naming, so a
    match already stored from the parent page's Results wikitable gets
    its score filled in by merge_league_matches() in place, rather than
    this becoming a same-fixture duplicate under a shortened name.

    Also unlike {{rugbybox}} (national teams, {{ru-rt|CODE}} flag-code
    params), team1/team2 here are plain club wikilinks, and "score" is
    already one combined "home-away" string rather than separate fields."""
    matches = []
    tz_pattern = re.compile(r"(?:UTC|GMT)\s*([+−-])\s*(\d{1,2})(?::(\d{2}))?")

    for inner in find_templates(wikitext, "rugbyleaguebox"):
        kv = {}
        for p in split_template_params(inner):
            if "=" not in p:
                continue
            k, v = p.split("=", 1)
            kv[k.strip().lower()] = v.strip()

        home = clean_bracket_team(_resolve_rl_flag_team(kv.get("team1")))
        away = clean_bracket_team(_resolve_rl_flag_team(kv.get("team2")))
        if not home or not away:
            continue

        score = (kv.get("score") or "").replace("–", "-").strip()
        score = re.sub(r"\s+", "", score) if re.match(r"^\d+\s*-\s*\d+$", score) else None

        date_out = parse_full_date(kv.get("date", ""))
        time_field = kv.get("time", "")
        time_match = re.search(r"(\d{1,2}):(\d{2})", time_field)
        time_out = time_match.group(0) if time_match else None

        # The page states an explicit UTC offset per match (e.g. "19:50
        # AEST (UTC+10)") - prefer that over the league's single default
        # utc_offset, the same way parse_rugbybox_matches does, since a
        # finals series often crosses into a different home team's
        # timezone (e.g. an Auckland-hosted semifinal) than the league's
        # usual assumption.
        offset = None
        tz_match = tz_pattern.search(time_field)
        if tz_match:
            sign = -1 if tz_match.group(1) in ("-", "−") else 1
            hours = int(tz_match.group(2))
            minutes = int(tz_match.group(3)) if tz_match.group(3) else 0
            offset = sign * (hours + minutes / 60)
        if offset is None:
            offset = cfg.get("utc_offset")
        utc = compute_utc(date_out, time_out, offset)

        venue = strip_citations(strip_wikilinks(kv.get("stadium", "")))
        venue = re.sub(r"\s+", " ", venue).strip() or None

        attendance_raw = kv.get("attendance", "")
        attendance_match = re.search(r"([\d,]+)", attendance_raw) if attendance_raw else None
        attendance = attendance_match.group(1).replace(",", "") if attendance_match else None

        referee = strip_wikilinks(kv.get("referee", "")).strip() or None

        matches.append({
            "league": league_key,
            "home": home,
            "away": away,
            "score": score,
            "date": date_out,
            "time": time_out,
            "utc": utc,
            "venue": venue,
            "attendance": attendance,
            "referee": referee,
        })
    return matches


# ---------------------------------------------------------------------------
# Standings / tables
#
# Every league can optionally define a "standings" config so matches.html
# has a table to show alongside fixtures, e.g.:
#
#   "standings": {
#       "page": "2026_Nations_Championship",
#       "groups": [
#           {"label": "Northern Hemisphere", "heading_id": "Northern_Hemisphere"},
#           {"label": "Southern Hemisphere", "heading_id": "Southern_Hemisphere"},
#       ],
#   }
#
# Rather than re-implementing every sport's Lua-computed points table
# (Wikipedia's Module:Sports table, or a hand-maintained template like
# "2026 CFL West Division standings"), this fetches the page's RENDERED
# HTML (same "action=parse&prop=text" call already used for vevent/
# wikitable fixtures) - by the time it's rendered, the module/template has
# already computed the actual wikitable, so all this needs to do is find
# the right <table class="wikitable"> and read off whichever columns it
# has, by header keyword (Team/Pld/W/D/L/Pts/etc.) rather than fixed
# position, the same way map_columns() does for fixture tables.
#
# A group is located either by:
#   - "template": the name of a Wikipedia Template: page (without the
#     "Template:" prefix) that's directly transcluded for this table,
#     e.g. "NRL2026Ladder" for a season page whose wikitext just says
#     "{{NRL2026Ladder}}" under its "Ladder" heading. This is the most
#     reliable option when it applies: a bare transclusion means the
#     table data lives entirely on the template's own page, not the
#     season page, so this fetches and parses THAT page directly rather
#     than hoping the season page's rendered HTML has a findable heading
#     sitting above it. Tried first, before any heading-based lookup
#     below. Optionally paired with "template_position" (0-indexed) if
#     the template page itself contains more than one candidate table.
#   - "heading_id": the id of the heading immediately before it (checked
#     against both the heading tag's own id and a wrapped "mw-headline"
#     span, to work with either MediaWiki HTML output style), optionally
#     with "position" (0-indexed) when more than one table follows the
#     same heading before the next one (e.g. two divisional tables both
#     sitting under a single "Standings" heading).
#   - "heading_ids": like "heading_id" but a list of alternatives, tried
#     in order - use this when a page's section title for the standings
#     table has been observed to vary or drift (e.g. "Ladder" vs "Table").
#   - "table_index": the Nth wikitable on the whole page, for pages with
#     no useful heading to anchor on.
#
# "template" and "heading_id(s)"/"table_index" can be combined (as they
# are for nrl-2026/super-league-2026/efa-2026/cfl-2026 below) - "template"
# is tried first, and the others only come into play if that specific
# template page ever goes away or gets renamed.
#
# If none of the above locate a table (e.g. every configured heading id
# is stale because the page was restructured), fetch_standings() falls
# back to a page-wide scan for tables that simply *look* like standings
# tables (have a recognizable team column) and picks the group's
# "position"-th one - see find_all_standings_tables(). A stderr note is
# printed whenever this fallback is what actually found the table, so a
# stale config still gets flagged for a human to fix, without the
# standings themselves going missing from fixtures.json in the meantime.
#
# For pages with a variable, unpredictable number of same-shaped groups
# (e.g. one table per qualifying pool, however many pools exist that
# year), use "auto_groups": {"heading_pattern": r"regex"} instead of a
# fixed "groups" list - every heading whose id matches the pattern gets
# its own group, labelled with the heading's own text.
# ---------------------------------------------------------------------------

STANDINGS_COLUMN_KEYWORDS = {
    "team": ("team", "club", "country", "nation"),
    "played": ("pld", "gp", "played", "mp"),
    "win": ("w", "won", "wins"),
    "draw": ("d", "drawn", "draws", "tied", "t"),
    "loss": ("l", "lost", "losses"),
    "for": ("pf", "gf", "for"),
    "against": ("pa", "ga", "against"),
    "diff": ("diff", "+/-", "gd", "pd"),
    "points": ("pts", "points"),
    # Rugby union bonus points - only kept for a league whose standings
    # config sets "bonus_points" (see fetch_standings).
    "try_bonus": ("tb", "tbp"),
    "losing_bonus": ("lb", "lbp"),
}


def _standings_column_role(header_text):
    h = re.sub(r"[^a-z+/-]", "", header_text.strip().lower())
    for role, keywords in STANDINGS_COLUMN_KEYWORDS.items():
        if h in keywords:
            return role
    return None


def _standings_header_row(grid):
    """Unlike find_header_row() (which requires Home/Away columns for
    fixture tables), a standings header row just needs a recognizable
    team-ish column. Scans down from the top since some pages put a
    caption or a qualification-legend row before the real header."""
    for idx, row in enumerate(grid):
        roles = {}
        for i, cell in enumerate(row):
            role = _standings_column_role(cell)
            if role and role not in roles:
                roles[role] = i
        if "team" in roles:
            return idx, roles
    return None, {}


HIGHLIGHT_COLOR_RE = re.compile(r"background(?:-color)?\s*:\s*(#[0-9a-fA-F]{3,6}|[a-zA-Z]+)")


def _row_highlight_color(tr):
    """Wikipedia's standings tables/modules (e.g. Module:Sports table's
    col_XX/text_XX params) mark which rows advance/qualify/get relegated
    by giving that <tr> - or, sometimes, just its leading cell(s) - an
    inline background-color style, rather than any semantic class. Pull
    that color straight off the rendered HTML so the app can reproduce it
    (e.g. a pale green row = advances to the next round) instead of
    showing every row identically. Returns None if no such style is set."""
    style = tr.get("style", "") or ""
    m = HIGHLIGHT_COLOR_RE.search(style)
    if m:
        return m.group(1)
    for cell in tr.find_all(["td", "th"]):
        m = HIGHLIGHT_COLOR_RE.search(cell.get("style", "") or "")
        if m:
            return m.group(1)
    return None


def parse_standings_table(table):
    """Turn a rendered <table class="wikitable"> standings table into a
    list of {"team", "played", "win", "draw", "loss", "for", "against",
    "diff", "points", "highlight"} dicts (any field the table doesn't have
    stays None). Column order/wording varies by sport/page, so columns are
    matched by header keyword rather than position."""
    grid = table_to_grid(table)
    if not grid:
        return []
    header_idx, roles = _standings_header_row(grid)
    if header_idx is None:
        return []

    def get_num(row, role):
        if role not in roles or roles[role] >= len(row):
            return None
        raw = row[roles[role]].replace("\u2212", "-")
        m = re.search(r"-?\d+", raw)
        return int(m.group(0)) if m else None

    raw_trs = table.find_all("tr")

    rows_out = []
    for tr_idx, row in enumerate(grid[header_idx + 1:], start=header_idx + 1):
        if roles["team"] >= len(row):
            continue
        team = strip_citations(re.sub(r"\s+", " ", row[roles["team"]]).strip())
        # Module:Sports table's bold status marker after the team name,
        # e.g. "Croatia (Q)" / "Iceland (E)" / "Philippines (H, Q)" - keep
        # the (Q)ualified / (E)liminated letters as their own field before
        # the name gets cleaned below, so the app can show them.
        status = None
        status_m = re.search(r"\s*\(([A-Z](?:\s*,\s*[A-Z])*)\)\s*$", team)
        if status_m:
            letters = [l.strip() for l in status_m.group(1).split(",")]
            kept = [l for l in letters if l in ("Q", "E")]
            status = ", ".join(kept) or None
            if len(letters) > 1:
                # A combined marker like "(H, Q)" isn't one of the single
                # markers strip_team_note_markers() knows - drop it here.
                team = team[:status_m.start()].strip()
        # See strip_team_note_markers() - a leading clinched-status marker
        # or trailing footnote reference would otherwise read as a second,
        # different-looking team for a club that already has its own row.
        team = strip_team_note_markers(team)
        if not team or team.lower() in ("source", "notes", "key", "notes:"):
            continue
        stat_values = (
            get_num(row, "played"), get_num(row, "win"), get_num(row, "draw"),
            get_num(row, "loss"), get_num(row, "points"),
        )
        if all(v is None for v in stat_values):
            # No numeric stats at all - almost certainly a colspan'd
            # legend/footnote row (its text gets smeared across every
            # column by colspan expansion, including the team column),
            # not an actual team, e.g. "Qualification for Semifinals".
            continue
        highlight = _row_highlight_color(raw_trs[tr_idx]) if tr_idx < len(raw_trs) else None
        rows_out.append(
            {
                "team": team,
                "played": get_num(row, "played"),
                "win": get_num(row, "win"),
                "draw": get_num(row, "draw"),
                "loss": get_num(row, "loss"),
                "for": get_num(row, "for"),
                "against": get_num(row, "against"),
                "diff": get_num(row, "diff"),
                "points": get_num(row, "points"),
                "try_bonus": get_num(row, "try_bonus"),
                "losing_bonus": get_num(row, "losing_bonus"),
                "highlight": highlight,
                "status": status,
            }
        )
    return rows_out


def extract_color_legend(table):
    """Best-effort scan for a legend mapping each highlight color to what
    it means (e.g. '#E8FFD8 -> Qualification for Semifinals'). Wikipedia
    standings tables usually carry this either as a single colspan'd row
    inside the table itself, or as a short list/paragraph immediately
    following the table, built out of small color-swatch spans followed by
    label text. Returns {color: label}; an empty dict just means the app
    shows colored rows without a text explanation, which is a fine
    degradation - not every page's legend markup is guessable in advance.
    """
    legend = {}

    def scan(container):
        for swatch in container.find_all(["span", "td", "th"]):
            m = HIGHLIGHT_COLOR_RE.search(swatch.get("style", "") or "")
            if not m:
                continue
            color = m.group(1).lower()
            if color in legend:
                continue
            label = swatch.get_text(" ", strip=True)
            if not label:
                parts, nxt = [], swatch.next_sibling
                while nxt is not None and not parts:
                    if getattr(nxt, "get", None) and HIGHLIGHT_COLOR_RE.search(nxt.get("style", "") or ""):
                        break
                    text = nxt if isinstance(nxt, str) else nxt.get_text(" ", strip=True)
                    if text and text.strip():
                        parts.append(text.strip())
                    nxt = nxt.next_sibling
                label = " ".join(parts).strip(" -\u2013:")
            if label and len(label) < 120:
                legend[color] = label

    for tr in table.find_all("tr"):
        cells = tr.find_all(["td", "th"])
        if len(cells) == 1 and cells[0].get("colspan"):
            scan(cells[0])

    sib, hops = table.find_next_sibling(), 0
    while sib is not None and hops < 4:
        if sib.name and (re.match(r"^h[1-6]$", sib.name) or sib.name == "table"):
            break
        scan(sib)
        sib = sib.find_next_sibling()
        hops += 1

    return legend


def build_group_result(table):
    """Bundle a table's rows + whatever color legend could be found for it
    into the shape stored in fixtures.json / consumed by matches.html:
    {"rows": [...], "legend": {color: label}}. Returns None if the table
    didn't actually contain any usable standings rows."""
    rows = parse_standings_table(table)
    if not rows:
        return None
    return {"rows": rows, "legend": extract_color_legend(table)}


def find_table_after_heading(soup, heading_id, position=0):
    """Return the Nth (0-indexed) table that appears after the heading
    with this id, stopping the search at the next heading. Deliberately
    does NOT require a 'wikitable' CSS class - template/module-rendered
    standings tables (e.g. EFA/CFL's standings templates, or Nations Cup's
    {{#invoke:Sports table}}) don't reliably carry that class the way a
    hand-written wikitext table does, even though the rendered output is a
    perfectly normal <table>. The real validation happens one level up in
    parse_standings_table() (via _standings_header_row's requirement of a
    recognizable team column) - this just needs to find candidate tables,
    not judge them. Returns None if not found (a common/expected outcome
    if a page's real section titles differ from what's configured -
    callers should warn, not crash)."""
    anchor = soup.find(id=heading_id)
    if anchor is None:
        return None

    count = 0
    for el in anchor.find_all_next():
        if el.name == "table":
            if count == position:
                return el
            count += 1
            continue
        if el.name and re.match(r"^h[1-6]$", el.name):
            break
        if el.get("class") and "mw-heading" in el.get("class"):
            break
    return None


def find_all_standings_tables(soup):
    """Scan the ENTIRE page, in document order, for every <table> that
    parse_standings_table() can turn into actual rows (i.e. it has a
    recognizable team column - see _standings_header_row). This is the
    fallback used when a configured heading_id can't be found, or is
    found but doesn't sit above a real standings table any more.

    This is deliberately heading-agnostic: NRL/Super League/EFA/CFL (and
    presumably others over time) have all been observed drifting away
    from whatever heading id or page a "standings" config was written
    against - Wikipedia editors rename sections ("Standings" -> "Table"
    -> "League table"), or move the table to a different article
    entirely (Super League's table lives on the season overview page,
    not the "_season_results" page fixtures come from). Rather than
    chasing each rename, this just finds every table on the page that
    *looks* like a standings table by shape, and callers pick the one
    they want by position - which is stable even when the heading text
    around it isn't."""
    tables = []
    for table in soup.find_all("table"):
        rows = parse_standings_table(table)
        if rows:
            tables.append((table, rows))
    return tables


def _resolve_group_table(soup, group, fallback_tables):
    """Locate one group's standings table, trying (in order):
      0. "template": fetch the named Template: page directly and use
         whatever standings-shaped table(s) it contains. This is by far
         the most reliable option when the standings are a bare
         transclusion like "{{NRL2026Ladder}}" or
         "{{2026 Super League regular season table}}" on the season
         page - the table data doesn't actually live on the season page
         at all, it lives entirely on the Template: page, so fetching
         and parsing the season page's rendered HTML for it is fetching
         the wrong document. Going straight to the template page instead
         sidesteps every heading-drift/page-restructure issue at once,
         since the template's own page basically never has anything on
         it BUT the table.
      1. every heading id the group names (heading_id, or heading_ids for
         when a section is known to go by more than one name)
      2. an explicit table_index (Nth table on the whole page)
      3. position-th entry among every table on the page that looks like
         a real standings table (see find_all_standings_tables) - the
         last-resort fallback for when the heading itself has moved/been
         renamed and neither of the above still lines up.
    Returns (rows, how) where `how` describes which strategy worked, for
    logging - or (None, None) if nothing worked at all.
    """
    position = group.get("position", 0)

    if "template" in group:
        template_page = f"Template:{group['template']}"
        try:
            template_html = fetch_page_html(template_page)
        except Exception as e:
            print(f"  !! standings: couldn't fetch {template_page!r}: {e}", file=sys.stderr)
        else:
            template_soup = BeautifulSoup(template_html, "html.parser")
            template_tables = find_all_standings_tables(template_soup)
            template_position = group.get("template_position", 0)
            if template_position < len(template_tables):
                tbl, rows = template_tables[template_position]
                if rows:
                    return tbl, rows, f"template {group['template']!r}"

    heading_ids = group.get("heading_ids")
    if heading_ids is None:
        heading_ids = [group["heading_id"]] if "heading_id" in group else []

    for heading_id in heading_ids:
        table = find_table_after_heading(soup, heading_id, position)
        if table is not None:
            rows = parse_standings_table(table)
            if rows:
                return table, rows, f"heading {heading_id!r}"

    if "table_index" in group:
        idx = group["table_index"]
        all_tables = soup.find_all("table")
        if idx < len(all_tables):
            table = all_tables[idx]
            rows = parse_standings_table(table)
            if rows:
                return table, rows, f"table_index {idx}"

    # Last resort: position-th table on the whole page that actually
    # looks like a standings table (has a recognizable team column plus
    # at least one stat column). Only used when everything above missed,
    # so a genuinely absent standings section still falls through to the
    # "couldn't find" warning below rather than grabbing an unrelated
    # table.
    if position < len(fallback_tables):
        tbl, rows = fallback_tables[position]
        if rows:
            return tbl, rows, f"page-wide fallback (position {position})"

    return None, None, None


def heading_tag_by_id(soup, heading_id):
    """Find the h1-h6 tag for a given heading id (or the first id in a
    list of candidates that actually exists on the page), tolerating both
    id-on-the-heading-tag (current MediaWiki) and id-on-a-nested
    <span class="mw-headline"> (older convention). Returns None if none of
    the candidates are found."""
    candidates = heading_id if isinstance(heading_id, (list, tuple)) else [heading_id]
    for hid in candidates:
        el = soup.find(id=hid)
        if el is None:
            continue
        if el.name and re.match(r"^h[1-6]$", el.name):
            return el
        parent = el.find_parent(re.compile(r"^h[1-6]$"))
        if parent is not None:
            return parent
    return None


def collect_subsection_tables(soup, heading_tag, label_prefix):
    """Within heading_tag's section (i.e. up to, but not including, the
    next heading at the same-or-higher level), find every deeper heading
    that has a standings-shaped table following it, and return
    {"label_prefix · sub-heading text": {"rows": [...], "legend": {...}}}.
    Deliberately doesn't care what the sub-headings are called ("Group A",
    "Best fourth-placed team", "Ranking of second-placed teams", ...) - if
    it has a real standings table under it, it gets included."""
    if heading_tag is None:
        return {}
    level = int(heading_tag.name[1])
    result = {}
    seen_ids = set()

    def maybe_add(hid, text):
        if not hid or hid in seen_ids:
            return
        seen_ids.add(hid)
        table = find_table_after_heading(soup, hid)
        if table is None:
            return
        group_result = build_group_result(table)
        if not group_result:
            return
        label = text or hid.replace("_", " ")
        key = f"{label_prefix} \u00b7 {label}" if label_prefix else label
        result[key] = group_result

    for el in heading_tag.find_all_next():
        if el.name and re.match(r"^h[1-6]$", el.name):
            if int(el.name[1]) <= level:
                break
            maybe_add(el.get("id"), el.get_text(" ", strip=True))
        elif el.name == "span" and el.get("class") and "mw-headline" in el.get("class"):
            maybe_add(el.get("id"), el.get_text(" ", strip=True))

    return result


def fetch_phased_standings(soup, phases_cfg, key):
    """Resolve a "phases" standings config (see the FIBA league entries in
    LEAGUES) into {breadcrumb_label: {"rows": [...], "legend": {...}}}."""
    result = {}
    for phase in phases_cfg:
        phase_tag = heading_tag_by_id(soup, phase["heading_id"])
        if phase_tag is None:
            print(
                f"  !! standings: {key} - phase heading {phase['heading_id']!r} not found, "
                f"skipping {phase['label']!r} (heading id may need updating)",
                file=sys.stderr,
            )
            continue
        if "rounds" in phase:
            for rnd in phase["rounds"]:
                round_tag = heading_tag_by_id(soup, rnd["heading_id"])
                if round_tag is None:
                    print(
                        f"  !! standings: {key} - round heading {rnd['heading_id']!r} not found "
                        f"under {phase['label']!r} (heading id may need updating)",
                        file=sys.stderr,
                    )
                    continue
                result.update(
                    collect_subsection_tables(soup, round_tag, f"{phase['label']} \u00b7 {rnd['label']}")
                )
        else:
            result.update(collect_subsection_tables(soup, phase_tag, phase["label"]))
    return result


# Position colour zones for leagues whose standings source has none,
# copied from each league's Wikipedia table key (2026-10-13). (first pos,
# last pos, row colour, legend label); one colour per label, since the
# legend is keyed by colour. Group-stage leagues get them per group.
_GREEN, _LIGHT_GREEN, _BLUE, _LIGHT_BLUE = "#BBF3BB", "#CCF9CC", "#BBF3FF", "#D6F9FF"
_YELLOW, _RED, _LIGHT_RED = "#FFFFBB", "#FFBBBB", "#FFCCCC"
STANDINGS_ZONES = {
    "bbl-2026-27": [
        (1, 6, _GREEN, "Playoffs"),
        (7, 10, _BLUE, "Play-in"),
        (17, 18, _RED, "Relegation to ProA"),
    ],
    "khl-2026-27": [
        (1, 1, _LIGHT_BLUE, "Conference winner and home advantage in Conference Quarterfinals"),
        (2, 4, _BLUE, "Home advantage in Conference Quarterfinals"),
        (5, 8, _GREEN, "Advance to Gagarin Cup Playoffs"),
    ],
    "eurocup-2026-27": [
        (1, 4, _GREEN, "Advance to eighthfinals"),
    ],
    "liga-acb-2026-27": [
        (1, 8, _YELLOW, "Qualification to playoffs"),
        (17, 18, _RED, "Relegation to Primera FEB"),
    ],
    "lega-a-2026-27": [
        (1, 8, _GREEN, "Qualification to playoffs"),
        (15, 16, _RED, "Relegation to Serie A2"),
    ],
    "lnb-elite-2026-27": [
        (1, 6, _GREEN, "Qualification to playoffs"),
        (7, 10, _YELLOW, "Qualification to play-in"),
        (15, 15, _LIGHT_RED, "Qualification to relegation playoffs"),
        (16, 16, _RED, "Relegation to Élite 2"),
    ],
    "liiga-2026-27": [
        (1, 4, _GREEN, "Quarter-finals (top 2 also Champions Hockey League)"),
        (5, 12, _BLUE, "Wild-card round"),
        (15, 17, _RED, "Relegated to B-Liiga"),
    ],
    "shl-2026-27": [
        (1, 4, _GREEN, "Quarter-finals and Champions Hockey League"),
        (5, 6, _LIGHT_GREEN, "Quarter-finals"),
        (7, 10, _BLUE, "Eighth-finals"),
        (13, 14, _RED, "Play Out"),
    ],
    "del-2026-27": [
        (1, 6, _GREEN, "Playoffs (top 2 also Champions Hockey League)"),
        (7, 10, _BLUE, "Pre-playoffs"),
        (14, 14, _RED, "Relegated to DEL2"),
    ],
    "euroleague-2026-27": [
        (1, 6, _GREEN, "Qualification to playoffs"),
        (7, 10, _BLUE, "Qualification to play-in"),
    ],
    "bcl-2026-27": [
        (1, 1, _GREEN, "Advance to round of 16"),
        (2, 3, _BLUE, "Advance to play-ins"),
    ],
    "fiba-europe-cup-2026-27": [
        (1, 2, _GREEN, "Advance to second round"),
    ],
}


def fetch_standings(cfg, key):
    """_fetch_standings_uncoloured(), then colour every table by position
    from the league's zones (its standings config's "zones", else
    STANDINGS_ZONES) - applied per group, so a group stage gets the same
    zones in each group. Groups supplied by extra_groups carry their own
    zones (they aren't the same size as the source's pooled tables), so
    the league-wide ones are skipped for those."""
    result = _fetch_standings_uncoloured(cfg, key)
    standings_cfg = cfg.get("standings") or {}
    zones = standings_cfg.get("zones") or STANDINGS_ZONES.get(key)
    extra_labels = {g["label"] for g in standings_cfg.get("extra_groups") or []}
    if zones:
        for label, group_data in result.items():
            if label in extra_labels:
                continue
            apply_standings_zones(group_data, zones)
    return result


def _add_extra_standings_groups(result, standings_cfg, key):
    """Append tables that exist only on Wikipedia to a standings set
    otherwise scraped from SofaScore/365Scores - currently
    champions-cup-2026's "Ranking of non-top three teams", which SofaScore
    doesn't have. Each entry names a page and the heading whose table to
    read; see fetch_standings() for why its zones are per-group."""
    for extra in standings_cfg.get("extra_groups") or []:
        page = extra.get("page") or standings_cfg.get("page")
        if not page:
            continue
        soup = BeautifulSoup(fetch_page_html(page), "html.parser")
        table = find_table_after_heading(soup, extra["heading_id"])
        group = build_group_result(table) if table is not None else None
        if not group:
            print(f"  !! standings: couldn't find extra table {extra['label']!r} "
                  f"for {key} on page {page!r} - heading id may need updating",
                  file=sys.stderr)
            continue
        if extra.get("zones"):
            # Replace whatever colours the page's own table module rendered:
            # they're a different palette to the rest of this league's
            # tables, and the module gives no scrapeable legend for them.
            for row in group["rows"]:
                row["highlight"] = None
            apply_standings_zones(group, extra["zones"])
        result[extra["label"]] = group
    return result


def _finalize_standings_groups(result, standings_cfg):
    """Rename teams to the match source's spelling, so the Attendance
    roster (built from standings) doesn't list a club twice, and drop the
    separate try/losing-bonus columns for leagues that don't show them."""
    name_map = standings_cfg.get("name_map", {})
    youth = standings_cfg.get("youth")
    if youth:
        # SofaScore's labels run "Group B, Group A" / "Div. III, Group B 2027".
        relabelled = {}
        for label, group_data in result.items():
            part = re.search(r"(Group [A-Z])$", label)
            relabelled[part.group(1) if part and len(result) > 1 else "Standings"] = group_data
            for row in group_data["rows"]:
                row["team"] = youth_team_name(row["team"], youth)
        result = relabelled
    keep_bonus = standings_cfg.get("bonus_points")
    for group_data in result.values():
        for row in group_data["rows"]:
            row["team"] = name_map.get(row["team"], row["team"])
            if not keep_bonus:
                row.pop("try_bonus", None)
                row.pop("losing_bonus", None)
    return result


def _fetch_standings_uncoloured(cfg, key):
    """Fetch and parse whatever standings tables a league's config
    describes. Returns {group_label: {"rows": [...], "legend": {...}}};
    an empty dict if the league has no "standings" config, or if none of
    its configured groups could be located on the page (a stderr warning
    is printed per missing group so a stale heading id/page title shows up
    immediately).

    Heading ids and even the page containing the table can drift out of
    sync with a "standings" config over time as Wikipedia editors rename
    sections or restructure articles - this has actually happened to
    nrl-2026, super-league-2026, efa-2026 and cfl-2026 in the wild. To
    stay resilient to that, each group is resolved via
    _resolve_group_table(), which falls back to a page-wide scan for
    standings-shaped tables (by position) when the configured heading_id
    no longer points at one - see find_all_standings_tables()."""
    standings_cfg = cfg.get("standings")
    if not standings_cfg:
        return {}

    if "scores365_competition_id" in standings_cfg or "sofascore_tournament_id" in standings_cfg:
        result = (fetch_scores365_standings_groups(cfg, key)
                  if "scores365_competition_id" in standings_cfg
                  else fetch_sofascore_standings_groups(cfg, key))
        _add_extra_standings_groups(result, standings_cfg, key)
        return _finalize_standings_groups(result, standings_cfg)

    page = standings_cfg["page"]
    html = fetch_page_html(page)
    soup = BeautifulSoup(html, "html.parser")
    result = {}

    if "phases" in standings_cfg:
        return fetch_phased_standings(soup, standings_cfg["phases"], key)

    if "auto_groups" in standings_cfg:
        pattern = re.compile(standings_cfg["auto_groups"]["heading_pattern"])
        seen_ids = set()
        # Headings can carry their id directly on the h1-h6 tag (current
        # MediaWiki convention) or on an inner <span class="mw-headline">
        # (older convention, still seen on some page histories) - checking
        # both means this doesn't depend on which one a given page uses.
        candidates = soup.find_all(re.compile(r"^h[1-6]$"), id=True)
        candidates += soup.find_all("span", class_="mw-headline", id=True)
        for heading in candidates:
            heading_id = heading.get("id")
            if not heading_id or heading_id in seen_ids or not pattern.match(heading_id):
                continue
            seen_ids.add(heading_id)
            table = find_table_after_heading(soup, heading_id)
            if table is None:
                continue
            label = heading.get_text(" ", strip=True) or heading_id.replace("_", " ")
            group_result = build_group_result(table)
            if group_result:
                result[label] = group_result
        return result

    # Built lazily (only once, and only if at least one group needs it)
    # since it parses every table on the page.
    fallback_tables = None

    for group in standings_cfg.get("groups", []):
        if fallback_tables is None:
            fallback_tables = find_all_standings_tables(soup)

        table, rows, how = _resolve_group_table(soup, group, fallback_tables)

        if rows is None:
            print(
                f"  !! standings: couldn't find table for {key} / {group['label']!r} "
                f"on page {page!r} - heading id or page title may need updating",
                file=sys.stderr,
            )
            continue

        if how and how.startswith("page-wide fallback"):
            print(
                f"  ?? standings: {key} / {group['label']!r} located via {how} - "
                f"configured heading id(s) didn't match on page {page!r}, "
                f"consider updating the config",
                file=sys.stderr,
            )

        # A group can spell out its legend when the page's key isn't
        # scrapeable (the URC table's Module:Sports table key).
        legend = group.get("legend") or extract_color_legend(table)
        result[group["label"]] = {"rows": rows, "legend": legend}

    # Extra tables stacked inside one template (the URC's regional shields).
    split = standings_cfg.get("split_template")
    if split:
        prefix = split.get("label_prefix")
        for title, group_data in fetch_titled_subtables(split["template"], key).items():
            result[f"{prefix} \u00b7 {title}" if prefix else title] = group_data

    _add_extra_standings_groups(result, standings_cfg, key)
    return _finalize_standings_groups(result, standings_cfg)


def fetch_titled_subtables(template, key):
    """Split one Template: page table that stacks several small standings
    tables - each introduced by a single-cell title row (e.g. the URC's
    "Irish Shield", "Welsh Shield", ...) followed by its own Team | P | W |
    D | L | PF | PA | PD | ... header - into {title: {"rows", "legend"}}."""
    template_page = f"Template:{template}"
    soup = BeautifulSoup(fetch_page_html(template_page), "html.parser")
    table = soup.find("table")
    if table is None:
        print(f"  !! standings: no table on {template_page!r} for {key}", file=sys.stderr)
        return {}
    roles = {"team": "team", "p": "played", "w": "win", "d": "draw", "l": "loss",
             "pf": "for", "pa": "against", "pts": "points",
             "tbp": "try_bonus", "lbp": "losing_bonus"}
    result, title, cols = {}, None, None
    body = table.find("tbody") or table
    for tr in body.find_all("tr", recursive=False):
        cells = tr.find_all(["td", "th"], recursive=False)
        texts = [re.sub(r"\s+", " ", c.get_text(" ", strip=True)) for c in cells]
        if len(cells) == 1:
            # A shield's title row; blank color bars and the trailing
            # tiebreaker/key notes are also single cells, but long or empty.
            if texts[0] and len(texts[0]) < 60:
                title, cols = texts[0], None
            continue
        if title is None:
            continue
        if all(c.name == "th" for c in cells):
            cols = {roles[t.lower()]: i for i, t in enumerate(texts) if t.lower() in roles}
            continue
        if not cols or "team" not in cols:
            continue

        def num(role):
            if role not in cols or cols[role] >= len(texts):
                return None
            m = re.search(r"[-\u2013\u2212]?\d+", texts[cols[role]])
            return int(m.group(0).replace("\u2013", "-").replace("\u2212", "-")) if m else None

        team = canonicalize_team_name(strip_citations(texts[cols["team"]]))
        scored, conceded = num("for"), num("against")
        group = result.setdefault(title, {"rows": [], "legend": {}})
        highlight = _row_highlight_color(tr)
        group["rows"].append({
            "team": team,
            "played": num("played"),
            "win": num("win"),
            "draw": num("draw"),
            "loss": num("loss"),
            "for": scored,
            "against": conceded,
            "diff": scored - conceded if scored is not None and conceded is not None else None,
            "points": num("points"),
            "try_bonus": num("try_bonus"),
            "losing_bonus": num("losing_bonus"),
            "highlight": highlight,
        })
        if highlight:
            group["legend"][highlight] = "Leading the regional shield"
    return result


def parse_attendance_table(table):
    """Turn a rendered <table> from a season page's official attendance
    summary section (e.g. NRL's "==Attendances== -> ===Club figures==="")
    into a list of {"team", "games", "total", "average"} dicts.

    Column order on these pages is Team | Games | Total | <year> Average |
    <prior year> Average | Difference | Highest | Lowest - only the first
    "*Average" column found is used (the current-season one; it's always
    the first of the two "Average" columns on the page), and Difference/
    Highest/Lowest are ignored entirely since the app doesn't show them.

    A trailing "*" on a Games figure (Wikipedia's own footnote marker,
    e.g. "8*" meaning "Magic Round home game not counted") is just a
    footnote symbol - the number itself already excludes that game, which
    is exactly the behavior wanted here, so no extra filtering is needed."""
    grid = table_to_grid(table)
    if not grid:
        return []

    header_idx, col = None, {}
    for idx, row in enumerate(grid):
        lower = [re.sub(r"\s+", " ", c).strip().lower() for c in row]
        if "team" not in lower or not any("game" in c for c in lower):
            continue
        header_idx = idx
        for i, c in enumerate(lower):
            if c == "team":
                col.setdefault("team", i)
            elif "game" in c:
                col.setdefault("games", i)
            elif c == "total":
                col.setdefault("total", i)
            elif re.match(r"^\d{4}\s+average$", c):
                col.setdefault("average", i)
        break
    if header_idx is None or "team" not in col:
        return []

    def get_int(row, role):
        if role not in col or col[role] >= len(row):
            return None
        raw = row[col[role]].replace(",", "")
        m = re.search(r"\d+", raw)
        return int(m.group(0)) if m else None

    rows_out = []
    for row in grid[header_idx + 1:]:
        if col["team"] >= len(row):
            continue
        team = strip_citations(re.sub(r"\s+", " ", row[col["team"]]).strip())
        # See strip_team_note_markers() - without this, a club that has a
        # footnote marker on some rows (e.g. Super League's Warrington
        # Wolves/Hull KR groundshare note, or an "(E)" reserve-side flag)
        # gets counted as a second, separate team in the rendered table.
        team = strip_team_note_markers(team)
        if not team:
            continue
        games = get_int(row, "games")
        if games is None:
            # Almost certainly a footnote/legend row (e.g. the "* = Magic
            # Round home game not counted" line), not an actual club.
            continue
        rows_out.append({
            "team": team,
            "games": games,
            "total": get_int(row, "total"),
            "average": get_int(row, "average"),
        })
    return rows_out


def fetch_attendance_table(cfg, key):
    """Fetch a league's official per-club attendance summary table, for
    leagues whose config names one via "attendance_table" (currently just
    NRL). Returns a list of {"team","games","total","average"} dicts, or
    an empty list if not configured, or not found on the page.

    Used INSTEAD of computing attendance from individual match records for
    leagues that have a Wikipedia-maintained summary table already
    handling quirks (like NRL's Vegas/Magic Round neutral-venue games)
    that a naive "count every home fixture in fixtures.json" computation
    can't replicate without separately tagging which fixtures were
    neutral-venue - the official table already has this baked in."""
    att_cfg = cfg.get("attendance_table")
    if not att_cfg:
        return []

    html = fetch_page_html(att_cfg["page"])
    soup = BeautifulSoup(html, "html.parser")

    heading_tag = heading_tag_by_id(soup, att_cfg.get("heading_ids") or att_cfg.get("heading_id"))
    table = find_table_after_heading(soup, heading_tag.get("id")) if heading_tag is not None else None

    if table is not None:
        rows = parse_attendance_table(table)
        if rows:
            return rows

    # Configured heading id (or the table right after it) didn't pan out -
    # fall back to a page-wide scan for any table shaped like an
    # attendance summary (has a recognizable Team + Games column pair),
    # same resilience strategy as find_all_standings_tables() uses for
    # standings tables whose heading has drifted.
    for candidate in soup.find_all("table"):
        rows = parse_attendance_table(candidate)
        if rows:
            return rows

    print(
        f"  !! attendance table: couldn't find one for {key} on page "
        f"{att_cfg['page']!r} - heading id or page title may need updating",
        file=sys.stderr,
    )
    return []


# How far ahead/behind "now" a match has to be for its league to be worth
# re-fetching from Wikipedia this run. This does NOT control what's
# displayed - the app shows the full season, every run - and it does NOT
# gate which individual matches get refreshed once a league's page IS
# fetched (merge_league_matches() overwrites every matched identity from
# the fresh parse unconditionally). It only controls run()'s per-league
# "is there actually anything this source might have a new answer for"
# skip check: if none of a league's stored matches are finished-but-
# scoreless (see match_needs_score_check()/league_needs_fetch() below),
# the whole fetch (and re-parse) is skipped and last run's data is reused
# as-is.
#
# How long after a match's scheduled kickoff it's assumed to have
# finished. Deliberately generous across very different sports (a T20
# finishes well under this, a five-set tennis match or an extra-time
# knockout game can run close to it) - the cost of checking a match too
# early (a wasted fetch that just finds the same "no score yet") is much
# lower than the cost of checking a genuinely-finished match too late.
# Unrelated to matches.html's own live/final display heuristic, which
# uses a different, shorter window (LIVE_WINDOW_MS there) for a different
# purpose (labeling a match LIVE in the UI, not deciding whether to
# re-fetch a whole league).
MATCH_COMPLETION_BUFFER = timedelta(hours=2.5)

# How far after its scheduled kickoff a match is still worth asking the
# live feeds about (see match_maybe_live()). This is not another guess at
# how long a game lasts - it only decides whether the live endpoints get
# queried at all. The sources themselves say whether a game is still
# running, so a game running past MATCH_COMPLETION_BUFFER (a long
# overtime, a delayed start, a sevens final going to extra time) is still
# covered as long as we keep asking.
LIVE_LOOKBACK = timedelta(hours=8)


def _match_instant(m):
    """Best-effort datetime for a match, for the fetch-worthiness checks
    below only (display logic in matches.html has its own, separate
    notion of upcoming/live/final). Prefers the true UTC instant; falls
    back to the venue-local date/time treated as if it were UTC, which is
    close enough for a several-hour completion buffer even though it's
    not precisely correct."""
    if m.get("utc"):
        try:
            return datetime.fromisoformat(m["utc"])
        except ValueError:
            pass
    if m.get("date"):
        try:
            time_part = m.get("time") or "00:00"
            return datetime.strptime(f"{m['date']} {time_part}", "%Y-%m-%d %H:%M").replace(
                tzinfo=timezone.utc
            )
        except ValueError:
            pass
    return None


# Matches a source will never settle on its own - (league, date, home,
# away) -> status. Re-applied every run (apply_manual_match_status), so a
# refetch can't drop it; matches.html shows "Postponed" for these and
# match_needs_score_check() stops re-fetching for them.
MANUAL_MATCH_STATUS = {
    # Postponed; 365Scores stopped listing it, so it would sit
    # scoreless (and keep Liga ACB re-fetching) forever.
    ("liga-acb-2026-27", "2026-10-03", "Joventut de Badalona", "MoraBanc Andorra"): "postponed",
}


# Matches to drop outright, same (league, date, home, away) key as above -
# for a game a source lists that isn't really happening. Dropped from
# fixtures.json on every run, so a re-fetch can't bring it back.
MANUAL_REMOVED_MATCHES = {
    # 365Scores lists it, but SofaScore has no such game.
    ("internationals-2026", "2026-10-31", "Belgium", "Hong Kong"),
    # 365Scores placeholder: no venue, 00:00 kickoff, never got a score.
    ("internationals-2026", "2026-11-14", "Paraguay", "Brazil"),
    # Leftover SofaScore copy of a game already played on 2026-10-09.
    ("euroleague-2026-27", "2027-03-26", "Barcelona", "Kauno Žalgiris"),
}


def drop_manual_removed_matches(matches):
    return [m for m in matches
            if (m.get("league"), m.get("date"), m.get("home"), m.get("away"))
            not in MANUAL_REMOVED_MATCHES]


# A wiki score with a note after it, e.g. "0-0<br />''(Cancelled)''".
SCORE_NOTE_RE = re.compile(r"^\s*(\d+\s*[-–]\s*\d+)\s*(?:<br\s*/?>)?\s*'*\(?([A-Za-z][A-Za-z ]*?)\)?'*\s*$")


def split_score_notes(matches):
    """Move a trailing note out of the score into m["note"], leaving a plain "H-A" score."""
    for m in matches:
        score = m.get("score")
        if not isinstance(score, str):
            continue
        if "[" in score:
            score = re.sub(r"\s*\[\s*[a-zA-Z0-9]{1,3}\s*\]", "", score).strip()
            m["score"] = score
        hit = SCORE_NOTE_RE.match(score)
        if hit:
            m["score"] = re.sub(r"\s+", "", hit.group(1))
            m["note"] = hit.group(2).strip()


def apply_manual_match_status(matches):
    split_score_notes(matches)
    clean_stored_venues(matches)
    for m in matches:
        status = MANUAL_MATCH_STATUS.get((m.get("league"), m.get("date"), m.get("home"), m.get("away")))
        if status:
            m["status"] = status


def match_needs_score_check(m, now):
    """True if this match's kickoff was more than MATCH_COMPLETION_BUFFER
    ago (so it's assumed finished by now) but it still has no score
    recorded - i.e. exactly the kind of match this league's source might
    have a new answer for. A match with no usable kickoff instant at all
    can never be confirmed "finished" one way or the other, but is still
    treated as needing a check - a stray unparseable fixture is better
    caught by re-fetching than left to silently never update."""
    if m.get("status") == "postponed":
        return False
    if m.get("status") == "live":
        # A live score is provisional by definition (see apply_live_state).
        # Only a finished result clears this flag, so keep re-checking
        # however long ago kickoff was.
        return True
    instant = _match_instant(m)
    if instant is None:
        return True
    if now - instant < MATCH_COMPLETION_BUFFER:
        return False
    # MATRIX_TEAMS leagues (velez, torpedo) store an unplayed match's
    # score as "-" rather than None - treat that the same as missing.
    if m.get("score") in (None, "", "-"):
        return True
    # Hockey and basketball games can't end level (overtime/shootout
    # always decides them), so a tied stored score was saved before the
    # game was really over - keep checking until the real result arrives.
    sport = (LEAGUES.get(m.get("league")) or {}).get("sport")
    if sport in ("hockey", "basketball"):
        parts = str(m["score"]).split("-")
        if len(parts) == 2 and parts[0].strip() == parts[1].strip():
            return True
    return False


def match_in_progress(m, now):
    """True while this match should currently be being played: kickoff has
    passed, but not long enough ago to assume it's over. This is what makes
    a league worth re-fetching on the strength of a live game alone - see
    league_needs_fetch()."""
    if m.get("status") == "postponed":
        return False
    instant = _match_instant(m)
    if instant is None:
        return False
    return instant <= now <= instant + MATCH_COMPLETION_BUFFER


def match_maybe_live(m, now):
    """True if the live feeds are worth asking about this match - i.e. it
    can't be ruled out as still under way. Deliberately wider than
    match_in_progress(): that one is the "surely it's over by now" clock
    used to decide whether a missing score is suspicious, whereas this one
    only decides whether the live endpoints get queried. A game can start
    early, start late (weather, venue, the previous game going long), or
    run well past MATCH_COMPLETION_BUFFER in overtime - and only the source
    knows which, so keep asking across a window wide enough to contain all
    of that, and let the source's own status settle it."""
    if m.get("status") == "postponed":
        return False
    if m.get("status") == "live":
        return True
    instant = _match_instant(m)
    if instant is None:
        return False
    return instant - MATCH_COMPLETION_BUFFER <= now <= instant + LIVE_LOOKBACK


def league_needs_fetch(cached_matches, now):
    """True if there's something worth re-checking this league's source
    for: at least one stored match is finished but still missing a score
    (see match_needs_score_check()), or one is in progress right now (see
    match_in_progress()) - the latter is what keeps live scores updating,
    since neither source's season feed carries an in-progress game at all.
    Replaces the old "something's kicking off within +/- 7 days"
    scrape-window check: a league can have several fixtures due imminently
    and still not need a fetch (none of them are under way yet, so there's
    no new score to find), or have nothing due "soon" by date and still
    need one (a postponed/delayed match whose score never got backfilled,
    sitting well outside any calendar window)."""
    return any(match_needs_score_check(m, now) or match_in_progress(m, now)
               for m in cached_matches)


# Leagues whose source regularly reports attendance separately from (and
# later than) the score itself - e.g. NRL/Super League/CFL match reports
# often get their score within minutes but the official attendance figure
# added to the page hours later, and the FIBA/World Rugby qualifiers'
# results templates are filled in similarly piecemeal. For these leagues
# specifically, a match that already has its score is still worth
# checking again for a while - see match_needs_attendance_check().
ATTENDANCE_TRACKED_LEAGUES = {
    "nrl-2026",
    "cfl-2026",
    "nations-cup-2026",  # World Rugby Nations Cup
    "nations-championship-2026",  # World Rugby Nations Championship
    "super-league-2026",
    "rlwc-2026",  # attendance from Wikipedia, score from SofaScore
    "euroleague-2026-27",  # attendance from the regular-season article
    "u20-wjc-2027",  # attendance from Wikipedia, score from SofaScore
    "rugby-europe-trophy-2026",  # attendance from the RE Trophy article
    "champions-cup-2026",  # attendance from the Wikipedia pool-stage page
    "challenge-cup-2026",  # attendance from the Wikipedia pool-stage page
    "fiba-wcq-africa-2027",
    "fiba-wcq-americas-2027",
    "fiba-wcq-asia-2027",
    "fiba-wcq-europe-2027",
}

# How long after a match finishes to keep checking back for its
# attendance figure before giving up on it - some leagues' pages just
# never end up getting the attendance filled in for a given match at all,
# and there's no point calling the API indefinitely on the strength of a
# number that's never coming. Was 3 days, but CFL team pages routinely
# get attendance added later than that (Hamilton vs Montreal 2026-09-18,
# Winnipeg vs Toronto and BC vs Saskatchewan 2026-09-25 all missed it).
ATTENDANCE_PENDING_WINDOW = timedelta(days=14)


def match_needs_attendance_check(m, now):
    """True if this match is finished and already has a score, but is
    still missing its attendance figure, and finished recently enough
    (within ATTENDANCE_PENDING_WINDOW) that it's still worth checking
    back for it. Only meaningful for ATTENDANCE_TRACKED_LEAGUES - see
    league_needs_fetch_for()."""
    instant = _match_instant(m)
    if instant is None:
        return False
    elapsed = now - instant
    if elapsed < MATCH_COMPLETION_BUFFER:
        return False
    if m.get("score") is None or m.get("attendance") is not None:
        return False
    return elapsed <= ATTENDANCE_PENDING_WINDOW


def league_needs_fetch_for(key, cached_matches, now):
    """league_needs_fetch() above, extended with the attendance check for
    leagues in ATTENDANCE_TRACKED_LEAGUES - a match that already has its
    score but not yet its attendance is, for those leagues only, still
    worth a fetch on its own."""
    if league_needs_fetch(cached_matches, now):
        return True
    if key not in ATTENDANCE_TRACKED_LEAGUES:
        return False
    return any(match_needs_attendance_check(m, now) for m in cached_matches)


# A league with a game this close that still has no kickoff time (TBC) is
# fetched once a day to pick the time up, even with nothing live or finished.
TBC_LOOKAHEAD_DAYS = 7


def time_check_due(data, key, cached_matches, now):
    """True if one of these games is unplayed, has no kickoff time, falls
    within TBC_LOOKAHEAD_DAYS, and the league hasn't had its once-a-day
    check for that yet (stamped in "matrix_last_fetch" as "tbc:<key>" by
    mark_matrix_fetched())."""
    first = now.date().isoformat()
    last = (now.date() + timedelta(days=TBC_LOOKAHEAD_DAYS)).isoformat()
    soon = any(
        not m.get("time") and not m.get("utc")
        and m.get("score") in (None, "", "-")
        and m.get("status") != "postponed"
        and first <= (m.get("date") or "") <= last
        for m in cached_matches)
    return soon and matrix_daily_check_due(data, f"tbc:{key}", now)


def _match_identity(m):
    """Identity used to match a freshly parsed match against one already
    stored from a previous run, so an update can be applied in place
    instead of appended as a duplicate.

    Teams are stored in sorted order so that a match previously stored
    with swapped home/away (e.g. from an older EFA/AFLE table format that
    had inverted column labels) is recognised as the same fixture after the
    swap logic was corrected, rather than producing a second duplicate
    entry."""
    pair = tuple(sorted([m.get("home") or "", m.get("away") or ""]))
    return (pair, m.get("date"))


def report_pending_score_updates(league_name, pending_matches, merged_matches):
    """Print one line per match that was finished-but-scoreless before
    this fetch (see match_needs_score_check() - `pending_matches` is
    captured from `cached` right before the fetch happens), saying
    whether the fresh parse found a score for it or not. This is the
    per-game detail behind the one-line "-> parsed N matches..." summary
    - which match(es) this fetch actually mattered for, not just how many
    were on the page."""
    if not pending_matches:
        return
    merged_by_ident = {_match_identity(m): m for m in merged_matches}
    for m in pending_matches:
        updated = merged_by_ident.get(_match_identity(m))
        found = updated is not None and updated.get("score") not in (None, "", "-")
        status = "score found" if found else "no score yet"
        date = m.get("date") or "unknown date"
        print(f"{league_name}: {m.get('home')} vs {m.get('away')} ({date}) - {status}")


# How many days apart two unplayed matches between the same two teams can
# be and still be treated as "the same fixture, rescheduled" rather than
# two genuinely different meetings (e.g. a double round-robin's separate
# home/away legs, which are always months apart in practice). Covers the
# common case of a finals match whose exact day/kickoff isn't locked in
# yet (e.g. published as "13 September" while the bracket is still
# settling) later being confirmed a day or two either side.
RESCHEDULE_WINDOW_DAYS = 5


def _date_diff_days(d1, d2):
    """Absolute day gap between two 'YYYY-MM-DD' date strings, or None if
    either is missing/unparseable."""
    if not d1 or not d2:
        return None
    try:
        dt1 = datetime.strptime(d1, "%Y-%m-%d")
        dt2 = datetime.strptime(d2, "%Y-%m-%d")
    except ValueError:
        return None
    return abs((dt1 - dt2).days)


def _more_complete_match(a, b):
    """Pick whichever of two records for the same fixture carries more
    confirmed detail - a kick-off time first, then a real (non-placeholder)
    venue - so a stale "date not locked in yet" duplicate loses to the
    confirmed one regardless of which was stored first."""
    def completeness(m):
        has_time = m.get("time") is not None
        has_real_venue = m.get("venue") not in (None, "TBD", "TBC")
        return (has_time, has_real_venue)
    return a if completeness(a) >= completeness(b) else b


# 365Scores' game lists carry no venue, but its single-game page does for
# basketball (its KHL and rugby pages don't). One request per game, so only
# games without one are looked up, a limited number per run, and upcoming
# ones only once they're close - far-off games can still be at a placeholder.
SCORES365_VENUE_LOOKBACK = timedelta(days=3)
SCORES365_VENUE_LOOKAHEAD = timedelta(days=14)
SCORES365_VENUE_MAX_PER_RUN = 40


def scores365_venue(game):
    """The venue name on a 365Scores game detail, or None. One filed in
    another country than the home team's is a wrong database match (Science
    City Jena's games came with an arena in Denmark), so it's ignored."""
    venue = game.get("venue") or {}
    home_country = (game.get("homeCompetitor") or {}).get("countryId")
    if venue.get("country") and home_country and venue["country"] != home_country:
        return None
    return (venue.get("name") or "").strip() or None


def _league_cfg_any(league_key):
    """The league config whether the league lives in LEAGUES or is one of
    the MATRIX_TEAMS entries (which share fixtures.json with normal
    leagues)."""
    if league_key in LEAGUES:
        return LEAGUES[league_key]
    for cfg in MATRIX_TEAMS.values():
        if cfg.get("league_key") == league_key:
            return cfg
    return {}


def fill_scores365_venues(matches, now):
    """Fill in missing venues (in place) for leagues 365Scores gives a
    venue for in its single-game detail: the basketball leagues (nearest
    games first, over time) and team leagues flagged scores365_venues (e.g.
    Torpedo Moscow's Russian First League fixtures)."""
    due = []
    for m in matches:
        cfg = _league_cfg_any(m.get("league"))
        wants = (
            (cfg.get("parser") == "scores365" and cfg.get("sport") == "basketball")
            or cfg.get("scores365_venues")
        )
        if m.get("venue") or not wants:
            continue
        instant = _match_instant(m)
        if not (m.get("source_id") or "").startswith("365scores:") or instant is None:
            continue
        if cfg.get("scores365_venue_all") or (
                -SCORES365_VENUE_LOOKBACK <= instant - now <= SCORES365_VENUE_LOOKAHEAD):
            due.append((abs(instant - now), m))
    due.sort(key=lambda d: d[0])
    filled = 0
    for _, m in due[:SCORES365_VENUE_MAX_PER_RUN]:
        game = fetch_scores365_game(m["source_id"].split(":", 1)[1])
        venue = scores365_venue(game) if game else None
        if venue:
            m["venue"] = venue
            filled += 1
        time.sleep(0.1)
    if due:
        print(f"365Scores venues: filled {filled} of {len(due)} game(s) without one")


def fetch_sofascore_team_venues(tournament_id, season_id, wanted=None):
    """{canonical team name: home venue} for a SofaScore tournament season,
    read from each team's /team/{id} record (event rows carry no venue for
    rugby, and 365Scores' KHL detail doesn't either). Only fetches the
    teams in `wanted` when given, and skips clubs with no venue on file."""
    data = fetch_sofascore_json(
        f"/unique-tournament/{tournament_id}/season/{season_id}/teams") or {}
    venues = {}
    for t in data.get("teams", []):
        name = canonicalize_team_name(t.get("name"))
        if not name or (wanted is not None and name not in wanted):
            continue
        detail = fetch_sofascore_json(f"/team/{t.get('id')}") or {}
        venue = ((detail.get("team") or {}).get("venue") or {})
        venue_name = (venue.get("name") or "").strip()
        if venue_name:
            venues[name] = venue_name
        time.sleep(0.1)
    return venues


def fill_team_venues(matches):
    """Fill missing venues (in place) from home-team records.

    First uses a venue the same home team already has stored for another
    game (most recent first - e.g. Torpedo Moscow's mid-season move, or
    Wikipedia's per-match stadiums), then any explicit cfg["team_venues"]
    fallbacks, then each league's SofaScore tournament team records
    (cfg["team_venues_from_sofascore"])."""
    by_league = {}
    for m in matches:
        if not m.get("venue"):
            by_league.setdefault(m.get("league"), []).append(m)
    for key, missing in by_league.items():
        cfg = _league_cfg_any(key)
        if not cfg.get("team_venues_from_sofascore"):
            continue
        league_matches = [m for m in matches if m.get("league") == key]

        # Latest known venue per home team, from matches already filled
        # (365Scores detail / Wikipedia boxes / previous runs).
        latest = {}
        for m in sorted(league_matches,
                        key=lambda x: (x.get("date") or "", x.get("time") or "")):
            if m.get("venue") and m.get("home"):
                latest[m["home"]] = m["venue"]
        for m in missing:
            if m.get("home") in latest:
                m["venue"] = latest[m["home"]]

        fallback = cfg.get("team_venues") or {}
        for m in missing:
            if not m.get("venue") and fallback.get(m.get("home")):
                m["venue"] = fallback[m["home"]]

        still_missing = [m for m in missing if not m.get("venue")]
        if not still_missing:
            continue
        tid = cfg.get("venue_sofascore_tournament_id") or cfg.get("sofascore_tournament_id")
        sid = cfg.get("venue_sofascore_season_id") or cfg.get("sofascore_season_id")
        if not tid or not sid:
            continue
        aliases = cfg.get("team_venue_aliases") or {}
        def target(home):
            return canonicalize_team_name(aliases.get(home, home))
        wanted = {target(m.get("home")) for m in still_missing}
        venues = fetch_sofascore_team_venues(tid, sid, wanted)
        filled = 0
        for m in still_missing:
            venue = venues.get(target(m.get("home")))
            if venue:
                m["venue"] = venue
                filled += 1
        print(f"SofaScore team venues for {key}: filled {filled} of "
              f"{len(still_missing)} remaining game(s)")


def relink_changed_source(existing_matches, fresh_matches):
    """When a league has moved to another source, its stored games still
    carry the old one's ids. Same-day games are matched by team pair + date
    anyway; this catches an unplayed game the new source lists on another
    date, by giving the stored copy the new id (in place) so
    merge_league_matches() replaces it instead of adding a second one. Only
    for a home/away pairing that appears exactly once on both sides."""
    sources = {m["source_id"].split(":")[0] for m in fresh_matches if m.get("source_id")}
    if not sources:
        return

    def by_pair(matches):
        pairs = {}
        for m in matches:
            pairs.setdefault((m.get("home"), m.get("away")), []).append(m)
        return pairs

    fresh_pairs = by_pair(fresh_matches)
    for pair, stored in by_pair(existing_matches).items():
        fresh = fresh_pairs.get(pair, [])
        if len(stored) != 1 or len(fresh) != 1 or stored[0].get("score") is not None:
            continue
        sid = stored[0].get("source_id")
        if sid and sid.split(":")[0] not in sources and fresh[0].get("source_id"):
            stored[0]["source_id"] = fresh[0]["source_id"]


def keep_stored_venues(existing_matches, fresh_matches):
    """365Scores never supplies a venue (and SofaScore's rugby events don't
    either), and a fresh match replaces its stored copy outright - so carry
    over a venue already known from elsewhere (365Scores detail, a team's
    home record, Wikipedia). Never overwrite a venue the fresh parse itself
    gave."""
    by_source = {m["source_id"]: m for m in existing_matches if m.get("source_id")}
    by_ident = {(m.get("home"), m.get("away"), m.get("date")): m for m in existing_matches}
    for m in fresh_matches:
        sid = m.get("source_id") or ""
        if not (sid.startswith("365scores:") or sid.startswith("sofascore:")):
            continue
        stored = by_source.get(sid) or by_ident.get((m.get("home"), m.get("away"), m.get("date")))
        if stored and stored.get("venue") and not m.get("venue"):
            m["venue"] = stored["venue"]


def merge_league_matches(existing_matches, freshly_parsed_matches, detect_reschedules=True):
    """Combine what's already stored for a league with a fresh parse of
    the page, so fixtures.json always holds the full season (past and
    future) for the app to browse. This only ever runs when the league's
    page was actually fetched this run (run()'s fetch-worthiness check -
    see league_needs_fetch() - decides that part, before this function is
    even called); once it has been, every match the fresh parse found gets
    applied in full:

      - A match already stored: replaced with the freshly parsed version
        (picks up new scores, attendance, a kick-off time change, or a
        placeholder team name being resolved to the real one).
      - A match that's brand new (wasn't stored before): added.
      - A match that was stored before but the fresh parse no longer has
        (e.g. an older round the page doesn't list anymore): left exactly
        as stored - not touched, not dropped.

    Once a match has been scraped into fixtures.json it never disappears
    on a later run - the only two things that ever happen to a match on a
    subsequent run are (a) getting its fields overwritten by a fresh
    parse, or (b) a brand new one getting appended.

    Matching is by the source's own game id ("source_id") where both the
    stored and the fresh match have one (365Scores, SofaScore), so a date
    change or a renamed team just updates the stored match in place.

    Known limitation, for matches without one: they're matched between
    runs by (home, away, date), so a date change normally reads as a
    brand new fixture rather than "the same match, new date". The common case - an unplayed match
    whose exact day/kickoff shifts by a few days as it gets locked in
    (e.g. a finals slot first published loosely, then confirmed) - is
    handled below via RESCHEDULE_WINDOW_DAYS; anything moved further out
    than that (a genuine postponement) still isn't recognized, and the
    stale old-dated entry is left behind rather than replaced.
    """
    # De-duplicate existing_matches by identity before loading - a league
    # may have ended up with two entries for the same fixture under different
    # home/away orderings (e.g. after the EFA/AFLE column-swap logic was
    # updated).  Keep the entry with the most information (prefer the one
    # that has a score, or if tied, the one that has a date).
    deduped_existing = {}
    for m in existing_matches:
        ident = _match_identity(m)
        if ident not in deduped_existing:
            deduped_existing[ident] = m
        else:
            prev = deduped_existing[ident]
            if (m.get("score") is not None and prev.get("score") is None) or \
               (m.get("date") is not None and prev.get("date") is None):
                deduped_existing[ident] = m
    existing_matches = list(deduped_existing.values())

    merged = {_match_identity(m): m for m in existing_matches}

    # Secondary index: team pairs (without date) for stale entries whose
    # date was None when first stored.  Used below to replace a dateless
    # entry once the page finally publishes a date for that fixture.
    pair_to_dateless_key = {
        ident[0]: ident
        for ident in merged
        if ident[1] is None
    }

    # Secondary index: team pairs with a dated-but-unplayed stored entry.
    # Used below to catch the RESCHEDULE_WINDOW_DAYS case - a fixture whose
    # date shifted by a few days as it got locked in, rather than one that
    # simply isn't dated yet (that's pair_to_dateless_key, above). Only
    # unplayed matches are indexed - a fixture that's already been played
    # is never "the same match, rescheduled".
    pair_to_unplayed_key = {
        ident[0]: ident
        for ident, stored in merged.items()
        if ident[1] is not None and stored.get("score") is None
    }

    # The source's own game id, where both sides have one: the surest
    # match there is - a game moved to another date, or a team renamed,
    # is still the same id, so it replaces its stored copy instead of
    # being added next to it.
    source_to_key = {
        stored["source_id"]: ident
        for ident, stored in merged.items()
        if stored.get("source_id")
    }

    for m in freshly_parsed_matches:
        ident = _match_identity(m)
        old_key = source_to_key.get(m.get("source_id")) if m.get("source_id") else None
        if old_key is not None:
            if old_key != ident:
                del merged[old_key]
                pair_to_dateless_key.pop(old_key[0], None)
                pair_to_unplayed_key.pop(old_key[0], None)
            source_to_key[m["source_id"]] = ident
            merged[ident] = m
            continue
        if ident[1] is not None and ident not in merged:
            # Fresh match has a real date but we have a dateless stale entry
            # for the same team pair: replace the stale entry (always - a
            # newly published date is exactly the kind of backfill we want).
            stale_key = pair_to_dateless_key.get(ident[0])
            # Otherwise, an unplayed stored entry for the same pair within
            # RESCHEDULE_WINDOW_DAYS is treated as the same fixture having
            # its date locked in/moved, not a second meeting. Skipped for
            # a full-season source (see prune_stale_rescheduled_matches).
            if stale_key is None and m.get("score") is None and detect_reschedules:
                candidate = pair_to_unplayed_key.get(ident[0])
                if candidate is not None:
                    days = _date_diff_days(candidate[1], ident[1])
                    if days is not None and days <= RESCHEDULE_WINDOW_DAYS:
                        stale_key = candidate
            if stale_key is not None:
                del merged[stale_key]
                pair_to_dateless_key.pop(ident[0], None)
                pair_to_unplayed_key.pop(ident[0], None)
        merged[ident] = m
    return list(merged.values())


def sync_playoff_scores_into_matches(matches, key, bracket):
    """Backfill a playoff match's score in `matches` (in place) from the
    just-fetched playoffs bracket for league `key`, for a league whose
    `matches` entries for these games come from somewhere other than the
    bracket itself (e.g. a knockout round set purely by seeding, with no
    separate box-template writeup on the page yet). For AFLE/EFA-style
    leagues, the real source of these `matches` entries is
    parse_americanfootballbox_matches() (see fetch_and_parse's "wikitable"
    branch) reading the page's own {{Americanfootballbox}} templates
    directly - this is just a defensive backfill in case that ever comes
    up empty (e.g. a page redesign) while the {{4TeamBracket}} template
    still resolves a final score.

    Matches a bracket game to a stored `matches` entry the same way
    merge_league_matches() matches anything else: same league, same
    (sorted team pair, date) identity - and only ever fills in a score
    that's still None, never overwrites one already there."""
    if not bracket:
        return
    by_ident = {}
    for m in matches:
        if m.get("league") == key:
            by_ident.setdefault(_match_identity(m), m)
    for round_ in bracket.get("rounds", []):
        for game in round_.get("matches", []):
            score1, score2 = game.get("score1"), game.get("score2")
            if score1 is None or score2 is None:
                continue
            team1, team2 = game.get("team1"), game.get("team2")
            ident = (tuple(sorted([team1 or "", team2 or ""])), game.get("date"))
            stored = by_ident.get(ident)
            if stored is None or stored.get("score") is not None:
                continue
            if stored.get("home") == team1:
                stored["score"] = f"{score1}-{score2}"
            else:
                stored["score"] = f"{score2}-{score1}"


def insert_playoff_matches(matches, key, cfg, bracket):
    """For a league whose "playoffs" config sets "insert_matches" (CFL),
    add each bracket game with both teams known to `matches` (in place)
    when there's no stored match for it yet - team1 (the higher seed, who
    hosts) as home, with whatever date/venue the bracket carries. It has
    no kickoff time, so match_needs_score_check() treats it as worth
    re-checking, and the next run re-fetches the home team's page to fill
    the time/venue in (merge_league_matches() replaces it in place, same
    (team pair, date) identity).

    Also copies a stored match's date/venue back onto its bracket game
    where the bracket itself has none (CFL's RD1/RD2 labels give a date
    but no venue), so the Playoffs tab shows where each game is."""
    if not bracket or not (cfg.get("playoffs") or {}).get("insert_matches"):
        return 0
    by_pair = {}
    for m in matches:
        if m.get("league") == key:
            by_pair.setdefault(_match_identity(m)[0], []).append(m)
    added = 0
    for round_ in bracket.get("rounds", []):
        for game in round_.get("matches", []):
            team1, team2 = game.get("team1"), game.get("team2")
            if not team1 or not team2 or not game.get("date"):
                continue  # undecided slot, or no way to tell it from a regular-season meeting
            pair = tuple(sorted([team1, team2]))
            stored = next((m for m in by_pair.get(pair, []) if m.get("date") == game["date"]), None)
            if stored is not None:
                game["venue"] = game.get("venue") or stored.get("venue")
                continue
            score = None
            if game.get("score1") is not None and game.get("score2") is not None:
                score = f"{game['score1']}-{game['score2']}"
            new_match = {
                "league": key,
                "home": team1,
                "away": team2,
                "score": score,
                "date": game["date"],
                "time": None,
                "utc": None,
                "venue": game.get("venue"),
                "attendance": None,
            }
            matches.append(new_match)
            by_pair.setdefault(pair, []).append(new_match)
            added += 1
    return added


# ---------------------------------------------------------------------------
# SVNS (World Rugby Sevens Series) standings - a league config's "svns"
# block. Stored under data["standings"][key] as breadcrumb groups, so
# matches.html's round-picker gives one tab per prefix:
#   "Series · Men's series"   the series points table (from Wikipedia)
#   "Series · Grand Finals"   once Wikipedia fills in its team names
#   "<Leg> · Pool A" ...      built here from the stored results
# and each leg's two brackets go in data["playoffs"] under
# "<key>|<Leg>|cup" / "<key>|<Leg>|5th", tagged with "league" and
# "standings_tab" so the Standings view can draw them under that leg's
# pools (they also show up in the Playoffs view's dropdown).
#
# Pool ranking, as World Rugby applies it (checked against every 2024-25
# and 2025-26 leg on Wikipedia - e.g. 2025 Dubai: Argentina above South
# Africa on 4 points each by beating them, despite a worse points
# difference; 2025 USA Sevens: Spain/NZ/Australia all on 7 points and one
# win each, ordered by overall pool points difference):
#   * 3 points a win, 2 a draw, 0 a loss, +1 bonus point for losing by 7
#     or fewer.
#   * Two teams level on points: the winner of their pool game.
#   * Three or more level: pool points difference, then pool points
#     scored. (World Rugby's next steps are tries difference and tries
#     scored - not available, scores only come as a total.) Any two left
#     level after that go back to their head-to-head.
# ---------------------------------------------------------------------------
SVNS_WIN_POINTS, SVNS_DRAW_POINTS, SVNS_LOSS_POINTS = 3, 2, 0
SVNS_BONUS_MARGIN = 7
SVNS_ADVANCE_COLOUR = "#BBF3BB"
SVNS_POOL_LEGEND = {
    SVNS_ADVANCE_COLOUR: "Cup semi-finals",
    "white": "5th place semi-finals",
}
SVNS_SERIES_LEGEND = {
    "gold": "Event champions",
    "silver": "Event runners-up",
    "#CD7F32": "Event third place",
}
# How many days before a leg starts its Wikipedia page is checked for the
# pools (the draw is made a week or two out; red-link pages before that).
SVNS_POOL_LOOKAHEAD_DAYS = 14


def _svns_score(m):
    """(home points, away points) for a scored match, else None. A live
    game's running score doesn't count - pool tables shouldn't move until
    a result is final (see apply_live_state)."""
    if m.get("status") == "live":
        return None
    s = m.get("score")
    if not s:
        return None
    parts = re.match(r"^\s*(\d+)\s*[-–]\s*(\d+)", str(s))
    return (int(parts.group(1)), int(parts.group(2))) if parts else None


def _svns_leg_matches(matches, key, leg):
    """The league's matches played during this leg, earliest first. The
    stored "date" is the UTC date (SofaScore), so the window gets a day of
    slack each side - legs are always at least a week apart."""
    start = (datetime.strptime(leg["start"], "%Y-%m-%d") - timedelta(days=1)).strftime("%Y-%m-%d")
    end = (datetime.strptime(leg["end"], "%Y-%m-%d") + timedelta(days=1)).strftime("%Y-%m-%d")
    games = [m for m in matches if m.get("league") == key and m.get("date") and start <= m["date"] <= end]
    return sorted(games, key=lambda m: (m.get("utc") or m["date"], m.get("time") or ""))


def _svns_pool_games(pool_teams, leg_games):
    """Each pair's first meeting inside the pool - a later game between
    the same two (a Cup final between pool-mates) is knockout, not pool."""
    teams = set(pool_teams)
    seen, games = set(), []
    for m in leg_games:
        pair = frozenset((m["home"], m["away"]))
        if m["home"] in teams and m["away"] in teams and m["home"] != m["away"] and pair not in seen:
            seen.add(pair)
            games.append(m)
    return games


def rank_svns_pool(pool_teams, pool_games):
    """Pool table rows, ranked by the rules above."""
    stats = {t: {"team": t, "played": 0, "win": 0, "draw": 0, "loss": 0, "for": 0,
                 "against": 0, "bonus": 0, "points": 0} for t in pool_teams}
    h2h = {}  # (winner, loser) pairs
    for m in pool_games:
        sc = _svns_score(m)
        if not sc:
            continue
        for team, own, opp in ((m["home"], sc[0], sc[1]), (m["away"], sc[1], sc[0])):
            row = stats[team]
            row["played"] += 1
            row["for"] += own
            row["against"] += opp
            if own > opp:
                row["win"] += 1
                row["points"] += SVNS_WIN_POINTS
            elif own == opp:
                row["draw"] += 1
                row["points"] += SVNS_DRAW_POINTS
            else:
                row["loss"] += 1
                row["points"] += SVNS_LOSS_POINTS
                if opp - own <= SVNS_BONUS_MARGIN:
                    row["bonus"] += 1
                    row["points"] += 1
        if sc[0] != sc[1]:
            winner, loser = (m["home"], m["away"]) if sc[0] > sc[1] else (m["away"], m["home"])
            h2h[(winner, loser)] = True
    for row in stats.values():
        row["diff"] = row["for"] - row["against"]

    def head_to_head(a, b):
        if h2h.get((a, b)):
            return [a, b]
        if h2h.get((b, a)):
            return [b, a]
        return None

    def break_tie(teams):
        if len(teams) == 1:
            return teams
        if len(teams) == 2:
            decided = head_to_head(*teams)
            if decided:
                return decided
        # 3+ level (or two who drew): points difference, then points
        # scored; any sub-group still level is broken again from the top.
        keyed = sorted(teams, key=lambda t: (-stats[t]["diff"], -stats[t]["for"]))
        out, i = [], 0
        while i < len(keyed):
            j = i
            k = (stats[keyed[i]]["diff"], stats[keyed[i]]["for"])
            while j < len(keyed) and (stats[keyed[j]]["diff"], stats[keyed[j]]["for"]) == k:
                j += 1
            group = keyed[i:j]
            if len(group) == 2 and len(teams) > 2:
                out.extend(head_to_head(*group) or sorted(group))
            else:
                out.extend(sorted(group))  # level on everything we know
            i = j
        return out

    by_points = {}
    for t in pool_teams:
        by_points.setdefault(stats[t]["points"], []).append(t)
    order = []
    for pts in sorted(by_points, reverse=True):
        order.extend(break_tie(by_points[pts]))

    has_draws = any(stats[t]["draw"] for t in pool_teams)
    rows = []
    for t in order:
        row = dict(stats[t])
        if not has_draws:
            row["draw"] = None
        row["highlight"] = None
        rows.append(row)
    return rows


def fetch_svns_leg_pools(page):
    """{"Pool A": [team, ...], ...} for the men's tournament on a leg's
    Wikipedia page - pool membership only; the tables themselves are
    rebuilt from results. {} if the page or its pools don't exist yet."""
    try:
        soup = BeautifulSoup(fetch_page_html(page), "html.parser")
    except Exception as e:
        print(f"  .. SVNS: no pools from {page} yet ({e})")
        return {}
    pools = {}
    for h in soup.find_all(re.compile(r"^h[2-4]$")):
        text = h.get_text(" ", strip=True)
        if h.name == "h2" and re.match(r"^Women", text, re.I):
            break  # men's pools only
        pm = re.match(r"^Pool ([A-Z])$", text)
        if not pm:
            continue
        table = h.find_next("table", class_="wikitable")
        if not table:
            continue
        teams = []
        for tr in table.find_all("tr"):
            tds = tr.find_all("td")
            if len(tds) >= 2:
                name = canonicalize_team_name(tds[1].get_text(" ", strip=True))
                if name:
                    teams.append(name)
        if teams:
            pools[f"Pool {pm.group(1)}"] = teams
    return pools


def _cell_background(cell):
    style = cell.get("style") or ""
    m = re.search(r"background(?:-color)?\s*:\s*([^;]+)", style)
    if m:
        return m.group(1).strip()
    return cell.get("bgcolor")


def _int_or_none(text):
    text = (text or "").replace("–", "-").replace("−", "-").replace("+", "").strip()
    return int(text) if re.fullmatch(r"-?\d+", text) else None


def fetch_svns_series_tables(page):
    """The series page's men's standings tables, as standings groups:
    {"Men's series": {...}, "Grand Finals": {...}}. Each row carries
    "legs" (the per-event points, as shown - "20", "—", "16*") and
    "leg_highlights" (gold/silver/bronze cell colours); the group carries
    "columns" (the event names). A table with no team names yet (the Grand
    Finals before they're seeded) is left out."""
    soup = BeautifulSoup(fetch_page_html(page), "html.parser")
    wanted = {"Men's": "Men's series", "Men's Grand Finals": "Grand Finals"}
    out = {}
    for h in soup.find_all("h3"):
        label = wanted.get(h.get_text(" ", strip=True).replace("’", "'"))
        if not label:
            continue
        table = h.find_next("table", class_="wikitable")
        if not table:
            continue
        trs = table.find_all("tr")
        header = next((tr for tr in trs if tr.find("th") and not tr.find("td")), None)
        if not header:
            continue
        heads = [th.get_text(" ", strip=True) for th in header.find_all("th")]
        try:
            total_i = next(i for i, t in enumerate(heads) if t.lower().startswith("points total"))
        except StopIteration:
            continue
        columns = heads[2:total_i]
        rows = []
        for tr in trs:
            cells = tr.find_all(["td", "th"])
            if not tr.find("td") or len(cells) < total_i + 1:
                continue
            team = canonicalize_team_name(cells[1].get_text(" ", strip=True))
            if not team:
                continue
            leg_cells = cells[2:total_i]
            rows.append({
                "team": team,
                "legs": [c.get_text(" ", strip=True) or None for c in leg_cells],
                "leg_highlights": [_cell_background(c) for c in leg_cells],
                "points": _int_or_none(cells[total_i].get_text(" ", strip=True)),
                "diff": _int_or_none(cells[total_i + 1].get_text(" ", strip=True)) if len(cells) > total_i + 1 else None,
                "highlight": _cell_background(cells[0]),
            })
        if rows:
            out[label] = {"rows": rows, "legend": SVNS_SERIES_LEGEND, "columns": columns}
    return out


def _svns_find_game(leg_games, a, b, after_utc):
    """The game between a and b after the pool stage, or None."""
    for m in leg_games:
        if {m["home"], m["away"]} == {a, b} and (m.get("utc") or "") > after_utc:
            return m
    return None


def _svns_bracket_match(leg, slot1, slot2, leg_games, after_utc):
    """A bracket card for slot1 v slot2, each (seed label, team or None).
    Returns (card, winner, loser) - winner/loser None until it's played."""
    (seed1, t1), (seed2, t2) = slot1, slot2
    card = {"seed1": seed1, "team1": t1, "score1": None,
            "seed2": seed2, "team2": t2, "score2": None,
            "date": None, "venue": leg.get("venue")}
    if not (t1 and t2):
        return card, None, None
    game = _svns_find_game(leg_games, t1, t2, after_utc)
    if not game:
        return card, None, None
    card["date"] = game.get("date")
    sc = _svns_score(game)
    if not sc:
        return card, None, None
    s1, s2 = sc if game["home"] == t1 else (sc[1], sc[0])
    card["score1"], card["score2"] = s1, s2
    if s1 == s2:
        return card, None, None
    return card, (t1 if s1 > s2 else t2), (t2 if s1 > s2 else t1)


def build_svns_brackets(key, league_name, leg, pool_rows, pool_complete, leg_games, pool_games):
    """The Cup (A1 v B2, B1 v A2 -> final + bronze final) and 5th place
    (A3 v B4, B3 v A4 -> 5th + 7th place finals) brackets for a 2 x 4 leg.
    A slot names its team once that pool is finished; until then it shows
    only its seed (e.g. "A1")."""
    after_utc = max((m.get("utc") or "" for m in pool_games), default="")

    def slot(pool, pos):
        letter = pool[-1]
        rows = pool_rows[pool]
        team = rows[pos - 1]["team"] if pool_complete[pool] and len(rows) >= pos else None
        return (f"{letter}{pos}", team)

    def bracket(semi_slots, labels, title):
        (sf1, w1, l1), (sf2, w2, l2) = (_svns_bracket_match(leg, a, b, leg_games, after_utc)
                                        for a, b in semi_slots)
        fin, _, _ = _svns_bracket_match(leg, (None, w1), (None, w2), leg_games, after_utc)
        cons, _, _ = _svns_bracket_match(leg, (None, l1), (None, l2), leg_games, after_utc)
        return {
            "name": f"{league_name} · {leg['label']} · {title}",
            "league": key,
            "standings_tab": leg["label"],
            "title": title,
            "rounds": [
                {"label": labels[0], "matches": [sf1, sf2]},
                {"label": labels[1], "matches": [fin]},
                {"label": labels[2], "matches": [cons], "standalone": True},
            ],
        }

    cup = bracket([(slot("Pool A", 1), slot("Pool B", 2)), (slot("Pool B", 1), slot("Pool A", 2))],
                  ("Semi-finals", "Final", "Bronze final"), "Cup")
    fifth = bracket([(slot("Pool A", 3), slot("Pool B", 4)), (slot("Pool B", 3), slot("Pool A", 4))],
                    ("5th place semi-finals", "5th place final", "7th place final"), "5th place")
    return {f"{key}|{leg['label']}|cup": cup, f"{key}|{leg['label']}|5th": fifth}


# How long after a leg ends to keep re-reading the series page for that
# leg's points column - Wikipedia usually fills it in within hours, but
# give up eventually rather than request it every run all season.
SVNS_SERIES_REFRESH_DAYS = 7


def svns_leg_in_progress(cfg, now):
    """True while one of this league's legs is being played (a day of
    slack each side, for UTC vs local dates). SVNS is a tournament:
    SofaScore only adds each round's games once its draw is set, so
    there's often no stored game "finished but scoreless" to trip
    league_needs_fetch() even though new games (the knockouts) are
    about to appear - so fetch every run during a leg."""
    svns = cfg.get("svns")
    if not svns:
        return False
    today = now.date()
    for leg in svns["legs"]:
        start = datetime.strptime(leg["start"], "%Y-%m-%d").date()
        end = datetime.strptime(leg["end"], "%Y-%m-%d").date()
        if start - timedelta(days=1) <= today <= end + timedelta(days=1):
            return True
    return False


def svns_series_stale(data, key, cfg, now):
    """True if a leg that ended within SVNS_SERIES_REFRESH_DAYS still has
    an empty points column in the stored series table - i.e. the last
    fetch ran before Wikipedia added that leg's points, and the league
    has since been skipped (every game scored) so nothing re-read it."""
    svns = cfg.get("svns")
    if not svns:
        return False
    series = (data["standings"].get(key) or {}).get("Series · Men's series")
    if not series or not series.get("rows"):
        return True
    columns = series.get("columns") or []
    today = now.date()
    for leg in svns["legs"]:
        end = datetime.strptime(leg["end"], "%Y-%m-%d").date()
        if not (end < today <= end + timedelta(days=SVNS_SERIES_REFRESH_DAYS)):
            continue
        if leg["label"] not in columns:
            return True
        i = columns.index(leg["label"])
        if all(not ((r.get("legs") or [])[i:i + 1] or [None])[0] for r in series["rows"]):
            return True
    return False


def update_svns_standings(data, key, cfg, now, fetch_series=True):
    """Rebuild data["standings"][key] (series table + every leg's pools)
    and the legs' brackets in data["playoffs"]. Pools and brackets come
    only from stored matches, so this is cheap to run every time; the
    Wikipedia requests are the series page (when fetch_series, or nothing
    is stored yet) and a leg page's pool draw (only for a leg starting
    within SVNS_POOL_LOOKAHEAD_DAYS with no pools known yet)."""
    svns = cfg["svns"]
    previous = data["standings"].get(key) or {}
    groups = {}

    series = None
    if fetch_series or not any(label.startswith("Series · ") for label in previous):
        try:
            series = fetch_svns_series_tables(svns["series_page"])
        except Exception as e:
            print(f"  !! SVNS series table failed: {e}", file=sys.stderr)
    if series:
        for label, group in series.items():
            groups[f"Series · {label}"] = group
    else:  # keep whatever series table was stored
        for label, group in previous.items():
            if label.startswith("Series · "):
                groups[label] = group

    for name in [k for k, b in data["playoffs"].items() if b.get("league") == key]:
        del data["playoffs"][name]

    today = now.date()
    for leg in svns["legs"]:
        # SofaScore sends no venue for sevens games, and every game of a
        # leg is played in the one stadium - so stamp the leg's venue on
        # each of its games (stored ones too, so old rows pick it up).
        if leg.get("venue"):
            for m in _svns_leg_matches(data["matches"], key, leg):
                if not m.get("venue"):
                    m["venue"] = leg["venue"]

        pools = leg.get("pools")
        if not pools:  # a previous run's draw, read back off the stored tables
            prefix = f"{leg['label']} · "
            pools = {label[len(prefix):]: [r["team"] for r in g.get("rows", [])]
                     for label, g in previous.items() if label.startswith(prefix)}
        if not pools:
            start = datetime.strptime(leg["start"], "%Y-%m-%d").date()
            end = datetime.strptime(leg["end"], "%Y-%m-%d").date()
            if start - timedelta(days=SVNS_POOL_LOOKAHEAD_DAYS) <= today <= end + timedelta(days=1):
                pools = fetch_svns_leg_pools(leg["page"])
        if not pools:
            continue

        leg_games = _svns_leg_matches(data["matches"], key, leg)
        pool_rows, pool_complete, all_pool_games = {}, {}, []
        for pool in sorted(pools):
            teams = pools[pool]
            games = _svns_pool_games(teams, leg_games)
            all_pool_games.extend(games)
            rows = rank_svns_pool(teams, games)
            n = len(teams)
            complete = sum(1 for g in games if _svns_score(g)) == n * (n - 1) // 2
            if complete and len(pools) == 2:
                for row in rows[:2]:
                    row["highlight"] = SVNS_ADVANCE_COLOUR
            pool_rows[pool], pool_complete[pool] = rows, complete
            groups[f"{leg['label']} · {pool}"] = {
                "rows": rows,
                "legend": SVNS_POOL_LEGEND if len(pools) == 2 else {},
            }

        if sorted(pools) == ["Pool A", "Pool B"] and all(len(t) == 4 for t in pools.values()):
            data["playoffs"].update(build_svns_brackets(
                key, cfg["name"], leg, pool_rows, pool_complete, leg_games, all_pool_games))

    # Explicit tab/group order - the stored JSON's key order isn't kept
    # by every store this passes through.
    for i, group in enumerate(groups.values()):
        group["order"] = i
    data["standings"][key] = groups
    legs_shown = len({label.split(" · ")[0] for label in groups} - {"Series"})
    print(f"  -> SVNS standings: {len(groups)} table(s), {legs_shown} leg(s) with pools")


# ---------------------------------------------------------------------------
# Supabase storage. matches.html reads from Supabase rather than a deployed
# fixtures.json (every push used to store a new ~1.8 MB copy of it in Vercel
# deployment storage). Two tables - see supabase/schema.sql:
#   matches        one row per match, keyed by match_id()
#   fixtures_meta  single row (id=1): every other top-level key as one jsonb
# Talks to PostgREST directly with urllib, like the rest of this script.
# fixtures.json is still written locally as a backup/cache, and is the
# fallback if Supabase can't be reached or hasn't been seeded yet.
# ---------------------------------------------------------------------------

def _load_env_file(path):
    """Minimal KEY=VALUE parser for .env.local (no python-dotenv dependency)."""
    env = {}
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            env[k.strip()] = v.strip().strip('"').strip("'")
    return env

# Deliberately read only from this repo's .env.local, never the plain
# SUPABASE_* shell variables - those (in ~/.bashrc) belong to a different
# Supabase project.
_ENV = _load_env_file(Path(__file__).parent / ".env.local")
# Accept either the project URL or the REST URL Supabase also shows
# (https://<ref>.supabase.co/rest/v1) - requests add /rest/v1 themselves.
SUPABASE_URL = re.sub(r"/rest/v1$", "", _ENV.get("SUPABASE_URL", "").rstrip("/"))
SUPABASE_SECRET_KEY = _ENV.get("SUPABASE_SECRET_KEY", "")
SUPABASE_PAGE_SIZE = 1000   # Supabase's default PostgREST max rows per request
SUPABASE_WRITE_BATCH = 500

# The optional per-match fields, as (JSON key, column name). Anything else
# in a match dict outside these and MATCH_CORE_FIELDS isn't stored - see
# _match_to_row()'s warning.
MATCH_CORE_FIELDS = ("league", "home", "away", "score", "date", "time", "utc", "venue", "attendance")
MATCH_EXTRA_FIELDS = (("ot", "ot"), ("group", "group_name"), ("round", "round"),
                      ("referee", "referee"), ("status", "status"), ("source_id", "source_id"),
                      ("pens", "pens"), ("period", "period"), ("game_clock", "game_clock"),
                      ("note", "note"))

# Snapshot of what Supabase held when load_existing() ran, so save() only
# writes rows that actually changed. None = not loaded from Supabase.
_db_snapshot = None


class SupabaseError(RuntimeError):
    pass


def supabase_enabled():
    return bool(SUPABASE_URL and SUPABASE_SECRET_KEY)


# Whether the matches table has each newer optional column yet (added with
#   alter table matches add column if not exists source_id text;
#   alter table matches add column if not exists pens text;
#   alter table matches add column if not exists period text;
#   alter table matches add column if not exists game_clock text;
#   alter table matches add column if not exists note text;
# in the Supabase SQL editor). Until it does, that field is kept in the
# local fixtures.json only and left out of every row sent to Supabase -
# for source_id, matching then falls back to team pair + date, as before.
_OPTIONAL_COLUMNS = ("source_id", "pens", "period", "game_clock", "note")
_column_present = {}


def _supabase_has_column(col):
    if not supabase_enabled():
        return False
    if col not in _column_present:
        try:
            _supabase_request("GET", f"matches?select={col}&limit=1")
            _column_present[col] = True
        except SupabaseError as e:
            if col not in str(e):
                raise
            print(f"!! Supabase: matches.{col} column missing - run "
                  f"'alter table matches add column if not exists {col} text;' "
                  f"in the SQL editor. Not storing {col} until then.", file=sys.stderr)
            _column_present[col] = False
    return _column_present[col]


def _supabase_request(method, path, body=None, extra_headers=None):
    headers = {
        "apikey": SUPABASE_SECRET_KEY,
        "Authorization": f"Bearer {SUPABASE_SECRET_KEY}",
        "Content-Type": "application/json",
    }
    headers.update(extra_headers or {})
    payload = json.dumps(body, ensure_ascii=False).encode("utf-8") if body is not None else None
    req = Request(f"{SUPABASE_URL}/rest/v1/{path}", data=payload, headers=headers, method=method)
    try:
        with urlopen(req, timeout=60, context=_SSL_CONTEXT) as resp:
            raw = resp.read()
    except HTTPError as e:
        detail = e.read().decode("utf-8", "replace")[:500]
        raise SupabaseError(f"{method} {path.split('?')[0]} -> HTTP {e.code}: {detail}") from e
    except (URLError, TimeoutError, OSError) as e:
        raise SupabaseError(f"{method} {path.split('?')[0]} -> {e}") from e
    return json.loads(raw) if raw else None


def match_id(m):
    """Stable row key: league + _match_identity() (sorted team pair, date).
    Hashed so it's URL-safe in PostgREST filters whatever the team names."""
    pair, date = _match_identity(m)
    raw = "|".join([m.get("league") or "", pair[0], pair[1], date or ""])
    return hashlib.sha1(raw.encode("utf-8")).hexdigest()[:16]


def _match_to_row(m):
    unknown = set(m) - set(MATCH_CORE_FIELDS) - {k for k, _ in MATCH_EXTRA_FIELDS}
    if unknown:
        print(f"!! Supabase: match field(s) {sorted(unknown)} have no column and won't be stored "
              f"({m.get('league')}: {m.get('home')} v {m.get('away')})", file=sys.stderr)
    att = m.get("attendance")
    if att is not None:
        digits = re.sub(r"[,\s]", "", str(att))
        if digits.isdigit():
            att = int(digits)
        else:
            print(f"!! Supabase: non-numeric attendance {att!r} stored as null "
                  f"({m.get('league')}: {m.get('home')} v {m.get('away')})", file=sys.stderr)
            att = None
    row = {"match_id": match_id(m)}
    for k in MATCH_CORE_FIELDS:
        row[k] = m.get(k)
    row["attendance"] = att
    for key, col in MATCH_EXTRA_FIELDS:
        if key in _OPTIONAL_COLUMNS and not _supabase_has_column(col):
            continue
        row[col] = bool(m.get(key)) if key == "ot" else m.get(key)
    return row


def _row_to_match(r):
    """Inverse of _match_to_row(), giving back exactly the dict shape the
    rest of this script (and the old fixtures.json) uses."""
    m = {k: r.get(k) for k in MATCH_CORE_FIELDS}
    if m["attendance"] is not None:
        m["attendance"] = str(m["attendance"])
    if m["utc"]:
        m["utc"] = datetime.fromisoformat(m["utc"]).astimezone(timezone.utc).isoformat()
    for key, col in MATCH_EXTRA_FIELDS:
        if r.get(col):
            m[key] = r[col]
    return m


def _supabase_fetch_rows():
    rows, offset = [], 0
    while True:
        page = _supabase_request(
            "GET",
            f"matches?select=*&order=date.asc.nullslast,time.asc.nullslast,match_id.asc"
            f"&limit={SUPABASE_PAGE_SIZE}&offset={offset}")
        rows.extend(page)
        if len(page) < SUPABASE_PAGE_SIZE:
            return rows
        offset += SUPABASE_PAGE_SIZE


def _comparable_row(r):
    """A row as fetched back from Supabase, normalized to compare equal to
    the same match freshly built by _match_to_row()."""
    return _match_to_row(_row_to_match(r))


def _load_local():
    if OUTPUT_FILE.exists():
        with open(OUTPUT_FILE, "r", encoding="utf-8") as f:
            return json.load(f)
    return None


def load_existing():
    global _db_snapshot
    data = None
    if supabase_enabled():
        try:
            meta = _supabase_request("GET", "fixtures_meta?id=eq.1&select=data")
            if meta:
                rows = _supabase_fetch_rows()
                # Deep copy: the cleanups in run() edit standings/playoffs in
                # place, and a shallow copy shares those with _db_snapshot,
                # so save() would see no change and never write them.
                data = copy.deepcopy(meta[0]["data"])
                data["matches"] = [_row_to_match(r) for r in rows]
                _db_snapshot = {
                    "meta": meta[0]["data"],
                    "rows": {r["match_id"]: _comparable_row(r) for r in rows},
                }
                print(f"Loaded {len(rows)} matches from Supabase")
            else:
                # Empty table: seed from the local file rather than starting
                # from nothing (which would drop every match no longer listed
                # on its source page). save() then writes all of it.
                print("Supabase has no fixtures yet - seeding from local fixtures.json")
                _db_snapshot = {"meta": None, "rows": {}}
        except SupabaseError as e:
            print(f"!! Supabase load failed, falling back to local fixtures.json: {e}", file=sys.stderr)
    if data is None:
        data = _load_local()
    if data is None:
        return {"updated": None, "leagues": {}, "matches": [], "standings": {}, "playoffs": {}}
    data.setdefault("standings", {})
    data.setdefault("playoffs", {})
    return data


def _save_to_supabase(data):
    """Write only what changed since load_existing(). Returns True if
    anything was written. Raises SupabaseError on failure."""
    snapshot = _db_snapshot
    if snapshot is None:
        # load_existing() didn't read Supabase (it was unreachable then), so
        # re-read now to diff against the real current contents.
        meta = _supabase_request("GET", "fixtures_meta?id=eq.1&select=data")
        snapshot = {
            "meta": meta[0]["data"] if meta else None,
            "rows": {r["match_id"]: _comparable_row(r) for r in _supabase_fetch_rows()},
        }

    new_rows = {}
    for m in data["matches"]:
        row = _match_to_row(m)
        if row["match_id"] in new_rows:
            print(f"!! Supabase: duplicate match_id {row['match_id']} "
                  f"({m.get('league')}: {m.get('home')} v {m.get('away')} {m.get('date')}) - keeping first",
                  file=sys.stderr)
            continue
        new_rows[row["match_id"]] = row

    changed = [r for k, r in new_rows.items() if snapshot["rows"].get(k) != r]
    removed = [k for k in snapshot["rows"] if k not in new_rows]

    meta = {k: v for k, v in data.items() if k != "matches"}
    strip = lambda d: {k: v for k, v in (d or {}).items() if k != "updated"}
    meta_changed = snapshot["meta"] is None or strip(snapshot["meta"]) != strip(meta)

    if not (changed or removed or meta_changed):
        return False

    upsert = {"Prefer": "resolution=merge-duplicates,return=minimal"}
    for i in range(0, len(changed), SUPABASE_WRITE_BATCH):
        _supabase_request("POST", "matches?on_conflict=match_id",
                          changed[i:i + SUPABASE_WRITE_BATCH], upsert)
    for i in range(0, len(removed), 100):
        ids = ",".join(removed[i:i + 100])
        _supabase_request("DELETE", f"matches?match_id=in.({ids})",
                          extra_headers={"Prefer": "return=minimal"})
    # Meta last, so its `updated` only moves once the match rows are in.
    _supabase_request("POST", "fixtures_meta?on_conflict=id",
                      {"id": 1, "data": meta}, upsert)
    print(f"Supabase: upserted {len(changed)} match(es), deleted {len(removed)}, "
          f"meta {'updated' if meta_changed else 'unchanged'}")
    return True


def save(data):
    data["updated"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
    # Local copy first: a backup/cache even if the Supabase write fails.
    with open(OUTPUT_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    if not supabase_enabled():
        print("!! SUPABASE_URL / SUPABASE_SECRET_KEY not set - only wrote local fixtures.json", file=sys.stderr)
        return
    # A Supabase outage (e.g. project paused) must not fail the run: the local
    # fixtures.json is already written, so log and carry on with exit 0.
    try:
        if not _save_to_supabase(data):
            print("Supabase: no changes")
    except SupabaseError as e:
        print(f"!! Supabase save failed, only wrote local fixtures.json: {e}", file=sys.stderr)


# ---------------------------------------------------------------------------
# Single-team results-matrix updates - deliberately NOT LEAGUES entries.
# Some Wikipedia league pages publish results only as a big round-robin
# score matrix (Template:Sports results - a triangular grid of
# match_XXX_YYY= cells), sometimes alongside separate "Interzonal matches"
# wikitables for teams outside the main grid. That's a layout none of the
# parsers above handle, and building a full generic N-team parser for it
# isn't worth it when the app only actually needs one team's results out
# of the whole grid. Fixture dates, kickoff times, and venues for these
# leagues are assumed to already be in fixtures.json from wherever they
# were originally entered (see the hardcoded blocks in fixtures.json for
# each such team); this only ever fills in a missing score on an
# already-listed match for that one team.
#
# MATRIX_TEAMS below is the team-agnostic config for this: add an entry
# per team and update_matrix_team_results() (called once per entry from
# run()) handles it the same way regardless of which team/league it is.
# Vélez Sarsfield (Argentina Liga Profesional) was the first of these;
# Torpedo Moscow (Russian First League) reuses the exact same code path.
# ---------------------------------------------------------------------------
MATRIX_TEAMS = {
    "velez": {
        "team_name": "Vélez Sarsfield",
        "league_key": "argentina-liga-profesional-2026",
        # Results now come from 365Scores (competition 72 = Argentina
        # Liga Profesional; team 872 = Velez Sarsfield) instead of the
        # Wikipedia results-matrix page - see
        # update_matrix_team_results_scores365(). The matrix page was
        # slow to get updated with new results and fragile to parse
        # (triangular grid keyed by 3-letter team codes, split across
        # Apertura/Clausura blocks - see parse_matrix_team_results).
        # Standings below are UNCHANGED - still scraped from Wikipedia,
        # since 365Scores wasn't asked to replace those, just results.
        "scores365_competition_id": 72,
        "scores365_team_id": 872,
        # Argentina is UTC-3 year-round (no DST since 2009). Needed to
        # convert 365Scores' UTC startTime back to the Argentina-local
        # calendar date fixtures.json's own "date" field uses (Wikipedia's
        # convention throughout this file) - an evening kickoff (e.g.
        # 21:30 local) lands after midnight UTC, one calendar day later,
        # so matching on the UTC date directly would miss it. See
        # update_matrix_team_results_scores365().
        "scores365_utc_offset": -3,
        # 365Scores lists the Apertura under the same competition/season
        # as the Clausura tracked here - ignore anything before it.
        "scores365_min_date": "2026-07-01",
        "completed": True,
        # The season is split into two independent tournaments (Torneo
        # Apertura, Torneo Clausura), each with its own "Standings" section
        # containing a Zone A and Zone B table. This reuses the same
        # "phases" shape as the FIBA LEAGUES entries above (see the module
        # comment there) - fetch_standings()/fetch_phased_standings() don't
        # care that this cfg lives in MATRIX_TEAMS rather than LEAGUES,
        # they just read cfg["standings"]. Each phase's heading_id list
        # auto-collects whatever standings-shaped tables sit under it
        # (i.e. both zones), so "Zone A"/"Zone B" don't need to be spelled
        # out explicitly - see collect_subsection_tables(). Group labels
        # come out as "Apertura · Zone A", "Clausura · Zone B", etc.,
        # which matches.html's round-picker splits on to let the user
        # switch between Apertura and Clausura.
        "standings": {
            "page": "2026_AFA_Liga_Profesional_de_Fútbol",
            "phases": [
                {"label": "Apertura", "heading_id": ["Torneo_Apertura", "Apertura"]},
                {"label": "Clausura", "heading_id": ["Torneo_Clausura", "Clausura"]},
            ],
        },
        # Torneo Clausura knockout bracket (round of 16 -> final) for the
        # Playoffs tab, from 365Scores' brackets endpoint for competition
        # 72 (above) - see fetch_scores365_bracket(). "season_num" is
        # 365Scores' id for the 2026 season: once it starts returning the
        # next season's bracket instead, the stored 2026 one is kept
        # rather than overwritten. Bump it (and the name) for 2027.
        "playoffs": {
            "name": "Liga Profesional 2026 · Torneo Clausura",
            "scores365_season_num": 228,
            # 365Scores spelling -> the standings table's, for names
            # _bracket_standings_name() can't tell apart on its own (both
            # Gimnasias share every word with both standings rows).
            "team_aliases": {
                "Gimnasia Mendoza": "Gimnasia y Esgrima (M)",
                "Gimnasia La Plata": "Gimnasia y Esgrima (LP)",
                "Estudiantes de La Plata": "Estudiantes (LP)",
            },
        },
    },
    "torpedo": {
        "team_name": "Torpedo Moscow",
        "league_key": "russian-first-league-2026-27",
        # Results now come from 365Scores (competition 92 = Russian First
        # League; team 1115 = Torpedo Moscow) instead of the Wikipedia
        # results-matrix page - see velez's config comment above for why
        # (same reasoning: slow to update, fragile triangular-grid parse).
        # Standings below are UNCHANGED - still scraped from Wikipedia.
        "scores365_competition_id": 92,
        "scores365_team_id": 1115,
        # Fetched on the same terms as a LEAGUES entry: only while a game is
        # live or played without a final score (no once-a-day check), shows
        # live scores, and is skipped when other leagues are named on the
        # command line.
        "league_rules": True,
        # Russia spans several time zones (Moscow, Yekaterinburg, Ufa,
        # Krasnoyarsk, Khabarovsk, ...), but the Wikipedia-matrix version
        # of this entry always rendered every match - home AND away - in
        # Moscow time regardless of the actual away venue's real zone
        # (there was never real per-venue timezone data to work from on
        # that page). Kept exactly the same here rather than introducing
        # a new, different behavior as a side effect of this migration -
        # an away game's displayed kickoff is Moscow-time-equivalent, not
        # necessarily the true local time at the away ground.
        "scores365_utc_offset": 3,
        # 365Scores' single-game detail carries each fixture's venue (the
        # game list itself doesn't), unlike its KHL pages. Look all of
        # Torpedo's games up once rather than only a short date window,
        # because the team only has its own 34 fixtures stored.
        "scores365_venues": True,
        "scores365_venue_all": True,
        # Future games not yet populated with a venue on 365Scores (and
        # home venues of opponents Torpedo hasn't visited yet) come from
        # SofaScore's Russian First League (tournament 204) team records.
        "team_venues_from_sofascore": True,
        "venue_sofascore_tournament_id": 204,
        "venue_sofascore_season_id": 97577,
        "team_venue_aliases": {
            "FC Nizhny Novgorod": "FC Nizhniy Novgorod",
            "Neftekhimik": "Neftekhimik Nizhnekamsk",
            "Sochi": "FC Sochi",
            "Ufa": "FC Ufa",
            "Ural": "Ural Yekaterinburg",
            "Yenisey Krasnoyarsk": "Enisey Krasnoyarsk",
        },
        # A team request also returns the end of the 2025-26 season.
        "scores365_min_date": "2026-07-01",
        # Single flat table (no Apertura/Clausura-style split), so this
        # just needs one "groups" entry - same shape as e.g. Currie Cup's
        # standings config in LEAGUES above.
        "standings": {
            "page": "2026–27_Russian_First_League",
            "groups": [
                {"label": "Table", "heading_ids": ["League_table", "Table", "Standings"]},
            ],
        },
    },
}


def _matrix_wikilink_aliases(cell_text):
    """A team/score cell on one of these results-matrix pages is either
    bare text, or a [[Target]] / [[Target|Display]] wikilink (occasionally
    {{nowrap|...}} wrapped for a couple of the longer team names so they
    don't line-wrap in the interzonal tables). Returns every name this
    cell could resolve to - the link target and the display text, when
    they differ - since fixtures.json's own matches (entered separately
    from this page) inconsistently use one or the other per team, e.g.
    "Talleres de Córdoba" (the link target) but "Estudiantes (LP)" (the
    display text)."""
    text = cell_text.strip()
    m = re.match(r"\{\{nowrap\|(.*)\}\}$", text)
    if m:
        text = m.group(1).strip()
    m = re.match(r"\[\[([^\]|]+)(?:\|([^\]]*))?\]\]$", text)
    if m:
        target, display = m.group(1).strip(), (m.group(2) or "").strip()
        return {target, display} if display else {target}
    return {text}


def _matrix_clean_cell(text):
    """Strip HTML comments, <ref>...</ref> footnotes, and self-closing
    <ref .../> tags out of a wikitext cell before trying to read a score
    out of it - real match cells occasionally carry a trailing footnote
    (VAR note, abandoned-match ref, etc.) right after the score with no
    separating whitespace, which would otherwise stop a strict
    start-to-end match from recognizing the score at all."""
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*/>", "", text)
    text = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.S)
    return text.strip()


_MATRIX_SCORE_PATTERN = re.compile(r"(\d+)\s*[\u2013\u2014\u2212-]\s*(\d+)")


def _matrix_score_from_cell(cell_text):
    """Normalize an interzonal-table score cell to fixtures.json's
    plain-hyphen format ('2-1'), or None if it isn't an actual final score
    - an unplayed fixture renders as a bare en dash '–', sometimes wrapped
    in a derby-name wikilink like [[Superclásico|–]]. Uses a search (not a
    strict full-string match) so a trailing footnote/comment right after
    the score doesn't hide it."""
    for alias in _matrix_wikilink_aliases(_matrix_clean_cell(cell_text)):
        m = _MATRIX_SCORE_PATTERN.search(alias)
        if m:
            return f"{m.group(1)}-{m.group(2)}"
    return None


def _matrix_cell_score(value):
    """Normalize a Sports-results-template matrix cell
    ('match_XXX_YYY=...') to fixtures.json's score format, or None if it's
    'null' (not this pairing's meaningful direction - see
    parse_matrix_team_results) or a bare dash (not played yet). Same
    search-based approach as _matrix_score_from_cell, for the same
    reason."""
    value = _matrix_clean_cell(value)
    if value == "" or value.lower() == "null":
        return None
    m = _MATRIX_SCORE_PATTERN.search(value)
    return f"{m.group(1)}-{m.group(2)}" if m else None


def parse_matrix_team_results(wikitext, team_code, team_name, interzonal_heading=None, debug=False):
    """Parse every result for one team (identified by its 3-letter
    Template:Sports results code) off a Wikipedia results-matrix page:
    matches from the round-robin score matrix (a triangular grid where
    exactly one of match_CODE_XXX / match_XXX_CODE is the meaningful
    direction for a given pair, the other being the literal string
    'null'), plus - if interzonal_heading is given - extra matches from
    separate wikitables under a "=====<interzonal_heading>=====" section
    (e.g. AFA Liga Profesional's cross-zone games, which aren't part of
    either zone's triangular grid).

    Some pages (e.g. AFA Liga Profesional, split into Apertura/Clausura)
    carry this same block MORE THAN ONCE per season, reusing the exact
    same team codes and layout each time. Whichever block is physically
    LAST in the document is treated as current, so a later occurrence of
    a given pairing always wins over an earlier one - not "first non-null
    wins", which would let a long-finished earlier phase's score for a
    pairing silently block that same pairing's separate, currently-
    relevant later result from ever being read. Same "last one wins"
    treatment applies to the interzonal tables, which are also repeated
    per phase under an identical heading when present.

    Returns a list of (home_aliases, away_aliases, score_or_None) tuples,
    where each *_aliases is a set of name variants for that team (see
    _matrix_wikilink_aliases) so the caller can match against however
    fixtures.json happens to already spell that team's name.

    If debug=True, also prints every raw match_CODE_XXX / match_XXX_CODE
    occurrence found on the page (there may be more than one per code -
    see above) and which one ultimately won, so a mismatch between what's
    actually on the page and what fixtures.json expects is visible
    directly instead of having to guess at it."""
    team_aliases = {}
    for m in re.finditer(r"\|name_([A-Z]{3})\s*=\s*(.+)", wikitext):
        team_aliases[m.group(1)] = _matrix_wikilink_aliases(m.group(2))
    this_team_aliases = team_aliases.get(team_code, {team_name})
    if debug:
        print(f"  [debug] resolved {len(team_aliases)} team code(s) from name_XXX= lines "
              f"({team_code + ' found' if team_code in team_aliases else team_code + ' NOT FOUND'})")

    # code -> raw cell text; a later occurrence in the document simply
    # overwrites an earlier one, so these end up holding whichever phase's
    # block appeared last (see docstring).
    home_direction, away_direction = {}, {}
    for m in re.finditer(rf"\|match_{team_code}_([A-Z]{{3}})\s*=\s*(.*)", wikitext):
        code, raw = m.group(1), m.group(2)
        if debug:
            cleaned = _matrix_clean_cell(raw)
            print(f"  [debug] match_{team_code}_{code} = {raw!r} -> "
                  f"{'null/skip' if cleaned.lower() == 'null' else _matrix_cell_score(raw)!r}"
                  f"{' (overwrites earlier occurrence)' if code in home_direction else ''}")
        if code != team_code and code in team_aliases:
            home_direction[code] = raw
    for m in re.finditer(rf"\|match_([A-Z]{{3}})_{team_code}\s*=\s*(.*)", wikitext):
        code, raw = m.group(1), m.group(2)
        if debug:
            cleaned = _matrix_clean_cell(raw)
            print(f"  [debug] match_{code}_{team_code} = {raw!r} -> "
                  f"{'null/skip' if cleaned.lower() == 'null' else _matrix_cell_score(raw)!r}"
                  f"{' (overwrites earlier occurrence)' if code in away_direction else ''}")
        if code != team_code and code in team_aliases:
            away_direction[code] = raw

    results = []
    for code, raw in home_direction.items():
        if _matrix_clean_cell(raw).lower() == "null":
            continue
        results.append((this_team_aliases, team_aliases[code], _matrix_cell_score(raw)))
    for code, raw in away_direction.items():
        if _matrix_clean_cell(raw).lower() == "null":
            continue
        results.append((team_aliases[code], this_team_aliases, _matrix_cell_score(raw)))

    if interzonal_heading:
        interzonal_sections = re.findall(
            rf"====={re.escape(interzonal_heading)}=====(.*?)(?:\n=====|\Z)", wikitext, re.S)
        if debug:
            print(f"  [debug] found {len(interzonal_sections)} '{interzonal_heading}' "
                  f"section(s) on the page - using the last one")
        if interzonal_sections:
            section = interzonal_sections[-1]
            for table in re.findall(r"\{\|.*?\n\|\}", section, re.S):
                for row in re.split(r"\n\|-\n?", table):
                    cell_lines = [
                        l.strip() for l in row.strip().split("\n")
                        if l.strip().startswith("|")
                        and not l.strip().startswith(("|-", "|}"))
                        and not l.strip().startswith("!")
                    ]
                    if len(cell_lines) != 3:
                        continue
                    home_raw, score_raw, away_raw = (
                        re.sub(r'^\|(?:style="[^"]*"\|)?(?:bgcolor=\S+\|)?', "", c)
                        for c in cell_lines
                    )
                    home_aliases = _matrix_wikilink_aliases(home_raw)
                    away_aliases = _matrix_wikilink_aliases(away_raw)
                    if not (this_team_aliases & (home_aliases | away_aliases)):
                        continue
                    results.append((home_aliases, away_aliases, _matrix_score_from_cell(score_raw)))
    return results


def _matrix_looks_unplayed(score):
    return not (score and re.match(r"^\d+-\d+$", score.strip()))


def update_matrix_league_standings(data, cfg):
    """Fetch a MATRIX_TEAMS league's standings (see the module comment
    above MATRIX_TEAMS for why leagues like Argentina Liga Profesional and
    the Russian First League aren't LEAGUES entries) and store them under
    cfg["league_key"] in data["standings"], exactly where matches.html
    expects to find any other league's standings. `cfg["standings"]` uses
    the same shape (page/groups/phases) as a LEAGUES entry's "standings"
    config, so this just calls fetch_standings() directly rather than
    going through the LEAGUES-only loop in run(). A league with no
    "standings" key configured is silently skipped. Always re-fetched
    every run, same reasoning as the LEAGUES standings fetch: a
    stale/mismatched heading id should get another chance next run rather
    than silently going stale forever, regardless of whether this team's
    own fixtures (update_matrix_team_results) found anything worth
    re-checking this time.
    """
    standings_cfg = cfg.get("standings")
    if not standings_cfg:
        return
    league_key = cfg["league_key"]
    try:
        standings = fetch_standings(cfg, league_key)
        if standings:
            data["standings"][league_key] = standings
            print(f"  -> standings: {len(standings)} table(s) for {cfg['team_name']}'s league")
    except Exception as e:
        print(f"  !! standings failed for {cfg['team_name']}'s league: {e}", file=sys.stderr)


# How often a scores365-backed MATRIX_TEAMS entry (currently velez,
# torpedo) gets checked regardless of whether anything's finished-but-
# scoreless (see league_needs_fetch_for()). That gate alone would never
# catch an UPCOMING match's date/time moving (see
# update_matrix_team_results_scores365 - it also corrects an unplayed
# fixture's kickoff, not just a played one's score) during a stretch with
# nothing recently finished - this is the catch-all that still checks in
# once a day even then. Persisted per matrix_key in fixtures.json's
# top-level "matrix_last_fetch" so it survives across runs.
MATRIX_DAILY_CHECK_INTERVAL = timedelta(days=1)


SCORES365_BRACKETS_URL = f"{SCORES365_BASE}/web/brackets/"
# 365Scores stageType for a knockout stage (1 = table, 2 = group stage).
SCORES365_STAGE_KNOCKOUT = 3


def fetch_scores365_bracket(cfg):
    """A MATRIX_TEAMS league's knockout bracket from 365Scores'
    brackets endpoint, in the {name, rounds: [{label, matches: [{seed1,
    team1, score1, seed2, team2, score2, date, venue, winner}]}]} shape
    matches.html's Playoffs tab reads (same as fetch_playoffs_bracket's).

    Each knockout stage is a round; each of its groups is one tie with
    two "participants" and its game(s). Groups come back in bracket order
    - groups 1 and 2 feed group 1 of the next stage, and so on - which is
    the pairing renderBracket() draws. A participant not known yet has
    no competitorId and shows as TBD. Scores are summed over a tie's
    finished games (one game per tie in Argentina, but two-legged ties
    would add up); a tie settled on penalties is stored as "1 (4)"-style
    text plus "winner" (1 or 2), since the plain numbers are level.
    Dates are the local calendar date (cfg's scores365_utc_offset), like
    the team's fixtures. Returns None if 365Scores' bracket is for a
    different season than configured."""
    playoffs_cfg = cfg["playoffs"]
    team_id, team_name = cfg.get("scores365_team_id"), cfg["team_name"]
    utc_offset = cfg.get("scores365_utc_offset", 0)
    url = (f"{SCORES365_BRACKETS_URL}?{SCORES365_COMMON_PARAMS}"
           f"&competitions={cfg['scores365_competition_id']}")
    data = fetch_scores365_json(url)
    brackets = data.get("brackets") or []
    season = playoffs_cfg.get("scores365_season_num")
    bracket = next((b for b in brackets if season is None or b.get("num") == season), None)
    if bracket is None:
        print(f"  !! playoffs: 365Scores has no season {season} bracket for "
              f"{cfg['team_name']}'s league (got {[b.get('num') for b in brackets]})",
              file=sys.stderr)
        return None

    def name_of(competitor_id, raw_name):
        if competitor_id is None:
            return None
        return team_name if competitor_id == team_id else canonicalize_team_name(raw_name)

    rounds = []
    for stage in bracket.get("stages", []):
        if stage.get("stageType") != SCORES365_STAGE_KNOCKOUT:
            continue
        matches = []
        for group in sorted(stage.get("groups", []), key=lambda g: g.get("num", 0)):
            parts = sorted(group.get("participants", []), key=lambda p: p.get("num", 0))[:2]
            parts += [{}] * (2 - len(parts))
            ids = [p.get("competitorId") for p in parts]
            totals, pens, played, last_game = [0, 0], [None, None], False, None
            games = sorted(group.get("games", []), key=lambda x: x.get("startTime") or "")
            for entry in games:
                g = entry.get("game") or {}
                last_game = entry
                if _scores365_final_score(g) is None:
                    continue
                played = True
                # The brackets endpoint omits "penaltyScore" - take it from
                # the game's own detail when the game went to penalties.
                if (re.search(r"penalt", g.get("statusText") or "", re.IGNORECASE)
                        and (g.get("homeCompetitor") or {}).get("penaltyScore") is None
                        and g.get("id") is not None):
                    g = fetch_scores365_game(g["id"]) or g
                for comp in (g.get("homeCompetitor") or {}, g.get("awayCompetitor") or {}):
                    if comp.get("id") in ids:
                        i = ids.index(comp.get("id"))
                        totals[i] += int(comp.get("score") or 0)
                        if comp.get("penaltyScore") is not None:
                            pens[i] = int(comp["penaltyScore"])
            score1 = score2 = winner = None
            if played:
                score1, score2 = totals
                if None not in pens:
                    winner = 1 if pens[0] > pens[1] else 2
                    score1, score2 = f"{totals[0]} ({pens[0]})", f"{totals[1]} ({pens[1]})"
            date = venue = None
            if last_game:
                try:
                    local_dt = datetime.fromisoformat(last_game.get("startTime", "")) + timedelta(hours=utc_offset)
                    date = local_dt.strftime("%Y-%m-%d")
                except ValueError:
                    pass
                venue = (last_game.get("venue") or {}).get("name")
            match = {
                "seed1": None, "team1": name_of(ids[0], parts[0].get("name")), "score1": score1,
                "seed2": None, "team2": name_of(ids[1], parts[1].get("name")), "score2": score2,
                "date": date, "venue": venue,
            }
            if winner:
                match["winner"] = winner
            matches.append(match)
        rounds.append({"label": stage.get("name") or f"Round {len(rounds) + 1}", "matches": matches})
    if not rounds:
        return None
    return {"name": playoffs_cfg["name"], "rounds": rounds}


def _bracket_standings_name(name, standings_names, aliases):
    """365Scores' spelling of a club ("Huracan", "Instituto AC Cordoba")
    -> the same club's name in the league's standings table ("Huracán",
    "Instituto"), so the bracket matches the rest of the app (logos, the
    Standings tab). Tries `aliases`, then an accent/case-insensitive exact
    match (ignoring a "(LP)"-style suffix), then the one standings name
    whose 4+ letter words all appear in it, then the one sharing any. Unmatched names are kept as-is."""
    if not name or not standings_names:
        return name
    if name in aliases:
        return aliases[name]

    def norm(n):
        n = unicodedata.normalize("NFKD", n).encode("ascii", "ignore").decode().lower()
        return re.sub(r"\s*\([^)]*\)", "", n).strip()

    def words(n):
        return {w for w in re.split(r"[^a-z]+", norm(n)) if len(w) >= 4}

    exact = [s for s in standings_names if norm(s) == norm(name)]
    if len(exact) == 1:
        return exact[0]
    # Every word of the standings name inside 365Scores' ("Instituto" in
    # "Instituto AC Cordoba") beats any shared word ("Cordoba" is in
    # "Central Córdoba (SdE)" too).
    contained = [s for s in standings_names if words(s) and words(s) <= words(name)]
    if len(contained) == 1:
        return contained[0]
    overlap = [s for s in standings_names if words(s) & words(name)]
    return overlap[0] if len(overlap) == 1 else name


def update_matrix_playoffs(data, matrix_key, cfg, now, force=False):
    """Refresh a MATRIX_TEAMS league's playoff bracket (cfg["playoffs"],
    see fetch_scores365_bracket) into data["playoffs"][league_key] for
    matches.html's Playoffs tab. Gated on the bracket itself rather than
    the team's own fixtures, so it keeps updating after the team is
    knocked out: fetched when none is stored, when a bracket game dated
    before today has no score yet, or once a day (catches the next
    round's pairings/dates). Once the last round has a score it stops."""
    if not cfg.get("playoffs"):
        return
    league_key = cfg["league_key"]
    stored = data["playoffs"].get(league_key)
    check_key = f"{matrix_key}:playoffs"

    def scored(g):
        return g.get("score1") is not None and g.get("score2") is not None

    if stored and not force:
        rounds = [r for r in stored.get("rounds", []) if r.get("matches")]
        if rounds and all(scored(g) for g in rounds[-1]["matches"]):
            return
        today = now.date().isoformat()
        overdue = any(g.get("date") and g["date"] < today and not scored(g)
                      for r in rounds for g in r["matches"])
        if not overdue and not matrix_daily_check_due(data, check_key, now):
            return

    try:
        bracket = fetch_scores365_bracket(cfg)
    except Exception as e:
        print(f"  !! playoffs failed for {cfg['team_name']}'s league: {e}", file=sys.stderr)
        return
    if bracket:
        standings_names = {row["team"] for group in (data["standings"].get(league_key) or {}).values()
                           for row in group.get("rows", []) if row.get("team")}
        aliases = cfg["playoffs"].get("team_aliases", {})
        for r in bracket["rounds"]:
            for g in r["matches"]:
                for side in ("team1", "team2"):
                    g[side] = _bracket_standings_name(g[side], standings_names, aliases)
        data["playoffs"][league_key] = bracket
        mark_matrix_fetched(data, check_key, now)
        print(f"  -> playoffs: {len(bracket['rounds'])} round(s) for {bracket['name']} (365Scores)")


def matrix_daily_check_due(data, matrix_key, now):
    last = data.get("matrix_last_fetch", {}).get(matrix_key)
    if not last:
        return True
    try:
        last_dt = datetime.fromisoformat(last)
    except ValueError:
        return True
    return (now - last_dt) >= MATRIX_DAILY_CHECK_INTERVAL


def mark_matrix_fetched(data, matrix_key, now):
    data.setdefault("matrix_last_fetch", {})[matrix_key] = now.isoformat()


def apply_matrix_live_state(cfg, team_matches, now):
    """Overlay the 365Scores live feed onto a "league_rules" tracked team's
    games, as apply_live_state() does for a LEAGUES entry."""
    if not any(match_maybe_live(m, now) for m in team_matches):
        return
    try:
        games = fetch_scores365_live_games([str(cfg["scores365_competition_id"])])
    except Exception as e:
        print(f"  !! live 365Scores fetch failed: {e}", file=sys.stderr)
        return
    ids = {m.get("source_id") for m in team_matches}
    live = [lm for lm in parse_scores365_matches(games, cfg["league_key"], include_live=True)
            if lm.get("source_id") in ids]
    report_live_state(*apply_live_state(team_matches, live, now=now))


def update_matrix_team_results(data, matrix_key, cfg, now, force=False, debug=False):
    """Fill in one team's results in fixtures.json's matches for its
    league from that league's Wikipedia results-matrix page (see the
    module-level comment above MATRIX_TEAMS for why this doesn't go
    through LEAGUES/fetch_and_parse like every other league). Mutates the
    matching entries in data["matches"] in place. `cfg` is the
    corresponding MATRIX_TEAMS[matrix_key] entry.

    Network is only touched when at least one of this team's already-
    listed matches is finished but still missing a score (see
    match_needs_score_check()/league_needs_fetch_for() - same gate every
    other league is checked against) - if nothing qualifies, this returns
    without fetching anything. --force always fetches and re-checks every
    match for this team (past or future), same as everywhere else in this
    script. debug=True prints every raw match_CODE_XXX/match_XXX_CODE cell
    found on the page, for diagnosing a mismatch between what's actually
    published and what fixtures.json expects.

    A scores365_competition_id entry (currently velez, torpedo) also
    fetches once a day regardless of the score gate above (see
    matrix_daily_check_due()/MATRIX_DAILY_CHECK_INTERVAL) - its
    update_matrix_team_results_scores365() also corrects an upcoming
    fixture's date/time, not just a played one's score, which the
    score-only gate would otherwise never catch during a long stretch
    with nothing recently finished."""
    team_name = cfg["team_name"]
    team_matches = [
        m for m in data.get("matches", [])
        if m.get("league") == cfg["league_key"]
        and team_name in (m.get("home") or "") + (m.get("away") or "")
    ]
    if not team_matches:
        return

    if "scores365_competition_id" in cfg:
        tbc_due = time_check_due(data, cfg["league_key"], team_matches, now)
        due = (force
               or tbc_due
               or league_needs_fetch_for(cfg["league_key"], team_matches, now)
               or (not cfg.get("league_rules") and matrix_daily_check_due(data, matrix_key, now)))
        if not due:
            print(f"Skipping {team_name} fixtures - none of its {len(team_matches)} stored "
                  f"matches are finished but still missing a score; reusing as-is "
                  f"(use --force to check anyway)")
            return False
        pending = [m for m in team_matches if match_needs_score_check(m, now)]
        if tbc_due:
            mark_matrix_fetched(data, f"tbc:{cfg['league_key']}", now)
        update_matrix_team_results_scores365(data, cfg, team_matches)
        if cfg.get("league_rules"):
            apply_matrix_live_state(cfg, team_matches, now)
        report_pending_score_updates(team_name, pending, team_matches)
        mark_matrix_fetched(data, matrix_key, now)
        return

    today = now.date()
    stale = [
        m for m in team_matches
        if m.get("date")
        and datetime.strptime(m["date"], "%Y-%m-%d").date() < today
        and _matrix_looks_unplayed(m.get("score"))
    ]
    if not stale and not force:
        print(f"Skipping {team_name} results - all {len(team_matches)} stored "
              f"matches with a past kickoff already have a score "
              f"(use --force to check anyway)")
        return False

    print(f"Fetching {cfg['wiki_page']} for {team_name} results "
          f"({len(stale)} past match(es) still missing a score) ...")
    try:
        wikitext = fetch_page_wikitext(cfg["wiki_page"])
        parsed = parse_matrix_team_results(
            wikitext, cfg["team_code"], team_name,
            interzonal_heading=cfg.get("interzonal_heading"), debug=debug)
    except Exception as e:
        print(f"  !! {team_name} results fetch failed: {e}", file=sys.stderr)
        return

    updated = 0
    for m in team_matches:
        for home_aliases, away_aliases, score in parsed:
            if score is None:
                continue
            if m.get("home") in home_aliases and m.get("away") in away_aliases:
                if m.get("score") != score:
                    m["score"] = score
                    updated += 1
                break
    print(f"  -> {team_name}: {updated} result(s) updated from the results matrix"
          f"{' / interzonal tables' if cfg.get('interzonal_heading') else ''}")


def fetch_scores365_matrix_team_matches(competition_id, team_id):
    """Every game 365Scores has for one team in one competition. Asked for
    by team ("competitors="), not by competition: a competition request
    only returns its current round or two, but a team request returns the
    team's whole remaining schedule ("fixtures") and its recent finished
    games ("results") - all 34 of Torpedo's 2026-27 games, confirmed
    2026-10-28. Both are fetched and merged by game id, then filtered to
    `competition_id` (a team request also returns its cup games)."""
    games_by_id = {}
    for endpoint in ("fixtures", "results"):
        url = (f"{SCORES365_GAMES_URL}{endpoint}/?{SCORES365_COMMON_PARAMS}"
               f"&competitors={team_id}")
        data = fetch_scores365_json(url)
        for g in data.get("games", []):
            games_by_id[g["id"]] = g
    return [g for g in games_by_id.values() if g.get("competitionId") == competition_id]


# Once locked in, a league fixture's date/time doesn't move further than
# this from whatever was last stored, so the closest 365Scores game to a
# stored fixture's (possibly stale) date is treated as that same
# real-world match - same idea as RESCHEDULE_WINDOW_DAYS elsewhere in
# this file, just wider: broadcaster-driven reschedules in Argentine
# football can land more than a couple of days off the originally
# announced date. See update_matrix_team_results_scores365().
SCORES365_MATRIX_MATCH_WINDOW_DAYS = 4
# See the placeholder note in update_matrix_team_results_scores365().
SCORES365_MATRIX_SCHEDULE_HORIZON_DAYS = 21


def update_matrix_team_results_scores365(data, cfg, team_matches):
    """365Scores update for a MATRIX_TEAMS entry (velez, torpedo): brings
    every stored game of the team in line with 365Scores - date, kickoff
    time and score - adds any game 365Scores lists that isn't stored yet,
    and drops a stored unplayed game 365Scores no longer lists (moved games
    keep their id, so this only removes cancelled ones).

    Each stored game is tied to its 365Scores game by "source_id" (the
    game id). A stored game without one yet - the hand-entered season -
    gets it the first time from the 365Scores game closest in date
    (within SCORES365_MATRIX_MATCH_WINDOW_DAYS), paired one-to-one and with
    the team on the same home/away side; names aren't compared since the
    two spell clubs differently. Games are compared on the LOCAL calendar
    date (via "scores365_utc_offset"): a late kickoff can fall after
    midnight UTC, a day later than fixtures.json's date for it. Games
    before "scores365_min_date" (the previous season or tournament, which
    365Scores can list under the same competition) are ignored."""
    team_name = cfg["team_name"]
    competition_id = cfg["scores365_competition_id"]
    team_id = cfg["scores365_team_id"]
    utc_offset = cfg.get("scores365_utc_offset", 0)
    min_date = cfg.get("scores365_min_date")
    print(f"Fetching 365Scores team {team_id} for {team_name} fixtures ...")
    try:
        games = fetch_scores365_matrix_team_matches(competition_id, team_id)
    except Exception as e:
        print(f"  !! {team_name} fixtures fetch failed: {e}", file=sys.stderr)
        return

    parsed_games = []
    for g in games:
        try:
            utc_dt = datetime.fromisoformat(g.get("startTime", ""))
        except ValueError:
            continue
        local_dt = utc_dt + timedelta(hours=utc_offset)
        if min_date and local_dt.strftime("%Y-%m-%d") < min_date:
            continue
        parsed_games.append((local_dt, g))
    if not parsed_games:
        print(f"  !! {team_name}: 365Scores returned no games - leaving stored fixtures as they are",
              file=sys.stderr)
        return

    def team_is_home(g):
        return (g.get("homeCompetitor") or {}).get("id") == team_id

    # Stored games already tied to a 365Scores game.
    by_source = {m["source_id"]: m for m in team_matches if m.get("source_id")}
    pairs, used_g = [], set()
    for gi, (local_dt, g) in enumerate(parsed_games):
        m = by_source.get(scores365_source_id(g))
        if m is not None:
            pairs.append((m, local_dt, g))
            used_g.add(gi)

    # The rest: closest date first, one-to-one, same home/away side.
    candidates = []
    for mi, m in enumerate(team_matches):
        if m.get("source_id") or not m.get("date"):
            continue
        try:
            stored_date = datetime.strptime(m["date"], "%Y-%m-%d").date()
        except ValueError:
            continue
        stored_home = team_name in (m.get("home") or "")
        for gi, (local_dt, g) in enumerate(parsed_games):
            if gi in used_g:
                continue
            days = abs((local_dt.date() - stored_date).days)
            if days <= SCORES365_MATRIX_MATCH_WINDOW_DAYS and team_is_home(g) == stored_home:
                candidates.append((days, mi, gi))
    used_m = set()
    for _days, mi, gi in sorted(candidates):
        if mi not in used_m and gi not in used_g:
            used_m.add(mi)
            used_g.add(gi)
            pairs.append((team_matches[mi], *parsed_games[gi]))

    # Still unpaired - moved further than the window (Volga v Torpedo:
    # stored 2026-11-24, 365Scores 2026-11-14): pair by opponent, same
    # side, when exactly one remaining game's opponent shares a word with
    # the stored one ("Volga Ulyanovsk" / "Volga Ulyanovsk", "Ural" / "Ural
    # Yekaterinburg").
    def words(name):
        return {w for w in re.split(r"[^\w]+", (name or "").lower()) if len(w) >= 4}

    def opponent(g):
        side = g.get("awayCompetitor") if team_is_home(g) else g.get("homeCompetitor")
        return (side or {}).get("name")

    for mi, m in enumerate(team_matches):
        if mi in used_m or m.get("source_id"):
            continue
        stored_home = team_name in (m.get("home") or "")
        stored_opp = words(m.get("away") if stored_home else m.get("home"))
        hits = [gi for gi, (_, g) in enumerate(parsed_games)
                if gi not in used_g and team_is_home(g) == stored_home and stored_opp & words(opponent(g))]
        if len(hits) == 1:
            used_m.add(mi)
            used_g.add(hits[0])
            pairs.append((m, *parsed_games[hits[0]]))

    # 365Scores fills in a round's games at a placeholder slot (Friday
    # 20:00 Moscow for every unscheduled Torpedo round) until the real
    # kickoff is set, so its date/time is only taken once a game is played
    # or within SCORES365_MATRIX_SCHEDULE_HORIZON_DAYS - the stored game is
    # linked either way, so it updates once it's that close.
    horizon = (datetime.now(timezone.utc) + timedelta(days=SCORES365_MATRIX_SCHEDULE_HORIZON_DAYS)
               + timedelta(hours=utc_offset)).strftime("%Y-%m-%d")

    updated_schedule = updated_score = linked = added = 0
    for m, local_dt, g in pairs:
        if not m.get("source_id"):
            m["source_id"] = scores365_source_id(g)
            linked += 1
        new_date, new_time = local_dt.strftime("%Y-%m-%d"), local_dt.strftime("%H:%M")
        settled = _scores365_final_score(g) is not None or new_date <= horizon or not m.get("date")
        if settled and (m.get("date") != new_date or m.get("time") != new_time):
            m["date"], m["time"], m["utc"] = new_date, new_time, g.get("startTime")
            updated_schedule += 1
        score = _scores365_final_score(g)
        pens = _scores365_pens(g)
        if score is not None and m.get("status") == "live":
            del m["status"]
            m.pop("period", None)
            m.pop("clock", None)
            m.pop("game_clock", None)
        if score is not None and (m.get("score") != score or m.get("pens") != pens):
            m["score"] = score
            if pens:
                m["pens"] = pens
            else:
                m.pop("pens", None)
            updated_score += 1

    # Listed by 365Scores but not stored: add it, the team under its stored
    # name and the opponent under canonicalize_team_name()'s.
    for gi, (local_dt, g) in enumerate(parsed_games):
        if gi in used_g:
            continue
        opponent = canonicalize_team_name(
            ((g.get("awayCompetitor") if team_is_home(g) else g.get("homeCompetitor")) or {}).get("name"))
        if not opponent:
            continue
        home, away = (team_name, opponent) if team_is_home(g) else (opponent, team_name)
        data["matches"].append({
            "league": cfg["league_key"], "home": home, "away": away,
            "score": _scores365_final_score(g),
            "date": local_dt.strftime("%Y-%m-%d"), "time": local_dt.strftime("%H:%M"),
            "utc": g.get("startTime"), "venue": None, "attendance": None,
            "source_id": scores365_source_id(g),
        })
        if _scores365_pens(g):
            data["matches"][-1]["pens"] = _scores365_pens(g)
        added += 1

    # Tied to a 365Scores game that's no longer listed, unplayed, and inside
    # the span 365Scores returned (so it isn't just past the end of a
    # shortened list): cancelled.
    listed = {scores365_source_id(g) for _, g in parsed_games}
    last_listed = max(local_dt for local_dt, _ in parsed_games).strftime("%Y-%m-%d")
    dropped = [m for m in team_matches
               if m.get("source_id") and m["source_id"] not in listed
               and m.get("score") is None and (m.get("date") or "") <= last_listed]
    if dropped:
        drop_ids = {id(m) for m in dropped}
        data["matches"] = [m for m in data["matches"] if id(m) not in drop_ids]
        for m in dropped:
            print(f"  -> {team_name}: dropped {m['home']} v {m['away']} ({m['date']}) - "
                  f"no longer listed by 365Scores")

    unlinked = [m for m in team_matches if not m.get("source_id") and m not in dropped]
    print(f"  -> {team_name}: {updated_schedule} date/time update(s), {updated_score} score "
          f"update(s), {linked} newly linked to 365Scores, {added} added, {len(dropped)} dropped"
          f"{f', {len(unlinked)} still unlinked' if unlinked else ''}")
    for m in unlinked:
        print(f"     unlinked: {m['home']} v {m['away']} ({m['date']}) - no 365Scores game "
              f"within {SCORES365_MATRIX_MATCH_WINDOW_DAYS} days", file=sys.stderr)


def _scores365_final_score(g):
    """"home-away" for a finished 365Scores game, else None (see
    parse_scores365_matches for the statusGroup / -1 rules)."""
    if g.get("statusGroup") != SCORES365_STATUS_FINISHED:
        return None
    hs = (g.get("homeCompetitor") or {}).get("score")
    as_ = (g.get("awayCompetitor") or {}).get("score")
    if hs is None or as_ is None or hs < 0 or as_ < 0:
        return None
    return f"{int(hs)}-{int(as_)}"


def _scores365_pens(g):
    """"home-away" penalty shootout score for a finished 365Scores game
    that was level and settled on penalties (each competitor's
    "penaltyScore" - e.g. Velez 2-2 Belgrano, 3-1 on pens, 2026-11-20),
    else None. Only taken when the match score itself is level: a hockey
    shootout's score already counts the deciding goal (see
    parse_scores365_matches), so it isn't shown again as "pens"."""
    if _scores365_final_score(g) is None:
        return None
    home, away = g.get("homeCompetitor") or {}, g.get("awayCompetitor") or {}
    hp, ap = home.get("penaltyScore"), away.get("penaltyScore")
    if hp is None or ap is None or home.get("score") != away.get("score"):
        return None
    return f"{int(hp)}-{int(ap)}"


def fetch_scores365_game(game_id):
    """One 365Scores game's full detail (the "game" object), or None if it
    can't be fetched. The brackets endpoint leaves out each competitor's
    "penaltyScore"; this detail has the shootout as its "Penalties" stage
    instead, copied onto the competitors as "penaltyScore" so the game
    reads like a games-list one."""
    try:
        data = fetch_scores365_json(f"{SCORES365_GAME_URL}?{SCORES365_COMMON_PARAMS}&gameId={game_id}")
    except Exception as e:
        print(f"  !! 365Scores game {game_id} fetch failed: {e}", file=sys.stderr)
        return None
    g = data.get("game")
    if not g:
        return None
    pen_stage = next((st for st in g.get("stages") or []
                      if (st.get("name") or "").lower() == "penalties"), None)
    if pen_stage:
        for side, key in (("homeCompetitor", "homeCompetitorScore"), ("awayCompetitor", "awayCompetitorScore")):
            comp = g.get(side)
            if comp is not None and comp.get("penaltyScore") is None and pen_stage.get(key) is not None:
                comp["penaltyScore"] = pen_stage[key]
    return g


_EXTRA_PAGE_PARSERS = {
    "ihj": parse_ihj_matches,
    "rugbyleaguebox": parse_rugbyleaguebox_matches,
    "rugbybox": parse_rugbybox_matches,
    "rugbybox2": parse_rugbybox2_matches,
    "rugbybox3": parse_rugbybox3_matches,
    "rugbybox_club": parse_rugbybox_club_matches,
    "basketballbox_club": parse_basketballbox_club_matches,
}


def fetch_and_parse(cfg, key, cached=None, now=None):
    """Dispatch to this league's main parser (_fetch_and_parse_main below),
    then append matches from any "extra_pages" entries - a supplementary
    Wikipedia page carrying results this league's main page doesn't itself
    stay in sync with (e.g. nrl-2026's finals series sub-article - see
    parse_rugbyleaguebox_matches). Each entry's matches get merged into the
    same stored fixtures the main page produces via the usual
    merge_league_matches()/_match_identity() machinery in run() - matching
    is by (sorted team-name pair, date), so an extra_pages parser must
    produce the same team-name spelling as the main page for its shared
    fixtures to update in place rather than show up as duplicates."""
    matches = _fetch_and_parse_main(cfg, key, cached=cached, now=now)
    for extra in cfg.get("extra_pages", []):
        parse_fn = _EXTRA_PAGE_PARSERS.get(extra["parser"])
        if parse_fn is None:
            raise ValueError(f"Unknown extra_pages parser {extra['parser']!r} for league '{key}'")
        wikitext = fetch_page_wikitext(extra["page"])
        matches.extend(parse_fn(wikitext, key, cfg))
    if cfg.get("attendance_page"):
        fill_match_details_from_page(matches, cfg, key)
    # Not every parser guards against placeholder slots itself (only the
    # wikitable/rugbybox2 ones do) - drop them here for all of them, so a
    # not-yet-decided slot never gets stored alongside the real fixture.
    return [m for m in matches
            if not is_placeholder_team_name(m.get("home"))
            and not is_placeholder_team_name(m.get("away"))]


def fill_match_details_from_page(matches, cfg, key):
    """Copy the details only Wikipedia carries onto matches that came from
    another source - currently per-match attendance, and a venue for a
    league whose source doesn't supply one (challenge-cup-2026: SofaScore
    returns no venue for its games, unlike the Champions Cup's). Pairs by
    home/away team plus a date within a day (SofaScore dates are UTC, the
    page's are local). name_map renames the page's teams to the main
    source's spelling."""
    att_cfg = cfg["attendance_page"]
    parse_fn = _EXTRA_PAGE_PARSERS[att_cfg["parser"]]
    name_map = att_cfg.get("name_map", {})
    page_matches = parse_fn(fetch_page_wikitext(att_cfg["page"]), key, cfg)
    by_teams = {}
    figures = 0
    for pm in page_matches:
        if not pm.get("date"):
            continue
        teams = (name_map.get(pm["home"], pm["home"]), name_map.get(pm["away"], pm["away"]))
        by_teams.setdefault(teams, []).append(pm)
        if pm.get("attendance"):
            figures += 1
    filled = venues = 0
    for m in matches:
        for pm in by_teams.get((m.get("home"), m.get("away")), []):
            days = _date_diff_days(m.get("date"), pm["date"])
            # Same day, or a day either side for a UTC-vs-venue-local date
            # rollover. Also accept a gap of about a year: a page box can
            # carry the wrong year (challenge-cup-2026's Bayonne v Zebre
            # pool game is written "16 January 2026" for a 2027 fixture).
            # The home/away pair has already been matched exactly, so this
            # can't pair two different fixtures.
            near = days is not None and (
                days <= 1 or abs(days - 365) <= 1 or abs(days - 366) <= 1)
            if near:
                if pm.get("attendance") and not att_cfg.get("venue_only"):
                    m["attendance"] = pm["attendance"]
                    filled += 1
                # A source with no venue at all would otherwise show a game
                # with no ground against it - on the card and in the
                # Attendance popup. Never overwrite one the source did give.
                if pm.get("venue") and not m.get("venue"):
                    m["venue"] = pm["venue"]
                    venues += 1
                break
    note = f"  -> attendance: {filled} of {figures} page figure(s) matched from {att_cfg['page']}"
    if venues:
        note += f" (+ {venues} venue(s) filled in)"
    print(note)


def _fetch_and_parse_main(cfg, key, cached=None, now=None):
    parser_type = cfg.get("parser", "vevent")
    pages = cfg.get("pages") or ([cfg["page"]] if "page" in cfg else [])

    if parser_type == "vevent":
        matches = []
        for page in pages:
            html = fetch_page_html(page)
            matches.extend(parse_matches(html, key, cfg))
        return matches

    if parser_type == "wikitable":
        matches = []
        for page in pages:
            html = fetch_page_html(page)
            matches.extend(parse_wikitable_matches(html, key, cfg))
        # AFLE/EFA-style pages write up playoff games as their own
        # {{Americanfootballbox}} templates under the "Play-offs" heading,
        # not as rows in the Results wikitable above - parse_wikitable_matches
        # (which only looks at <table> elements) never sees them. Read that
        # section directly so these games are scraped in their own right,
        # same as any other match, rather than only ever showing up via
        # fetch_playoffs_bracket()'s {{4TeamBracket}}-derived summary.
        playoffs_cfg = cfg.get("playoffs")
        if playoffs_cfg is not None:
            heading = playoffs_cfg.get("heading", "Play-offs")
            wikitext = fetch_page_wikitext(playoffs_cfg.get("page") or cfg["page"])
            _level, section = find_wikitext_section(wikitext, heading)
            if section is not None:
                matches.extend(parse_americanfootballbox_matches(section, key, cfg))
        return matches

    if parser_type == "bare_table":
        matches = []
        for page in pages:
            wikitext = fetch_page_wikitext(page)
            matches.extend(parse_bare_table_matches(wikitext, key, cfg))
        return matches

    if parser_type == "rugbybox":
        matches = []
        for page in pages:
            wikitext = fetch_page_wikitext(page)
            matches.extend(parse_rugbybox_matches(wikitext, key, cfg))
        return matches

    if parser_type == "rugbybox2":
        matches = []
        for page in pages:
            wikitext = fetch_page_wikitext(page)
            matches.extend(parse_rugbybox2_matches(wikitext, key, cfg))
        return matches

    if parser_type == "rugbybox3":
        matches = []
        for page in pages:
            wikitext = fetch_page_wikitext(page)
            matches.extend(parse_rugbybox3_matches(wikitext, key, cfg))
        return matches

    if parser_type == "fivb_template":
        wikitext = fetch_page_wikitext(pages[0])
        return parse_fivb_matches(wikitext, key, cfg)

    if parser_type == "basketballbox":
        matches = []
        for page in pages:
            wikitext = fetch_page_wikitext(page)
            matches.extend(parse_basketballbox_matches(wikitext, key, cfg))
        return matches

    if parser_type == "sofascore":
        events = fetch_sofascore_events(cfg["sofascore_tournament_id"], cfg["sofascore_season_id"])
        return parse_sofascore_matches(events, key, cfg)

    if parser_type == "scores365":
        games = fetch_scores365_games(
            cfg["scores365_competition_id"],
            season_num=cfg.get("scores365_season_num"),
            min_date=cfg.get("scores365_min_date"),
            max_date=cfg.get("scores365_max_date"),
        )
        return parse_scores365_matches(games, key)

    if parser_type == "cfl_schedule":
        # Unlike every other parser here, each CFL team has its own,
        # independent page - so unlike a single shared results page (which
        # always has to be fetched in full to check anything at all), a
        # team with no finished-but-scoreless home game genuinely doesn't
        # need to be re-fetched this run. This is the one place fetching
        # itself (not just parsing) can actually be skipped, cutting this
        # league from 9 fetches a run down to typically 1-3.
        home_games_by_team = {}
        for m in (cached or []):
            home_games_by_team.setdefault(m.get("home"), []).append(m)

        matches = []
        seen = set()
        skipped = 0
        for page, team_name in cfg["team_pages"].items():
            team_games = home_games_by_team.get(team_name, [])
            needs_fetch = league_needs_fetch_for(key, team_games, now) if now else True
            if team_games and not needs_fetch:
                # We've fetched this team before and none of their home
                # games are finished-but-scoreless - reuse what's stored
                # instead of re-fetching. (An empty team_games list means
                # we've never successfully parsed this team at all, e.g.
                # first run or a prior fetch failure - always fetch in
                # that case.)
                skipped += 1
                matches.extend(team_games)
                seen.update(_match_identity(m) for m in team_games)
                continue
            wikitext = fetch_page_wikitext(page)
            for m in parse_cfl_schedule(wikitext, key, cfg, team_name):
                # Safety net alongside the home-row-only filter in
                # parse_cfl_schedule, in case a page ever double-lists a
                # game - and for the neutral-site Grey Cup, which both
                # finalists' pages list as their own (order-insensitive).
                sig = _match_identity(m)
                if sig in seen:
                    continue
                seen.add(sig)
                matches.append(m)
        if skipped:
            print(f"  -> CFL: skipped re-fetching {skipped}/{len(cfg['team_pages'])} "
                  f"team pages (no finished-but-scoreless home game, reused stored data)")
        return matches

    raise ValueError(f"Unknown parser type '{parser_type}' for league '{key}'")


def normalize_stored_team_names(data):
    """One-time cleanup, run every time regardless of which leagues get
    fetched this run: strip any footnote marker (see
    strip_team_note_markers) off home/away names already sitting in
    fixtures.json from before this stripping existed in the parsers.
    Without this, a club whose name was stored with a marker on some
    already-scraped matches (e.g. "Warrington Wolves [a]") would keep
    reading as a second, separate team from its own un-marked matches
    forever, since those matches are already scored and would otherwise
    never get re-parsed (see league_needs_fetch()). Purely a string
    cleanup - doesn't
    touch scores/dates/venues, and running it on already-clean names is a
    no-op, so this is safe (and cheap - no network) to run unconditionally
    every run.

    Also applies TEAM_NAME_ALIASES (canonicalize_team_name) to every stored
    name - matches, attendance tables, standings and playoff brackets - so
    an alias added later renames what's already stored, not just what's
    parsed from then on. dedupe_renamed_matches() then merges any match
    that a rename turned into a copy of another."""
    renamed = 0

    def fix(holder, key):
        nonlocal renamed
        name = holder.get(key)
        if name:
            cleaned = canonicalize_team_name(strip_team_note_markers(name))
            if cleaned != name:
                holder[key] = cleaned
                renamed += 1

    for m in data.get("matches", []):
        fix(m, "home")
        fix(m, "away")
    for rows in data.get("attendance_tables", {}).values():
        for row in rows:
            fix(row, "team")
    for groups in data.get("standings", {}).values():
        for group_data in groups.values():
            for row in group_data if isinstance(group_data, list) else group_data.get("rows", []):
                fix(row, "team")
    for bracket in data.get("playoffs", {}).values():
        for round_ in bracket.get("rounds", []):
            for game in round_.get("matches", []):
                fix(game, "team1")
                fix(game, "team2")
    if renamed:
        print(f"Normalized {renamed} stored team name(s) (footnote markers, TEAM_NAME_ALIASES)")


def dedupe_renamed_matches(data):
    """Merge stored matches that share a league and _match_identity() (team
    pair + date) - copies of one game stored under two spellings of a team,
    which normalize_stored_team_names() has just made identical. Keeps the
    scored copy (else the more complete one, see _more_complete_match) and
    fills any field it's missing from the other. Cheap and a no-op without
    duplicates, so safe to run every run."""
    kept = {}
    order = []
    for m in data.get("matches", []):
        key = (m.get("league"), _match_identity(m))
        prev = kept.get(key)
        if prev is None:
            kept[key] = m
            order.append(key)
            continue
        if (m.get("score") is None) != (prev.get("score") is None):
            best = m if m.get("score") is not None else prev
        else:
            best = _more_complete_match(prev, m)
        other = prev if best is m else m
        for field, value in other.items():
            if best.get(field) is None and value is not None:
                best[field] = value
        kept[key] = best
    removed = len(data.get("matches", [])) - len(order)
    if removed:
        data["matches"] = [kept[k] for k in order]
        print(f"Merged {removed} duplicate match(es) stored under two spellings of a team")


def prune_placeholder_matches(data):
    """One-time cleanup, run every time regardless of which leagues get
    fetched this run: drop
    any already-stored match whose home or away is a placeholder value
    (see PLACEHOLDER_TEAM_NAMES) - a not-yet-determined playoff slot
    scraped before its parser started skipping those rows (see the guards
    in parse_wikitable_matches/parse_rugbybox2_matches). A placeholder row
    is never a real fixture worth keeping: either the real matchup has
    since been parsed under its own (different) identity - in which case
    this is a pure duplicate ghost - or it genuinely still isn't known, in
    which case there's nothing useful being displayed anyway. Cheap (no
    network) and safe to run unconditionally every run."""
    matches = data.get("matches", [])
    kept = [m for m in matches
            if not is_placeholder_team_name(m.get("home")) and not is_placeholder_team_name(m.get("away"))]
    removed = len(matches) - len(kept)
    if removed:
        data["matches"] = kept
        print(f"Removed {removed} stale placeholder match(es) (\"TBD\"/\"TBC\" team)")


def prune_stale_rescheduled_matches(data):
    """One-time cleanup, run every time regardless of which leagues get
    fetched this run: collapse
    duplicate stored matches created before merge_league_matches() learned
    to recognize a rescheduled fixture (see RESCHEDULE_WINDOW_DAYS there) -
    e.g. an NRL finals game first stored as 2026-09-13 with no kick-off
    time (the exact day wasn't locked in yet) and again as 2026-09-12 once
    it was, since matches used to be keyed purely by (teams, date) and a
    date change read as a brand new fixture.

    For each league + *directed* team pair (same home, same away - not
    just the same two teams), groups its unplayed (no score) stored
    matches and collapses any that fall within RESCHEDULE_WINDOW_DAYS of
    each other into a single entry - keeping whichever carries more
    confirmed detail (see _more_complete_match). Matches more than that
    far apart are left alone (e.g. a double round-robin's separate home/
    away legs). Keying on the directed pair (rather than the unordered
    team pair _match_identity() uses) matters here specifically: a
    home-and-home rematch just days apart (e.g. CFL's Labour Day Classic
    and its return leg the following week) is two genuinely different
    fixtures with home/away swapped, not one fixture whose date moved -
    collapsing those would silently delete a real, distinct match. Cheap
    (no network) and safe to run unconditionally every run - a league
    with no such duplicates is a no-op."""
    groups = {}
    for m in data.get("matches", []):
        if m.get("score") is not None or not m.get("date"):
            continue
        # A full-season source gives every game its exact date, so there's
        # nothing to guess - and a genuine back-to-back at the same venue
        # (Liiga: Vaasan Sport vs SaiPa on 2026-10-23 AND 2026-10-24)
        # would otherwise be collapsed into one game.
        if is_full_season(LEAGUES.get(m.get("league")) or {}):
            continue
        key = (m.get("league"), m.get("home"), m.get("away"))
        groups.setdefault(key, []).append(m)

    to_drop = set()
    for group in groups.values():
        if len(group) < 2:
            continue
        group.sort(key=lambda m: m["date"])
        kept = group[0]
        for m in group[1:]:
            days = _date_diff_days(kept["date"], m["date"])
            if days is not None and days <= RESCHEDULE_WINDOW_DAYS:
                best = _more_complete_match(kept, m)
                to_drop.add(id(m if best is kept else kept))
                kept = best
            else:
                kept = m

    if to_drop:
        before = len(data["matches"])
        data["matches"] = [m for m in data["matches"] if id(m) not in to_drop]
        print(f"Removed {before - len(data['matches'])} stale rescheduled-fixture "
              f"duplicate(s)")


def run(league_keys, force=False, debug_matrix=None, matrix_keys=None):
    # Tracked teams' league keys aren't LEAGUES entries - set them aside for
    # the MATRIX_TEAMS loop, so the LEAGUES code below never sees them.
    team_leagues = {k for k in league_keys if k not in LEAGUES}
    league_keys = [k for k in league_keys if k in LEAGUES]
    data = load_existing()
    data["matches"] = drop_manual_removed_matches(data.get("matches", []))
    apply_manual_match_status(data["matches"])
    data.setdefault("leagues", {})
    # Keep each stored league's name/completed flag in step with LEAGUES -
    # a league marked "completed" is never fetched again by default, so
    # otherwise its stored entry would never learn it's been retired.
    for k, entry in data["leagues"].items():
        if k in LEAGUES:
            entry["name"] = LEAGUES[k]["name"]
            entry["completed"] = LEAGUES[k].get("completed", False)
    data.setdefault("standings", {})
    data.setdefault("attendance_tables", {})
    data.setdefault("playoffs", {})
    now = datetime.now(timezone.utc)
    normalize_stored_team_names(data)
    dedupe_renamed_matches(data)
    prune_placeholder_matches(data)
    prune_stale_rescheduled_matches(data)

    existing_by_league = {}
    for m in data.get("matches", []):
        existing_by_league.setdefault(m["league"], []).append(m)

    # Live scores. Neither source's season feed ever returns an in-progress
    # game (see fetch_live_matches), so one pass over the live endpoints
    # per run supplies the running scores overlaid below. Skipped entirely
    # when no stored match could be under way (and none is still flagged
    # live from an earlier run) - the common case, and it keeps those four
    # extra requests off every quiet run.
    live_keys = set(league_keys)
    needs_live = any(
        m.get("league") in live_keys and match_maybe_live(m, now)
        for m in data.get("matches", []))
    live_by_league = fetch_live_matches(league_keys) if needs_live else {}

    # Matches for leagues being processed this run get re-added below -
    # either freshly merged, or (if skipped) carried forward unchanged -
    # so nothing is dropped here. Leagues NOT in league_keys are untouched.
    data["matches"] = [m for m in data.get("matches", []) if m["league"] not in league_keys]

    for key in league_keys:
        cfg = LEAGUES[key]
        cached = existing_by_league.get(key, [])

        # Nothing-to-check check, straight from fixtures.json (this
        # script's own prior output - the only place with per-match dates
        # AND scores for every league). If we've successfully fetched this
        # league before (cached is non-empty) and none of its stored
        # matches are finished-but-scoreless (see league_needs_fetch()/
        # match_needs_score_check() - "finished" means kickoff was more
        # than MATCH_COMPLETION_BUFFER ago), there's nothing this source
        # could tell us that we don't already have - skip the fetch (and
        # standings fetch) entirely and just keep what's stored. Note this
        # is genuinely different from "nothing's due soon by date": a
        # league can have several fixtures kicking off in the next hour
        # and still be skipped here (none finished yet, nothing new to
        # find), while a league with no upcoming fixtures for weeks still
        # gets fetched if some past match is stuck without a score. An
        # empty `cached` means we've never successfully fetched this
        # league (first run, or every prior attempt failed) - always
        # fetch in that case. --force bypasses this, for an occasional
        # full run to catch a newly-published fixture or postponement
        # this check can't see (it only knows about matches already on
        # record).
        tbc_due = time_check_due(data, key, cached, now)
        if (not force and cached and not tbc_due and not league_needs_fetch_for(key, cached, now)
                and not svns_leg_in_progress(cfg, now)):
            # Nothing finished since the last fetch, so the standings,
            # attendance table and bracket can't have changed either - skip
            # them too and make no requests at all. The one exception is a
            # league with no standings stored yet (a mismatched heading on
            # its first run - nrl-2026/super-league-2026/efa-2026/cfl-2026
            # all hit this once): keep retrying those until they land,
            # rather than leaving them blank until the next finished match.
            print(f"Skipping {cfg['name']} - none of its {len(cached)} stored "
                  f"matches are in progress, finished but missing a score; reusing fixtures, "
                  f"standings and bracket as-is (use --force to check anyway)")
            # The season feed has nothing new for us, but the live feeds
            # might: a game that kicked off early or late, or is running
            # long, still has to update without waiting for a finished
            # result. These requests were already made above - applying
            # them here touches no network at all.
            report_live_state(*apply_live_state(
                cached, live_by_league.get(key, []),
                previous_live=[m for m in cached if m.get("status") == "live"],
                now=now))
            data["matches"].extend(cached)
            data["leagues"].setdefault(
                key, {"name": cfg["name"], "sport": cfg["sport"], "completed": cfg.get("completed", False)})
            if cfg.get("standings") and not data["standings"].get(key):
                try:
                    standings = fetch_standings(cfg, key)
                    if standings:
                        data["standings"][key] = standings
                        print(f"  -> standings: {len(standings)} table(s) for {cfg['name']} (none stored before)")
                except Exception as e:
                    print(f"  !! standings failed: {e}", file=sys.stderr)
            if cfg.get("svns"):
                # Built from stored matches - re-run so a rules/config
                # change lands without waiting for a new result. The
                # series table (Wikipedia) is re-read only while a
                # finished leg's points column is still blank.
                try:
                    update_svns_standings(data, key, cfg, now,
                                          fetch_series=svns_series_stale(data, key, cfg, now))
                except Exception as e:
                    print(f"  !! SVNS standings failed: {e}", file=sys.stderr)
            continue

        if "team_pages" in cfg:
            source_desc = f"{len(cfg['team_pages'])} team pages"
        elif "scores365_competition_id" in cfg:
            source_desc = f"365Scores competition {cfg['scores365_competition_id']}"
        elif "sofascore_tournament_id" in cfg:
            source_desc = f"SofaScore tournament {cfg['sofascore_tournament_id']}"
        else:
            pages = cfg.get("pages") or ([cfg["page"]] if "page" in cfg else [])
            source_desc = ", ".join(pages)
        print(f"Fetching {cfg['name']} ({source_desc}) ...")
        if tbc_due:
            mark_matrix_fetched(data, f"tbc:{key}", now)
        # Matches worth calling out by name once this fetch is done - see
        # report_pending_score_updates(). Captured from `cached` (i.e.
        # before this fetch) since that's the whole reason a fetch not
        # forced by an empty cache/--force happened at all. Live matches
        # are left out: they're reported by the "-> live:" line instead,
        # and their provisional score isn't what this report is about.
        pending = [m for m in cached
                   if m.get("status") != "live" and match_needs_score_check(m, now)]
        try:
            # now=None tells per-page skip logic (CFL's team pages) to
            # fetch everything, so --force really re-checks the whole league.
            fresh_matches = fetch_and_parse(cfg, key, cached=cached, now=None if force else now)
            if not fresh_matches:
                print("  !! no matches parsed - the page's match-box markup may differ, "
                      "check LEAGUES config / page name", file=sys.stderr)

            fresh_by_ident = {_match_identity(m): m for m in fresh_matches}
            stored_idents = {_match_identity(m) for m in cached}
            refreshed = sum(1 for ident in fresh_by_ident if ident in stored_idents)
            added = sum(1 for ident in fresh_by_ident if ident not in stored_idents)

            full_season = is_full_season(cfg)
            relink_changed_source(cached, fresh_matches)
            keep_stored_venues(cached, fresh_matches)
            merged = merge_league_matches(cached, fresh_matches, detect_reschedules=not full_season)
            if full_season and fresh_matches:
                # This source returns the WHOLE season every fetch, so an
                # unplayed stored match it no longer lists has been
                # rescheduled (and reappears under its new date) or pulled
                # from the schedule - keeping it leaves a ghost behind
                # (EuroLeague: Milano "hosting" both Barca and Bayern on
                # 2026-12-10 after SofaScore moved one to 2026-10-22).
                # Played matches are always kept.
                merged = [m for m in merged
                          if m.get("score") is not None or _match_identity(m) in fresh_by_ident]
            print(f"  -> parsed {len(fresh_matches)} matches on the page: "
                  f"{refreshed} refreshed, {added} newly added, "
                  f"{len(merged)} total now stored (was {len(cached)})")
            live_updated, live_awaiting = apply_live_state(
                merged, live_by_league.get(key, []),
                previous_live=[m for m in cached if m.get("status") == "live"],
                now=now)
            report_live_state(live_updated, live_awaiting)
            report_pending_score_updates(cfg["name"], pending, merged)

            data["matches"].extend(merged)
            data["leagues"][key] = {"name": cfg["name"], "sport": cfg["sport"], "completed": cfg.get("completed", False)}
        except Exception as e:
            print(f"  !! failed: {e}", file=sys.stderr)
            # Keep whatever was already stored rather than losing the
            # league's fixtures for this run. data["leagues"][key] already
            # holds the prior entry (if any) from load_existing(), since
            # it's only ever overwritten on a successful parse above.
            data["matches"].extend(cached)

        try:
            standings = fetch_standings(cfg, key)
            if standings:
                data["standings"][key] = standings
                group_count = len(standings)
                print(f"  -> standings: {group_count} table(s) for {cfg['name']}")
            # An empty/failed standings fetch leaves data["standings"][key]
            # exactly as loaded, rather than wiping previously-known
            # standings just because this particular run didn't refresh them.
        except Exception as e:
            print(f"  !! standings failed: {e}", file=sys.stderr)

        if cfg.get("svns"):
            try:
                update_svns_standings(data, key, cfg, now)
            except Exception as e:
                print(f"  !! SVNS standings failed: {e}", file=sys.stderr)

        try:
            attendance_rows = fetch_attendance_table(cfg, key)
            if attendance_rows:
                data["attendance_tables"][key] = attendance_rows
                print(f"  -> attendance table: {len(attendance_rows)} club row(s) for {cfg['name']}")
        except Exception as e:
            print(f"  !! attendance table failed: {e}", file=sys.stderr)

        try:
            bracket = fetch_playoffs_bracket(cfg, key)
            if bracket:
                data["playoffs"][key] = bracket
                sync_playoff_scores_into_matches(data["matches"], key, bracket)
                print(f"  -> playoffs: {len(bracket['rounds'])} round(s) for {cfg['name']}")
                inserted = insert_playoff_matches(data["matches"], key, cfg, bracket)
                if inserted:
                    print(f"  -> playoffs: added {inserted} bracket game(s) not on the team pages yet")
        except Exception as e:
            print(f"  !! playoffs failed: {e}", file=sys.stderr)

    # Not gated behind `key in league_keys` like the LEAGUES loop above -
    # none of MATRIX_TEAMS' league keys are LEAGUES entries (see the
    # comment above MATRIX_TEAMS), so each of these always runs and
    # decides for itself, from fixtures.json's own stored data, whether
    # there's anything worth checking on Wikipedia this time.
    debug_matrix = debug_matrix or set()
    for matrix_key in (matrix_keys if matrix_keys is not None else list(MATRIX_TEAMS)):
        cfg = MATRIX_TEAMS[matrix_key]
        entry = data["leagues"].get(cfg["league_key"])
        if entry is not None:
            entry["completed"] = cfg.get("completed", False)
        if cfg.get("completed") and matrix_keys is None:
            continue
        if cfg.get("league_rules") and matrix_keys is None and cfg["league_key"] not in team_leagues:
            continue
        checked = None
        try:
            checked = update_matrix_team_results(
                data, matrix_key, cfg, now, force=force, debug=(matrix_key in debug_matrix))
        except Exception as e:
            print(f"  !! {cfg['team_name']} results update failed: {e}", file=sys.stderr)
        # Same rule as the LEAGUES skip path: nothing re-checked (False =
        # skipped) means the table can't have moved, so no request -
        # unless there's no table stored yet.
        if checked is not False or not data["standings"].get(cfg["league_key"]):
            update_matrix_league_standings(data, cfg)
        update_matrix_playoffs(data, matrix_key, cfg, now, force=force)

    try:
        fill_scores365_venues(data["matches"], now)
    except Exception as e:
        print(f"  !! 365Scores venues failed: {e}", file=sys.stderr)
    try:
        fill_team_venues(data["matches"])
    except Exception as e:
        print(f"  !! team venues failed: {e}", file=sys.stderr)
    data["matches"] = drop_manual_removed_matches(data["matches"])
    apply_manual_match_status(data["matches"])
    clean_stored_standings(data)
    data["matches"].sort(key=lambda m: (m["date"] or "9999-99-99", m["time"] or "99:99"))
    save(data)
    print(f"Wrote {len(data['matches'])} total matches to {OUTPUT_FILE}")


def main():
    parser = argparse.ArgumentParser(description="Fetch sports fixtures from Wikipedia.")
    parser.add_argument("leagues", nargs="*", help="league keys to fetch (default: all)")
    parser.add_argument("--list", action="store_true", help="list configured leagues and exit")
    parser.add_argument(
        "--force", action="store_true",
        help="check every league even if none of its stored matches are finished but "
             "still missing a score (by default those leagues are skipped entirely - "
             "use this occasionally to catch newly-published fixtures or postponements)",
    )
    parser.add_argument(
        "--debug-matrix", nargs="*", choices=list(MATRIX_TEAMS), default=[], metavar="TEAM",
        help="print every raw match_CODE_XXX/match_XXX_CODE cell found on the named "
             "MATRIX_TEAMS entry's results page (velez, torpedo, ...) and how it was "
             "interpreted, for diagnosing a mismatch between what's actually published "
             "and what fixtures.json expects; give no names to debug all of them",
    )
    parser.add_argument(
        "--matrix-only", choices=list(MATRIX_TEAMS), metavar="TEAM",
        help="skip every LEAGUES fetch entirely and only run the named MATRIX_TEAMS "
             "entry's results check - its league isn't a LEAGUES entry (see the comment "
             "above MATRIX_TEAMS), so it can't be named as a normal league argument; "
             "this is the fast way to check/debug just it without also fetching every "
             "other league",
    )
    parser.add_argument(
        "--debug-velez", action="store_true",
        help="alias for --debug-matrix velez (kept for backwards compatibility)",
    )
    parser.add_argument(
        "--velez-only", action="store_true",
        help="alias for --matrix-only velez (kept for backwards compatibility)",
    )
    parser.add_argument(
        "--debug-torpedo", action="store_true",
        help="alias for --debug-matrix torpedo",
    )
    parser.add_argument(
        "--torpedo-only", action="store_true",
        help="alias for --matrix-only torpedo",
    )

    args = parser.parse_args()

    if args.list:
        for key, cfg in LEAGUES.items():
            print(f"  {key:20s} {cfg['name']}")
        return

    debug_matrix = set(args.debug_matrix)
    if args.debug_velez:
        debug_matrix.add("velez")
    if args.debug_torpedo:
        debug_matrix.add("torpedo")

    matrix_only = args.matrix_only
    if args.velez_only:
        matrix_only = "velez"
    if args.torpedo_only:
        matrix_only = "torpedo"

    if matrix_only:
        run([], force=args.force, debug_matrix=debug_matrix, matrix_keys=[matrix_only])
        return

    # Default (no leagues named) skips anything marked "completed" - those
    # tournaments are over and their stored data (matches + standings) is
    # left untouched rather than re-fetched every run. Naming a completed
    # league explicitly still works, for a manual one-off re-check.
    team_leagues = [c["league_key"] for c in MATRIX_TEAMS.values()
                    if c.get("league_rules") and not c.get("completed")]
    keys = args.leagues or [k for k, cfg in LEAGUES.items() if not cfg.get("completed")] + team_leagues
    unknown = [k for k in keys if k not in LEAGUES and k not in team_leagues]
    if unknown:
        print(f"Unknown league key(s): {', '.join(unknown)}", file=sys.stderr)
        print("Use --list to see configured leagues.", file=sys.stderr)
        sys.exit(1)

    run(keys, force=args.force, debug_matrix=debug_matrix)


if __name__ == "__main__":
    main()