#!/usr/bin/env python3
"""Assemble FINDINGS_PHASE5_GENERAL_M.json from the verified artefacts.

Every number is read back from ``verification.log`` (the byte-for-byte stdout of
``verify_phase5_general_m.py``) or from a recorded search log, so the findings
file cannot drift from the certificates it describes.  Tier B (exact
arithmetic) and Numerical entries stay in separate sections; nothing is
promoted between tiers.

``verification.log`` is parsed in three strict layers.  Layer 1 is the log
layout: every non-empty line must belong to it (header, one record per manifest
certificate, the group-summary marker, the group summaries, the result line),
the certificate count must equal ``certs/manifest.json`` and the last line must
read ``RESULT: PASS``.  Layer 2 is the schema of the individual rows: every
certificate record and every group row must carry the exact key set its kind
defines, every count and every residual field must be a genuine JSON integer
(``bool``, ``float``, ``Decimal`` and ``str`` are refused), every residual field
must be 0, and the per-record counts must sum to the certificate totals.  Layer
3 is the arithmetic: the group rows are recomputed from the certificate rows
(including the Pólya closure and the left-corner family tables, which are
rebuilt from the records themselves), and the itemised totals of the
``group = all`` row are recomputed from the same certificate rows.  A log line
carrying ``1e-999`` therefore fails on its type instead of underflowing to 0.0
on the way in: float literals are parsed as ``decimal.Decimal``, non-finite
constants and duplicated keys are refused outright.

Layer 4 ties the log back to the certificate files themselves.  The metadata of
every certificate record is read with the verifier's own ``load_exact_json`` --
only metadata, the Gram data is never replayed here -- and the record count,
the record order and the tuple ``(side, m, n, b, lam, j, k, L, low, variant,
gram_blocks)`` of every record must agree with ``certs/<file>``.  The covered
half-interval of a spectrum record is derived from ``(side, L)`` exactly as the
verifier derives it -- ``[0, 1/L]`` on the L side, ``[1 - 1/L, 1]`` on the R
side for a strictly positive rational ``L`` -- and the logged ``covers`` must
equal it; ``gram_blocks``, ``nodes``, ``positive_pivots`` and
``word_evaluations`` are recomputed from the record metadata.  A closed half
interval is accepted only when every record of the group sits at ``L = 2`` with
the matching half-interval ``[0, 1/2]`` or ``[1/2, 1]`` and one common
``(b, lam)`` family certifies every required top shift ``j = 2 .. n + 2b``, each
shift counted on its own ``j`` (a multiplier record without ``j`` is refused
instead of being re-indexed by ``k``).  ``min_pivot`` must be a strictly
positive rational -- as a rational string or as the exact
``{decimal, numerator_digits, denominator_digits}`` triple -- and the quartic
rows must name orders 17..36 exactly once each, with
``transform_row_rank_total + bridge_blocks == positive_pivots``.

The verifier's process exit status is not observable from its log, so the
report does not claim to have measured it: the default states that the status
was inferred from the ``RESULT: PASS`` line, and ``--verifier-exit-code``
supplies the observed status when the verifier was run in the same process
tree.

Layer 5 closes the remaining gap between this report and the verifier: every
non-Gram metadata gate of ``verify_phase5_general_m.py`` is replayed here on
the certificate files themselves, using the verifier's own functions rather
than a hand-copied restatement of them.  The pinned manifest set, the on-disk
scan of ``certs/``, ``preflight()``, ``canonical_terms()`` (the Pólya
expansion, rebuilt from ``(j, b, lam)`` and required to reach the shift degree
``k``), ``quartic_block_specs()``/``quartic_target()``/``bridge_families()``
(block count, per-block transform width, bridge pivots, target monomial count)
and the pinned tables ``CLOSED_SPECTRA``, ``INTERVAL_SHIFTS``,
``EXTENSION_SINGLE_SHIFT_COVERAGE``,
``EXTENSION_MULTIPLIER_COMBINATION_COVERAGE``, ``EXTENSION_RECORDS``,
``LEFT_CORNER_FAMILIES`` and ``ACCEPTANCE`` are all enforced directly.  The two
extension tables are deliberately separate: only a record whose canonical target
is the single term ``[k, 0, 1]`` states ``W_k >= 0``, and a multi-term record
states a Pólya multiplier combination such as ``W_4 + t W_2 >= 0``, so the
report never quotes standalone left-corner coverage for ``k >= 4``.  Every
integer read from a
certificate file is type-strict -- ``True == 1`` and ``False == 0`` do not
survive, so a boolean cannot stand in for an exponent, a level or a count.  The
companion search logs that feed this report (``corner_watch_results.json``,
``continuum_c4_results.json``, ``left_corner_adoption.json``) are read as
strict JSON and their internal arithmetic is checked; the corner-watch verdict
and the endpoint wording are generated from those validated counts, so a
missing, truncated or sign-flipped search log aborts the run instead of
producing a "no counterexample" sentence over unread evidence.  The 692 exact
rational corner-watch evaluations are not taken on trust either: every one of
them is recomputed here from the recorded ``(x1, x2, L_entries)`` in exact
rational arithmetic and must be strictly positive, carry the recorded sign and
digit counts, and -- where the report quotes it -- equal the recorded
``exact_value`` string.

Order matters: this file is written first, then ``SHA256SUMS.json`` is produced
over the whole directory *including* this file, so the checksum index covers
100% of the tree except itself.

Usage:  python3 -B solvers/make_findings.py [--verifier-exit-code N]
"""
import argparse
import hashlib
import json
import math
import os
import re
import sys
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOG = ROOT / 'verification.log'
CERTS = ROOT / 'certs'
MANIFEST = CERTS / 'manifest.json'
OUT = ROOT / 'FINDINGS_PHASE5_GENERAL_M.json'
SUMS = ROOT / 'SHA256SUMS.json'

# The interval rule, the pinned fixed-grid key set and the exact-JSON intake are
# taken from the verifier itself rather than restated: a report that validated
# the log against a second, hand-copied version of those rules could drift from
# the script whose output it describes.  Importing the verifier runs no
# verification and writes no bytecode.
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
import verify_phase5_general_m as verifier                        # noqa: E402

QUARTIC_ORDERS = tuple(verifier.QUARTIC_ORDERS)
FIXED_GRID_KEYS = sorted(verifier.FIXED_GRID_KEYS)
MIN_PIVOT_KEYS = frozenset({'decimal', 'denominator_digits',
                            'numerator_digits'})
MIN_PIVOT_STRING_LIMIT = 240

# The exact certificate set the verifier demands, built from its own order list
# so the two cannot drift apart.
REQUIRED_CERTIFICATES = tuple(sorted(
    ['quartic_all_dim/q%d.json' % order for order in QUARTIC_ORDERS]
    + ['three_level_e66/L.json', 'three_level_e66/R.json',
       'three_level_e65/L.json', 'three_level_e65/R.json',
       'extensions/e65_n7_R.json', 'extensions/e65_n8_R.json',
       'extensions/e65_left_corner_n7.json',
       'extensions/e65_left_corner_n8.json',
       'extensions/fixed_grids.json']))

# The WP-5A4 corner watch: one block of rechecked endpoints per extension group.
WATCH_GROUPS = tuple(sorted({n for (_m, n) in verifier.INTERVAL_SHIFTS
                             if (_m, n) not in verifier.CLOSED_SPECTRA}))
WATCH_ENDPOINTS_PER_GROUP = 8

HEADER = re.compile(r'^phase5_general_m exact Tier B replay: (\d+) certificates$')
SUMMARY_MARKER = '--- group summaries ---'
RESULT_PASS = 'RESULT: PASS'

# Exact key sets of the three certificate kinds (log lines 2..30).
SPECTRUM_CERT_KEYS = frozenset({'file', 'kind', 'm', 'n', 'records', 'side',
                                'totals'})
SPECTRUM_RECORD_KEYS = frozenset({'L', 'b', 'covers', 'gram_blocks', 'j', 'k',
                                  'lam', 'low', 'min_pivot', 'nodes',
                                  'polynomial_residual_terms', 'positive_pivots',
                                  'side', 'variant', 'word_evaluations'})
SPECTRUM_TOTAL_KEYS = frozenset({'gram_blocks', 'k', 'positive_pivots',
                                 'word_evaluations'})
FIXED_CERT_KEYS = frozenset({'file', 'kind', 'records', 'totals'})
FIXED_RECORD_KEYS = frozenset({'A', 'grid', 'levels', 'm', 'min_pivot',
                               'polynomial_residual_terms', 'positive_pivots',
                               'scaled_schur', 'words'})
FIXED_TOTAL_KEYS = frozenset({'positive_pivots', 'words'})
QUARTIC_CERT_KEYS = frozenset({'blocks', 'bridge_blocks', 'file', 'kind',
                               'min_pivot', 'n', 'polynomial_residual_terms',
                               'positive_pivots',
                               'square_transform_determinants_nonzero',
                               'target_monomials', 'total',
                               'transform_row_rank_total'})
FIXED_GRID_RECORDS = 17

# Exact key sets of the certificate *files* (not of the log rows above).
# ``three_level_e65/`` is the historical directory name of the (E_{6,5})
# group: its certificate declares m = 5, n = 6, so the file name alone pins
# the group only through this table.
SPECTRUM_FILE_GROUPS = {
    'extensions/e65_left_corner_n7.json': ('L', 5, 7),
    'extensions/e65_left_corner_n8.json': ('L', 5, 8),
    'extensions/e65_n7_R.json': ('R', 5, 7),
    'extensions/e65_n8_R.json': ('R', 5, 8),
    'three_level_e65/L.json': ('L', 5, 6),
    'three_level_e65/R.json': ('R', 5, 6),
    'three_level_e66/L.json': ('L', 6, 6),
    'three_level_e66/R.json': ('R', 6, 6),
}
SPECTRUM_FILE_BASE_KEYS = frozenset({'kind', 'm', 'n', 'records', 'side'})
SPECTRUM_FILE_KEYS = (SPECTRUM_FILE_BASE_KEYS,
                      SPECTRUM_FILE_BASE_KEYS | {'coverage'})
# The certificate schema is pinned by the file name, not by the payload alone:
# the two left-corner certificates carry a derived ``coverage`` table and must
# carry it; every other spectrum certificate must not carry one.  A file name
# absent from this table is therefore rejected if it grows a coverage table.
LEFT_CORNER_COVERAGE_FILES = frozenset({'extensions/e65_left_corner_n7.json',
                                        'extensions/e65_left_corner_n8.json'})
# A Pólya record carries the multiplier triple and its expanded target; a plain
# record carries neither and is indexed by its shift degree k alone.
SPECTRUM_FILE_RECORD_POLYA_KEYS = frozenset(
    {'L', 'b', 'extra', 'file', 'grams', 'j', 'k', 'lam', 'low', 'm', 'n',
     'side', 'terms', 'variant'})
SPECTRUM_FILE_RECORD_PLAIN_KEYS = frozenset(
    {'L', 'extra', 'file', 'grams', 'k', 'm', 'n', 'side', 'variant'})
COVERAGE_ENTRY_KEYS = frozenset({'b', 'lam', 'n', 'open_shifts',
                                 'required_max_shift', 'required_shifts',
                                 'verified_shifts'})
FIXED_FILE_KEYS = (frozenset({'kind', 'records'}),)
FIXED_FILE_RECORD_BASE_KEYS = frozenset(
    {'A', 'L', 'faithful', 'file', 'grams', 'grid', 'k', 'm', 'n', 'side',
     'variant'})
FIXED_FILE_RECORD_KEYS = (FIXED_FILE_RECORD_BASE_KEYS,
                          FIXED_FILE_RECORD_BASE_KEYS | {'scale'})
# The provenance of every fixed-grid record, in file order: the block file the
# Gram matrix came from, the exact level list it was built at, the multiplier
# constant ``L``, the ``variant`` index, the ``faithful`` flag and -- for the
# four scaled Schur records only -- the exact integer ``scale``.  The log row
# and the file record both have to reproduce this table, so a rewritten
# ``scale`` (8 -> 9), a ``file`` that no longer names the block, a flipped
# ``faithful`` flag or a shifted ``variant`` is refused here.
FIXED_GRID_PROVENANCE = (
    {'A': [0, 1, 32], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_1_32.json', 'scale': None},
    {'A': [0, 1, 128], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_1_128.json', 'scale': None},
    {'A': [0, 31, 32], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_31_32.json', 'scale': None},
    {'A': [0, 127, 128], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_127_128.json', 'scale': None},
    {'A': [0, 1023, 1024], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_1023_1024.json', 'scale': None},
    {'A': [1, 2, 9, 43], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_1_2_9_43.json', 'scale': None},
    {'A': [0, 1, 8, 17], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_1_8_17.json', 'scale': None},
    {'A': [1, 2, 4, 8, 16], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_1_2_4_8_16.json', 'scale': None},
    {'A': [0, 1, 2, 7, 13], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_6_0_1_2_7_13.json', 'scale': None},
    {'A': [0, 1, 3, 11, 19], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_5_0_1_3_11_19.json', 'scale': None},
    {'A': [1, 2, 4, 8, 16], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_5_1_2_4_8_16.json', 'scale': None},
    {'A': [0, 1, 2, 3, 100], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_5_0_1_2_3_100.json', 'scale': None},
    {'A': [2, 3, 7, 15, 31], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'gram_5_2_3_7_15_31.json', 'scale': None},
    {'A': [0, 1, 32], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'rational_3_1_8.json', 'scale': 8},
    {'A': [0, 31, 32], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'rational_3_31_8.json', 'scale': 8},
    {'A': [1, 2, 9, 43], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'rational_4_2_8.json', 'scale': 8},
    {'A': [1, 2, 4, 8, 16], 'L': '2', 'faithful': False, 'variant': 0,
     'file': 'rational_5_2_8.json', 'scale': 8},
)
QUARTIC_FILE_KEYS = (frozenset({'grams', 'kind', 'local', 'n', 'root', 'total',
                                'transform'}),)
MANIFEST_KEYS = frozenset({'certificates', 'external_audit', 'lean', 'phase',
                           'scope'})

# Exact key sets of the group rows (log lines 32..40).  ``closed`` selects one
# of the two mutual-exclusion tables for the spectrum groups.
QUARTIC_GROUP_KEYS = frozenset({'certificates', 'degrees', 'group',
                                'nonzero_residuals', 'positive_pivots',
                                'square_transform_determinants_nonzero',
                                'target_monomials',
                                'transform_row_rank_total'})
FROZEN_GROUP_KEYS = frozenset({'certificates', 'group', 'positive_pivots',
                               'target_monomials'})
FRONTIER_GROUP_KEYS = frozenset({'certificates', 'degrees', 'group',
                                 'nonzero_residuals', 'positive_pivots',
                                 'target_monomials'})
SPECTRUM_GROUP_BASE_KEYS = frozenset({'certificates', 'closed', 'gram_blocks',
                                      'group', 'm', 'n', 'nonzero_residuals',
                                      'positive_pivots', 'records',
                                      'word_evaluations'})
# A closed spectrum group quotes one merged coverage table plus the Pólya
# family that closes each half interval.  An open (extension) group quotes no
# merged table at all: its records are split into the standalone ``W_k >= 0``
# coverage and the multi-shift Pólya multiplier combinations, which prove
# different statements and must never be added up into one table.
SPECTRUM_GROUP_KEYS = (SPECTRUM_GROUP_BASE_KEYS
                       | {'closed_by_polya_family', 'coverage'},
                       SPECTRUM_GROUP_BASE_KEYS
                       | {'left_corner_families',
                          'multiplier_combination_coverage',
                          'single_shift_coverage'})
CLOSED_TABLE = 'closed_by_polya_family'
OPEN_TABLE = 'left_corner_families'
SINGLE_TABLE = 'single_shift_coverage'
COMBINATION_TABLE = 'multiplier_combination_coverage'
COMBINATION_KEYS = frozenset({'b', 'covers', 'j', 'k', 'lam', 'terms'})
FIXED_GROUP_KEYS = frozenset({'certificates', 'group', 'nonzero_residuals',
                              'positive_pivots', 'records', 'words'})
ALL_GROUP_KEYS = frozenset({'certificates', 'group', 'identities_itemized',
                            'identities_total', 'nonzero_residuals',
                            'positive_pivots', 'positive_pivots_itemized'})

# The group rows the verifier must print, one row each.
EXPECTED_GROUP_IDS = [
    ('quartic_all_dim',),
    ('quartic_all_dim_frozen_17_32',),
    ('quartic_all_dim_frontier_extension',),
    ('spectrum_interval', 5, 6),
    ('spectrum_interval', 5, 7),
    ('spectrum_interval', 5, 8),
    ('spectrum_interval', 6, 6),
    ('fixed_spectrum_grid',),
    ('all',),
]
SPECTRUM_GROUP_IDS = [(5, 6), (5, 7), (5, 8), (6, 6)]

# Counting fields of every group row, all of them strict integers.
GROUP_INT_FIELDS = {
    'quartic_all_dim': ('certificates', 'positive_pivots', 'target_monomials',
                        'transform_row_rank_total',
                        'square_transform_determinants_nonzero'),
    'quartic_all_dim_frozen_17_32': ('certificates', 'positive_pivots',
                                     'target_monomials'),
    'quartic_all_dim_frontier_extension': ('certificates', 'positive_pivots',
                                           'target_monomials'),
    'spectrum_interval': ('certificates', 'records', 'positive_pivots',
                          'word_evaluations', 'gram_blocks', 'm', 'n'),
    'fixed_spectrum_grid': ('certificates', 'records', 'positive_pivots',
                            'words'),
    'all': ('certificates', 'positive_pivots', 'identities_total'),
}

CERTIFICATE_VALIDATORS = {}


class LogError(RuntimeError):
    """verification.log does not carry the evidence this report needs."""


def log_error(number, message):
    raise LogError('verification.log line %d: %s' % (number, message))


# --------------------------------------------------------------------------
# strict JSON
# --------------------------------------------------------------------------

def reject_json_float(text):
    raise LogError('certificate/manifest JSON float literal %r: exact files '
                   'carry integers and rational strings only' % (text,))


def reject_json_constant(text):
    raise LogError('certificate/manifest non-finite JSON constant %r: NaN and '
                   'Infinity are not evidence' % (text,))


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise LogError('duplicate JSON key %r: the later value would '
                           'silently win' % (key,))
        obj[key] = value
    return obj


def strict_json(path):
    """Parse a certificate or the manifest without any lossy coercion."""
    try:
        return json.loads(Path(path).read_text(),
                          parse_float=reject_json_float,
                          parse_constant=reject_json_constant,
                          object_pairs_hook=unique_object)
    except LogError:
        raise
    except (ValueError, RecursionError, ArithmeticError) as exc:
        raise LogError('malformed JSON in %s: %s' % (path, exc))


def parse_json_line(line, number):
    """One log line as a JSON object; anything else is a hard error.

    Floats are kept as ``Decimal`` so a value such as ``1e-999`` stays what it
    says instead of underflowing to ``0.0``; ``NaN``/``Infinity`` and a
    duplicated key abort the run.
    """
    if not (line.startswith('{') and line.endswith('}')):
        log_error(number, 'neither a JSON record nor a layout line: %r'
                  % (line[:120],))
    try:
        row = json.loads(line, parse_float=Decimal,
                         parse_constant=reject_json_constant,
                         object_pairs_hook=unique_object)
    except (ValueError, ArithmeticError) as exc:
        log_error(number, 'unparseable or unrepresentable JSON record (%s): %r'
                  % (exc, line[:120]))
    if not isinstance(row, dict):
        log_error(number, 'not a JSON object')
    return row


# --------------------------------------------------------------------------
# exact integers and exact row shapes
# --------------------------------------------------------------------------

def is_exact_int(value):
    """True only for a genuine JSON integer.

    ``bool`` is a subclass of ``int`` and the JSON floats arrive as
    ``Decimal``/``float``; none of them is a count.  ``type(value) is int``
    also refuses a numeric string.
    """
    return type(value) is int


def require_keys(row, required, number, where):
    """The exact key set: a missing or an unexpected key is a tamper signal."""
    if set(row) != required:
        missing = sorted(required - set(row))
        extra = sorted(set(row) - required)
        parts = []
        if missing:
            parts.append('missing %s' % (missing,))
        if extra:
            parts.append('unexpected %s' % (extra,))
        log_error(number, '%s: %s' % (where, ', '.join(parts)))


def exact_int(row, key, number, where, minimum=None):
    value = row[key] if key in row else None
    if not is_exact_int(value):
        log_error(number, '%s: %s is %r, not an exact integer'
                  % (where, key, value))
    if minimum is not None and value < minimum:
        log_error(number, '%s: %s = %d is below %d' % (where, key, value, minimum))
    return value


def zero_residual(row, key, number, where):
    value = exact_int(row, key, number, where)
    if value != 0:
        log_error(number, '%s: %s = %d, the residual must be 0'
                  % (where, key, value))
    return value


def int_list(value, number, where, key, allow_empty=False):
    if not isinstance(value, list) or not (value or allow_empty) \
            or not all(is_exact_int(item) for item in value):
        log_error(number, '%s: %s is not a %slist of exact integers'
                  % (where, key, '' if allow_empty else 'non-empty '))
    return value


def int_map(value, number, where, key):
    if not isinstance(value, dict) or not value:
        log_error(number, '%s: %s is not a non-empty JSON object' % (where, key))
    for name, item in value.items():
        if not isinstance(name, str):
            log_error(number, '%s: %s carries the non-string key %r'
                      % (where, key, name))
        if not is_exact_int(item) or item <= 0:
            log_error(number, '%s: %s[%r] = %r is not a positive exact integer'
                      % (where, key, name, item))
    return value


def rational(text, number, where):
    if not isinstance(text, str):
        log_error(number, '%s: rational endpoint %r is not a string'
                  % (where, text))
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError):
        log_error(number, '%s: endpoint %r is not a rational literal'
                  % (where, text))


def cert_rational(value, number, spot, key):
    """One rational literal read out of a certificate record.

    ``Fraction(...)`` raises ``TypeError`` on a non-string, ``ValueError`` on a
    malformed literal and ``ZeroDivisionError`` on ``'1/0'``; all three are
    routed into a single ``LogError`` naming the file and the record, so a
    broken certificate can never escape as a raw traceback.
    """
    if not isinstance(value, str):
        log_error(number, '%s: %s = %r is not a rational string'
                  % (spot, key, value))
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError, TypeError):
        log_error(number, '%s: %s = %r is not a rational literal'
                  % (spot, key, value))


def cert_exact_int(meta, key, number, spot, minimum=None, default=None):
    """One integer field of a certificate record, ``bool`` refused.

    A certificate is data: ``true`` must not stand in for ``1`` and ``false``
    must not stand in for ``0``, whatever Python's ``==`` says about them.
    ``default`` is used when the key is absent (the verifier's own defaults).
    """
    if key not in meta:
        return default
    value = meta[key]
    if not is_exact_int(value):
        log_error(number, '%s: %s = %r is not an exact integer of the '
                  'certificate (bool and float are refused)' % (spot, key, value))
    if minimum is not None and value < minimum:
        log_error(number, '%s: %s = %d is below %d'
                  % (spot, key, value, minimum))
    return value


def same_scalar(logged, declared, number, spot, key):
    """Type-strict equality between the log side and the certificate side."""
    if type(logged) is not type(declared) or logged != declared:
        log_error(number, '%s: the log carries %s = %r (%s), the certificate '
                  'file %r (%s)' % (spot, key, logged, type(logged).__name__,
                                    declared, type(declared).__name__))


def compare_row(row, expected, number, where):
    """Every recomputed field must appear in the row exactly as recomputed."""
    for key in sorted(expected):
        if row.get(key) != expected[key]:
            log_error(number, '%s: %s is %r, the certificate rows give %r'
                      % (where, key, row.get(key), expected[key]))


def require_one_of(mapping, allowed, number, where):
    """The exact key set of a certificate object must be one of ``allowed``.

    A file whose shape is neither the plain nor the extended variant carries a
    field neither this report nor the verifier knows how to read, so it is
    refused instead of being silently ignored.
    """
    if not isinstance(mapping, dict):
        log_error(number, '%s is not a JSON object' % (where,))
    for candidate in allowed:
        if set(mapping) == candidate:
            return candidate
    union = set().union(*allowed)
    parts = []
    missing = sorted(union - set(mapping))
    extra = sorted(set(mapping) - union)
    if missing:
        parts.append('missing %s' % (missing,))
    if extra:
        parts.append('unexpected %s' % (extra,))
    log_error(number, '%s carries the keys %r, expected one of %r%s'
              % (where, sorted(mapping),
                 [sorted(candidate) for candidate in allowed],
                 (': ' + ', '.join(parts)) if parts else ''))


def cert_rational_list(value, number, where, key):
    """A list whose every entry is an exact rational literal.

    The Gram streams are the certificate's own numbers; a rewritten coefficient
    is not something this report may quote, so every entry is parsed here even
    though the values themselves are only counted.
    """
    if not isinstance(value, list):
        log_error(number, '%s: %s is not a list' % (where, key))
    for index, entry in enumerate(value):
        cert_rational(entry, number, where, '%s[%d]' % (key, index))
    return value


# --------------------------------------------------------------------------
# the verifier's own interval rule, and the strictly positive pivot value
# --------------------------------------------------------------------------

def half_interval(side, length, number, where):
    """The ``covers`` the verifier derives from ``(side, L)``.

    ``verify_phase5_general_m.py`` builds ``(0, 1/L)`` on the L side and
    ``(1 - 1/L, 1)`` on the R side for a strictly positive ``L``.  The returned
    two strings are exactly what the verifier prints, so a record whose
    ``covers`` disagree with its own ``side`` and ``L`` cannot pass.
    """
    if not isinstance(length, str) or not length:
        log_error(number, '%s: L = %r is not a rational string'
                  % (where, length))
    try:
        value = Fraction(length)
    except (ValueError, ZeroDivisionError):
        log_error(number, '%s: L = %r is not a rational literal'
                  % (where, length))
    if not value > 0:
        log_error(number, '%s: L = %r is not strictly positive'
                  % (where, length))
    if side == 'L':
        low, high = Fraction(0), 1 / value
    elif side == 'R':
        low, high = 1 - 1 / value, Fraction(1)
    else:
        log_error(number, '%s: side is %r, not L or R' % (where, side))
    if not Fraction(0) <= low <= high <= Fraction(1):
        log_error(number, '%s: the interval of L = %r leaves [0, 1]'
                  % (where, length))
    return value, [str(low), str(high)]


def check_record_covers(record, length, number, where):
    """``covers`` must be the half-interval that ``side`` and ``L`` imply."""
    side = record['side']
    _, expected = half_interval(side, length, number, where)
    covers = record['covers']
    if not isinstance(covers, list) or len(covers) != 2 \
            or not all(isinstance(edge, str) for edge in covers):
        log_error(number, '%s: covers = %r is not a flat pair of rational '
                  'strings' % (where, covers))
    if covers != expected:
        log_error(number, '%s: covers = %r, but side %s with L = %r covers %r'
                  % (where, covers, side, length, expected))
    return expected


def check_min_pivot(record, number, where):
    """``min_pivot`` must be a strictly positive exact rational.

    Short values arrive as the rational string the verifier printed; long ones
    as ``{decimal, numerator_digits, denominator_digits}``.  A negative, a zero,
    an empty string, a non-rational string, a ``bool`` or a non-positive
    ``decimal`` is refused, so a certificate carried by a non-positive pivot
    cannot be reported as a positive-definite Gram block.
    """
    label = where + ' min_pivot'
    value = record['min_pivot']
    if isinstance(value, str):
        pivot = rational(value, number, label)
        if not pivot > 0:
            log_error(number, '%s = %r is not strictly positive'
                      % (label, value))
        if len(value) > MIN_PIVOT_STRING_LIMIT:
            log_error(number, '%s = %r is longer than the verifier ever prints '
                      'as a string' % (label, value[:60]))
        return pivot
    if isinstance(value, dict):
        if set(value) != MIN_PIVOT_KEYS:
            log_error(number, '%s carries the keys %r, expected %r'
                      % (label, sorted(value), sorted(MIN_PIVOT_KEYS)))
        decimal = value['decimal']
        if type(decimal) not in (Decimal, int):
            log_error(number, '%s.decimal = %r is neither a Decimal nor an '
                      'integer' % (label, decimal))
        if isinstance(decimal, Decimal) and not decimal.is_finite():
            log_error(number, '%s.decimal = %r is not a finite number'
                      % (label, decimal))
        if not decimal > 0:
            log_error(number, '%s.decimal = %r is not strictly positive'
                      % (label, decimal))
        numerator_digits = exact_int(value, 'numerator_digits', number, label,
                                     minimum=1)
        denominator_digits = exact_int(value, 'denominator_digits', number,
                                       label, minimum=1)
        # ``compact`` prints the exact rational as a string up to
        # MIN_PIVOT_STRING_LIMIT characters and only above that switches to the
        # scaled float plus digit counts, where the string "num/den" is
        # numerator_digits + 1 + denominator_digits characters long.
        if numerator_digits + denominator_digits + 1 <= MIN_PIVOT_STRING_LIMIT:
            log_error(number, '%s = %r carries %d + %d digits, which the '
                      'verifier prints as a rational string below %d '
                      'characters, not as a triple'
                      % (label, value, numerator_digits, denominator_digits,
                         MIN_PIVOT_STRING_LIMIT))
        # A ratio with nd numerator digits and dd denominator digits satisfies
        # 10^(nd-1) <= num < 10^nd and 10^(dd-1) <= den < 10^dd, hence
        # 10^(nd-dd-1) < num/den < 10^(nd-dd+1): its base-10 exponent is one of
        # the two values below.  ``adjusted`` is exactly floor(log10(decimal)).
        try:
            exponent = Decimal(decimal).adjusted()
        except (ArithmeticError, ValueError):
            raise LogError('%s.decimal = %r cannot be read as a base-10 '
                           'exponent' % (label, decimal))
        lowest = numerator_digits - denominator_digits - 1
        highest = numerator_digits - denominator_digits
        if not lowest <= exponent <= highest:
            log_error(number, '%s = %r has base-10 exponent %d, incompatible '
                      'with %d/%d digit counts (which allow %d or %d)'
                      % (label, value, exponent, numerator_digits,
                         denominator_digits, lowest, highest))
        # ``compact`` writes the value as a Python float; a decimal outside the
        # binary64 range would be written as inf or underflow to 0.0, which no
        # certificate can carry.  The band test above does not catch either end
        # of the range, so the float conversion itself is required to stay
        # finite and strictly positive.
        try:
            scale = float(decimal)
        except (OverflowError, ValueError, ArithmeticError):
            raise LogError('%s.decimal = %r does not convert to a finite float'
                           % (label, decimal))
        if not math.isfinite(scale) or not scale > 0.0:
            log_error(number, '%s.decimal = %r converts to %r, which the '
                      'verifier never prints as a scaled pivot'
                      % (label, decimal, scale))
        try:
            return Fraction(decimal)
        except (ArithmeticError, ValueError):
            raise LogError('%s.decimal = %r is not a rational number this report '
                           'can carry' % (label, decimal))
    log_error(number, '%s = %r is neither a rational string nor an exact '
              'triple' % (label, value))


# --------------------------------------------------------------------------
# layer 4: the certificate files themselves (metadata only, no Gram replay)
# --------------------------------------------------------------------------

def certificate_payload(name, number):
    """One certificate payload through the verifier's own exact-JSON intake."""
    path = CERTS / name
    try:
        return verifier.load_exact_json(path)
    except verifier.VerificationError as error:
        log_error(number, 'certificate %r cannot be read as exact JSON: %s'
                  % (name, error))
    except OSError as error:
        log_error(number, 'certificate %r cannot be read: %s' % (name, error))


def interval_block_sizes(m, k, side, length, variant, low, number):
    """The parity-block sizes the verifier builds from the metadata alone.

    ``interval_blocks`` splits the Gram stream into one block per (anchor,
    parity) with a non-empty projected basis, so the block count, the pivot
    count and the number of stored Gram entries follow from ``(m, k, side, L,
    variant, low)``; no Gram value is read.
    """
    anchors = ([(i, i) for i in range(3)] if m == 5
               else list(verifier.combinations_with_replacement(range(3), 2)))
    sizes = []
    for a, c in anchors:
        paths = [p for p in verifier.product(range(3), repeat=2)
                 if len(set((a, c) + p)) > 1]
        try:
            features = list(verifier.spectrum_basis(a, c, paths, m, k, side,
                                                    length, variant, low))
        except verifier.VerificationError as error:
            log_error(number, 'the projected basis of the record metadata '
                      'is inconsistent: %s' % (error,))
        for parity in (0, 1):
            size = len([row for mode, row in features if mode == parity])
            if size:
                sizes.append(size)
    return sizes


def fixed_block_sizes(m, grid_levels):
    """The block sizes of one fixed grid, rebuilt from ``(m, size)``."""
    if m == 5:
        anchors = [(i, i) for i in range(grid_levels)]
    else:
        anchors = list(verifier.combinations_with_replacement(range(grid_levels),
                                                              2))
    sizes = []
    for i, j in anchors:
        sizes.append(len([p for p in verifier.product(range(grid_levels),
                                                      repeat=2)
                          if len(set((i, j) + p)) > 1]))
    return sizes


def check_spectrum_metadata(row, payload, number):
    """Record-by-record comparison of one spectrum certificate with its file.

    Beyond the record tuple, the Pólya metadata of every file record is put
    through the verifier's own ``canonical_terms``: the multiplier expansion is
    rebuilt from ``(j, b, lam)`` alone and its top shift must equal ``k``, so a
    rewritten ``j``, a rewritten ``terms`` list or a multiplier record whose
    expansion no longer reaches ``k`` is refused here exactly as the verifier
    refuses it.  An explicit ``terms`` list must carry exact integer indices,
    stay inside ``shift + power <= k`` and agree term by term with the
    canonical expansion, and its absence is only accepted when the canonical
    target is the single term ``[k, 0, 1]``.  Every integer read from the file
    is type-strict: ``True == 1`` and ``False == 0`` do not survive.
    """
    where = 'spectrum_interval certificate %r' % (row['file'],)
    m, n, side = row['m'], row['n'], row['side']
    # The file name pins the group and the side; the file's own header, the log
    # row and the group all have to agree with it.
    pinned = SPECTRUM_FILE_GROUPS.get(row['file'])
    if pinned is None:
        log_error(number, '%s: no pinned (side, m, n) for this file name'
                  % (where,))
    if (side, m, n) != pinned:
        log_error(number, '%s: the log row carries (side, m, n) = %r, the file '
                  'name pins %r' % (where, (side, m, n), pinned))
    require_one_of(payload, SPECTRUM_FILE_KEYS, number, where + ' file')
    if payload.get('kind') != 'spectrum_interval':
        log_error(number, '%s: the file declares kind %r'
                  % (where, payload.get('kind')))
    for key, want in (('m', m), ('n', n)):
        declared = cert_exact_int(payload, key, number, where, minimum=1)
        if declared != want:
            log_error(number, '%s: the file declares %s = %r, the record %r'
                      % (where, key, declared, want))
    if payload.get('side') != side:
        log_error(number, '%s: the file declares side %r, the record %r'
                  % (where, payload.get('side'), side))
    stored = payload.get('records')
    if not isinstance(stored, list) or not stored:
        log_error(number, '%s: the file carries no record list' % (where,))
    if len(stored) != len(row['records']):
        log_error(number, '%s: the file carries %d records, the log %d'
                  % (where, len(stored), len(row['records'])))
    keys = set()
    for position, (record, meta) in enumerate(zip(row['records'], stored)):
        spot = '%s, record %d' % (where, position)
        if not isinstance(meta, dict):
            log_error(number, '%s: the file record is not an object' % (spot,))
        # A Pólya record and a plain record differ in exactly four fields; a
        # record with a different shape carries metadata nothing here reads.
        require_one_of(meta,
                       (SPECTRUM_FILE_RECORD_POLYA_KEYS,
                        SPECTRUM_FILE_RECORD_PLAIN_KEYS),
                       number, spot + ' file record')
        # (side, m, n) of the file record, the file header and the log row are
        # one tuple: no record may disagree with the certificate's side.
        if meta.get('side') != side or meta.get('side') != payload.get('side'):
            log_error(number, '%s: the file record declares side %r, the file %r '
                      'and the record %r' % (spot, meta.get('side'),
                                             payload.get('side'), side))
        file_name = meta.get('file')
        if not isinstance(file_name, str) or not file_name or '/' in file_name \
                or file_name in ('.', '..'):
            log_error(number, '%s: file = %r is not a plain block file name'
                      % (spot, file_name))
        # The log carries m and n once per certificate, the file may repeat
        # them per record; both must agree with the certificate row and both
        # must be integers when present.
        for key, want in (('m', m), ('n', n)):
            declared = cert_exact_int(meta, key, number, spot, minimum=1)
            if declared is not None and declared != want:
                log_error(number, '%s: the file record declares %s = %r, the '
                          'certificate %r' % (spot, key, declared, want))
        extra = cert_exact_int(meta, 'extra', number, spot, default=0)
        if extra != 0:
            log_error(number, '%s: the file record carries extra = %d, not 0'
                      % (spot, extra))
        length = cert_rational(meta.get('L'), number, spot, 'L')
        if not length > 0:
            log_error(number, '%s: L = %r is not strictly positive'
                      % (spot, meta.get('L')))
        shift_degree = cert_exact_int(meta, 'k', number, spot, minimum=1)
        low = cert_exact_int(meta, 'low', number, spot, minimum=1,
                             default=shift_degree)
        cert_exact_int(meta, 'variant', number, spot, minimum=0)
        # Pólya metadata is all-or-nothing in the verifier: a record carries
        # none of (j, b, lam) or all three.
        present = [key for key in ('j', 'b', 'lam') if key in meta]
        if present and len(present) != 3:
            log_error(number, '%s: the file record carries only %r of the Pólya '
                      'triple (j, b, lam)' % (spot, present))
        if present:
            cert_exact_int(meta, 'j', number, spot, minimum=2)
            cert_exact_int(meta, 'b', number, spot, minimum=0)
            if not cert_rational(meta.get('lam'), number, spot, 'lam') > 0:
                log_error(number, '%s: Pólya parameter lam = %r is not strictly '
                          'positive' % (spot, meta.get('lam')))
        try:
            canonical = verifier.canonical_terms(meta, n)
        except verifier.VerificationError as error:
            log_error(number, '%s: the verifier canonical_terms gate rejects '
                      'the record metadata: %s' % (spot, error))
        except (TypeError, ValueError, ZeroDivisionError, KeyError) as error:
            log_error(number, '%s: malformed Pólya metadata (%s)'
                      % (spot, error))
        if 'terms' in meta:
            given = meta['terms']
            if not isinstance(given, list) or not given:
                log_error(number, '%s: terms = %r is not a non-empty list'
                          % (spot, given))
            if len(given) != len(canonical):
                log_error(number, '%s: terms carries %d entries, the canonical '
                          'target %d' % (spot, len(given), len(canonical)))
            for index, (term, want) in enumerate(zip(given, canonical)):
                label = '%s, terms[%d]' % (spot, index)
                if not isinstance(term, list) or len(term) != 3:
                    log_error(number, '%s = %r is not a [shift, power, weight] '
                              'triple' % (label, term))
                shift, power, weight = term
                if not is_exact_int(shift) or shift < 0:
                    log_error(number, '%s: shift = %r is not an exact integer '
                              '>= 0' % (label, shift))
                if not is_exact_int(power) or power < 0:
                    log_error(number, '%s: power = %r is not an exact integer '
                              '>= 0' % (label, power))
                if shift + power > shift_degree:
                    log_error(number, '%s = %r breaks the degree bound '
                              'shift + power <= k = %d'
                              % (label, term, shift_degree))
                if isinstance(weight, str):
                    value = cert_rational(weight, number, label, 'weight')
                elif is_exact_int(weight):
                    value = Fraction(weight)
                else:
                    log_error(number, '%s: weight = %r is neither a rational '
                              'string nor an exact integer' % (label, weight))
                if [shift, power, value] != list(want):
                    log_error(number, '%s = %r disagrees with the canonical '
                              'target %r' % (label, term,
                                             [want[0], want[1], str(want[2])]))
        elif canonical != [[shift_degree, 0, Fraction(1)]]:
            log_error(number, '%s: the record carries no terms but its Pólya '
                      'metadata expands to %r, not the single term [%d, 0, 1]'
                      % (spot, [[a, b, str(c)] for a, b, c in canonical],
                         shift_degree))
        # The tuple the verifier refuses to see twice inside one certificate.
        identity_key = (shift_degree, meta.get('side'), str(length),
                        meta.get('variant'), low, meta.get('j'),
                        meta.get('b'), meta.get('lam'))
        if identity_key in keys:
            log_error(number, '%s: duplicate interval record %r'
                      % (spot, identity_key))
        keys.add(identity_key)
        declared_view = {
            'side': meta.get('side'),
            'b': meta.get('b'),
            'lam': meta.get('lam'),
            'j': meta.get('j'),
            'k': meta.get('k'),
            'L': str(length),
            'low': low,
            'variant': meta.get('variant'),
        }
        for field, declared in declared_view.items():
            same_scalar(record[field], declared, number, spot, field)
        grams = meta.get('grams')
        if not isinstance(grams, list):
            log_error(number, '%s: the file record carries no Gram list'
                      % (spot,))
        cert_rational_list(grams, number, spot, 'grams')
        sizes = interval_block_sizes(m, record['k'], record['side'],
                                     length, record['variant'],
                                     record['low'], number)
        if record['gram_blocks'] != len(sizes):
            log_error(number, '%s: gram_blocks = %d, the metadata gives %d '
                      'parity blocks' % (spot, record['gram_blocks'],
                                         len(sizes)))
        if record['positive_pivots'] != sum(sizes):
            log_error(number, '%s: positive_pivots = %d, the block sizes sum '
                      'to %d' % (spot, record['positive_pivots'],
                                 sum(sizes)))
        triangular = sum(size * (size + 1) // 2 for size in sizes)
        if len(grams) != triangular:
            log_error(number, '%s: the file stores %d Gram entries, the block '
                      'sizes need %d' % (spot, len(grams), triangular))
        if record['nodes'] != record['k'] + 2:
            log_error(number, '%s: nodes = %d, the verifier builds k + 2 = %d'
                      % (spot, record['nodes'], record['k'] + 2))
        evaluations = (record['k'] + 2) * 3 ** m
        if record['word_evaluations'] != evaluations:
            log_error(number, '%s: word_evaluations = %d, k + 2 nodes over 3^m '
                      'words give %d' % (spot, record['word_evaluations'],
                                         evaluations))
    # The schema of the file is pinned by its name.  A left-corner certificate
    # carries its own derived coverage table, and that table must be the one
    # the records themselves rebuild, field by field; every other spectrum
    # certificate carries no coverage table at all, so deleting one from a
    # left-corner file or grafting one onto a plain file is refused.
    if row['file'] in LEFT_CORNER_COVERAGE_FILES:
        if 'coverage' not in payload:
            log_error(number, '%s: the left-corner certificate carries no '
                      'coverage table' % (where,))
        check_embedded_coverage(payload['coverage'], stored, n, number, where)
    elif 'coverage' in payload:
        log_error(number, '%s: the certificate carries a coverage table; only '
                  'the left-corner certificates %r do'
                  % (where, sorted(LEFT_CORNER_COVERAGE_FILES)))


def check_embedded_coverage(coverage, records, n, number, where):
    """The coverage table embedded in a left-corner certificate.

    Every entry is a closed record ``{b, lam, n, required_shifts,
    required_max_shift, verified_shifts, open_shifts}`` with strictly typed
    fields, its name is the canonical ``n/b/lam`` of those fields, and the whole
    table must equal the one rebuilt from the records themselves: a rewritten
    ``b``, a shifted ``lam`` or a dropped open shift cannot survive.
    """
    label = where + ' coverage'
    families = left_corner_families(records, n, number, where)
    expected = {}
    for key, family in families.items():
        exponent, lam = key.split('/', 1)
        expected['%d/%s/%s' % (n, exponent, lam)] = {
            'b': int(exponent), 'lam': lam, 'n': n,
            'required_shifts': list(range(2, family['required_max_shift'] + 1)),
            'required_max_shift': family['required_max_shift'],
            'verified_shifts': family['verified_shifts'],
            'open_shifts': family['open_shifts']}
    if not isinstance(coverage, dict) or not coverage:
        log_error(number, '%s is not a non-empty JSON object' % (label,))
    if sorted(coverage) != sorted(expected):
        log_error(number, '%s carries the families %r, the records rebuild %r'
                  % (label, sorted(coverage), sorted(expected)))
    for name in sorted(coverage):
        entry = coverage[name]
        spot = '%s[%r]' % (label, name)
        require_keys(entry, COVERAGE_ENTRY_KEYS, number, spot)
        exponent = exact_int(entry, 'b', number, spot, minimum=0)
        order = exact_int(entry, 'n', number, spot, minimum=1)
        span = exact_int(entry, 'required_max_shift', number, spot, minimum=1)
        if order != n:
            log_error(number, '%s: n = %d, the certificate group is n = %d'
                      % (spot, order, n))
        if span != order + 2 * exponent:
            log_error(number, '%s: required_max_shift = %d, n + 2b = %d'
                      % (spot, span, order + 2 * exponent))
        if cert_rational(entry.get('lam'), number, spot, 'lam') <= 0:
            log_error(number, '%s: lam = %r is not strictly positive'
                      % (spot, entry.get('lam')))
        canonical = '%d/%d/%s' % (order, exponent, entry['lam'])
        if name != canonical:
            log_error(number, '%s: the key is not the canonical %r'
                      % (spot, canonical))
        required = int_list(entry['required_shifts'], number, spot,
                            'required_shifts')
        if required != list(range(2, span + 1)):
            log_error(number, '%s: required_shifts = %r, the family needs 2..%d'
                      % (spot, required, span))
        verified = int_list(entry['verified_shifts'], number, spot,
                            'verified_shifts')
        opened = int_list(entry['open_shifts'], number, spot, 'open_shifts',
                          allow_empty=True)
        if sorted(verified) != verified or len(set(verified)) != len(verified):
            log_error(number, '%s: verified_shifts = %r is not strictly sorted'
                      % (spot, verified))
        if sorted(opened) != opened or len(set(opened)) != len(opened):
            log_error(number, '%s: open_shifts = %r is not strictly sorted'
                      % (spot, opened))
        if set(verified) & set(opened):
            log_error(number, '%s: a shift is both verified and open' % (spot,))
        if sorted(verified + opened) != required:
            log_error(number, '%s: verified_shifts plus open_shifts are not the '
                      'required shifts' % (spot,))
        if entry != expected[name]:
            log_error(number, '%s carries %r, the records rebuild %r'
                      % (spot, entry, expected[name]))


def check_fixed_metadata(row, payload, number):
    """Record-by-record comparison of the fixed-spectrum certificate.

    The spectrum levels are rebuilt from the file itself: they must be exact
    integers (``true == 1`` would otherwise let a boolean level through), sorted
    and distinct as ``verify_fixed`` requires, and a scaled record must carry a
    positive integer ``scale`` so the Schur factor the verifier forms is finite.
    """
    where = 'fixed_spectrum_grid certificate %r' % (row['file'],)
    where = 'fixed_spectrum_grid certificate %r' % (row['file'],)
    require_one_of(payload, FIXED_FILE_KEYS, number, where + ' file')
    if payload.get('kind') != 'fixed_spectrum_grid':
        log_error(number, '%s: the file declares kind %r'
                  % (where, payload.get('kind')))
    stored = payload.get('records')
    if not isinstance(stored, list) or not stored:
        log_error(number, '%s: the file carries no record list' % (where,))
    if len(stored) != len(row['records']):
        log_error(number, '%s: the file carries %d records, the log %d'
                  % (where, len(stored), len(row['records'])))
    if len(stored) != len(FIXED_GRID_PROVENANCE):
        log_error(number, '%s: the file carries %d records, the pinned '
                  'provenance table has %d'
                  % (where, len(stored), len(FIXED_GRID_PROVENANCE)))
    seen_files = set()
    for position, (record, meta) in enumerate(zip(row['records'], stored)):
        spot = '%s, record %d' % (where, position)
        if not isinstance(meta, dict):
            log_error(number, '%s: the file record is not an object' % (spot,))
        require_one_of(meta, FIXED_FILE_RECORD_KEYS, number,
                       spot + ' file record')
        if meta.get('grid') not in ('even', 'odd', 'schur'):
            log_error(number, '%s: the file declares grid = %r'
                      % (spot, meta.get('grid')))
        # The scaling flag the verifier derives is ``'scale' in record``, so a
        # scaled grid is exactly a Schur record and vice versa.
        if ('scale' in meta) != (meta.get('grid') == 'schur'):
            log_error(number, '%s: grid = %r carries %r scale field'
                      % (spot, meta.get('grid'),
                         'a' if 'scale' in meta else 'no'))
        # The provenance of the record is pinned position by position: the
        # block file, the exact level list, the multiplier constant, the
        # variant index, the faithful flag and, for the four scaled Schur
        # records, the exact scale.  ``file`` must still be a plain block name,
        # so a path such as ``..`` or ``sub/dir`` is refused before the pinned
        # comparison is even reached.
        pinned = FIXED_GRID_PROVENANCE[position]
        file_name = meta.get('file')
        if not isinstance(file_name, str) or not file_name \
                or '/' in file_name or file_name in ('.', '..'):
            log_error(number, '%s: file = %r is not a plain block file name'
                      % (spot, file_name))
        if file_name != pinned['file']:
            log_error(number, '%s: file = %r, the recorded block file is %r'
                      % (spot, file_name, pinned['file']))
        if file_name in seen_files:
            log_error(number, '%s: file = %r names an earlier block'
                      % (spot, file_name))
        seen_files.add(file_name)
        if meta.get('faithful') is not pinned['faithful']:
            log_error(number, '%s: faithful = %r is not the recorded %r'
                      % (spot, meta.get('faithful'), pinned['faithful']))
        if cert_rational(meta.get('L'), number, spot, 'L') \
                != Fraction(pinned['L']):
            log_error(number, '%s: L = %r is not the recorded %r'
                      % (spot, meta.get('L'), pinned['L']))
        if cert_exact_int(meta, 'variant', number, spot, minimum=0) \
                != pinned['variant']:
            log_error(number, '%s: variant = %r is not the recorded %d'
                      % (spot, meta.get('variant'), pinned['variant']))
        cert_exact_int(meta, 'm', number, spot, minimum=1)
        levels = meta.get('A')
        if not isinstance(levels, list) or len(levels) < 2:
            log_error(number, '%s: A = %r is not a list of at least two levels'
                      % (spot, levels))
        if not all(is_exact_int(level) for level in levels):
            log_error(number, '%s: A = %r carries a level that is not an exact '
                      'integer (bool and float are refused)' % (spot, levels))
        if levels != sorted(levels):
            log_error(number, '%s: A = %r is not sorted' % (spot, levels))
        if len(set(levels)) != len(levels):
            log_error(number, '%s: A = %r repeats a level' % (spot, levels))
        if levels != pinned['A']:
            log_error(number, '%s: A = %r is not the recorded level list %r'
                      % (spot, levels, pinned['A']))
        if meta.get('side') != 'fixed':
            log_error(number, '%s: the file declares side %r, not fixed'
                      % (spot, meta.get('side')))
        for key in ('n', 'k'):
            declared = cert_exact_int(meta, key, number, spot, minimum=1)
            if declared != record['m']:
                log_error(number, '%s: the file declares %s = %r, expected m = '
                          '%d' % (spot, key, declared, record['m']))
        if 'scale' in meta:
            scale = cert_exact_int(meta, 'scale', number, spot, minimum=1)
            # The Schur factor 2 + scale * max(A) is fixed by the record, so
            # the exact integer scale the block was built at is pinned too: a
            # rewritten ``scale`` is refused even though it keeps the
            # denominator finite.
            if pinned['scale'] is None or scale != pinned['scale']:
                log_error(number, '%s: scale = %d is not the recorded scale %r'
                          % (spot, scale, pinned['scale']))
            if max(levels) <= 0:
                log_error(number, '%s: a scaled record needs a positive top '
                          'level, A = %r' % (spot, levels))
            if 2 + scale * max(levels) == 0:
                log_error(number, '%s: scale = %d makes the Schur denominator '
                          'vanish' % (spot, scale))
        elif pinned['scale'] is not None:
            log_error(number, '%s: the record carries no scale field, the '
                      'recorded provenance pins scale = %d'
                      % (spot, pinned['scale']))
        expected = {'grid': meta.get('grid'), 'm': meta.get('m'),
                    'levels': len(levels), 'A': levels,
                    'scaled_schur': 'scale' in meta}
        for field, declared in expected.items():
            same_scalar(record[field], declared, number, spot, field)
        grams = meta.get('grams')
        if not isinstance(grams, list):
            log_error(number, '%s: the file record carries no Gram list'
                      % (spot,))
        cert_rational_list(grams, number, spot, 'grams')
        sizes = fixed_block_sizes(record['m'], record['levels'])
        if record['positive_pivots'] != sum(sizes):
            log_error(number, '%s: positive_pivots = %d, the block sizes sum '
                      'to %d' % (spot, record['positive_pivots'],
                                 sum(sizes)))
        if record['words'] != record['levels'] ** record['m']:
            log_error(number, '%s: words = %d, the grid has %d^%d words'
                      % (spot, record['words'], record['levels'],
                         record['m']))
        triangular = sum(size * (size + 1) // 2 for size in sizes)
        if len(grams) != triangular:
            log_error(number, '%s: the file stores %d Gram entries, the block '
                      'sizes need %d' % (spot, len(grams), triangular))


def check_quartic_metadata(row, payload, number):
    """Metadata comparison of one quartic certificate with its file.

    The block structure is rebuilt with the verifier's own
    ``quartic_block_specs``, ``bridge_families`` and ``quartic_target``: the
    block count, the bridge pivots, the width of every transform row, the
    number of square transforms (hence ``square_transform_determinants_nonzero``,
    since every transform must be of full row rank) and the target monomial
    count must all follow from ``n`` and ``total`` alone.  Every transform entry
    is an exact integer -- ``bool`` is refused -- and every count is compared
    with the log side type-strictly.
    """
    where = 'quartic_all_dim certificate %r' % (row['file'],)
    require_one_of(payload, QUARTIC_FILE_KEYS, number, where + ' file')
    if payload.get('kind') != 'quartic_all_dim':
        log_error(number, '%s: the file declares kind %r'
                  % (where, payload.get('kind')))
    order = row['n']
    total = row['total']
    declared_n = cert_exact_int(payload, 'n', number, where, minimum=1)
    declared_total = cert_exact_int(payload, 'total', number, where, minimum=0)
    if declared_n != order:
        log_error(number, '%s: the file declares n = %r, the log %r'
                  % (where, declared_n, order))
    if declared_total != total:
        log_error(number, '%s: the file declares total = %r, the log %r'
                  % (where, declared_total, total))
    if declared_total != 1 - order % 2:
        log_error(number, '%s: the file declares total = %d, which disagrees '
                  'with the parity of n = %d' % (where, declared_total, order))
    if cert_exact_int(payload, 'local', number, where, default=0) != 0:
        log_error(number, '%s: the file carries local = %r, not 0'
                  % (where, payload.get('local')))
    if cert_exact_int(payload, 'root', number, where, default=1) != 1:
        log_error(number, '%s: the file carries root = %r, not 1'
                  % (where, payload.get('root')))
    transforms = payload.get('transform')
    if not isinstance(transforms, list):
        log_error(number, '%s: the file carries no transform list' % (where,))
    try:
        specs = list(verifier.quartic_block_specs(order, declared_total))
    except verifier.VerificationError as error:
        log_error(number, '%s: the verifier quartic_block_specs gate rejects '
                  '(n, total) = (%d, %d): %s'
                  % (where, order, declared_total, error))
    if len(transforms) != len(specs):
        log_error(number, '%s: the file carries %d transforms for %d block '
                  'specifications' % (where, len(transforms), len(specs)))
    if row['blocks'] != len(specs):
        log_error(number, '%s: blocks = %d, the block specifications give %d'
                  % (where, row['blocks'], len(specs)))
    bridge = len(verifier.bridge_families(order)[0]) if order % 4 else 0
    if row['bridge_blocks'] != bridge:
        log_error(number, '%s: bridge_blocks = %d, the bridge families give %d'
                  % (where, row['bridge_blocks'], bridge))
    running_rows = 0
    square = 0
    for index, (spec, transform) in enumerate(zip(specs, transforms)):
        width = len(spec['indices'])
        label = '%s, block %d' % (where, index)
        if not isinstance(transform, list) or not transform:
            log_error(number, '%s: the transform is %r, not a non-empty list of '
                      'rows' % (label, transform))
        if len(transform) > width:
            log_error(number, '%s: the transform is wider than the basis '
                      '(%d > %d rows)' % (label, len(transform), width))
        for position, tr in enumerate(transform):
            if not isinstance(tr, list) or len(tr) != width:
                log_error(number, '%s, row %d: the transform row carries %r '
                          'entries, the basis has %d'
                          % (label, position,
                             len(tr) if isinstance(tr, list) else tr, width))
            if not all(is_exact_int(entry) for entry in tr):
                log_error(number, '%s, row %d: the transform row carries a '
                          'non-integer entry (%r); bool and float are refused'
                          % (label, position, tr))
        running_rows += len(transform)
        if len(transform) == width:
            square += 1
    if row['transform_row_rank_total'] != running_rows:
        log_error(number, '%s: transform_row_rank_total = %d, the transforms '
                  'carry %d rows' % (where, row['transform_row_rank_total'],
                                     running_rows))
    pivots = running_rows + bridge
    if row['positive_pivots'] != pivots:
        log_error(number, '%s: positive_pivots = %d, the transform rows and '
                  'bridges give %d' % (where, row['positive_pivots'], pivots))
    if row['square_transform_determinants_nonzero'] != square:
        log_error(number, '%s: square_transform_determinants_nonzero = %d, the '
                  'file carries %d square transforms'
                  % (where, row['square_transform_determinants_nonzero'], square))
    target = len(verifier.quartic_target(order))
    if row['target_monomials'] != target:
        log_error(number, '%s: target_monomials = %d, the verifier target has '
                  '%d monomials' % (where, row['target_monomials'], target))
    entries = sum(len(transform) * (len(transform) + 1) // 2
                  for transform in transforms)
    grams = payload.get('grams')
    if not isinstance(grams, list):
        log_error(number, '%s: the file carries no Gram list' % (where,))
    cert_rational_list(grams, number, where, 'grams')
    if len(grams) != entries:
        log_error(number, '%s: the file stores %d Gram entries, the block '
                  'specifications need %d' % (where, len(grams), entries))


def check_certificate_metadata(certificates):
    """Layer 4: every logged record against its certificate file.

    The certificate rows sit on lines 2..N+1 (line 1 is the header), which is
    also the number the layer-2 validators report against.
    """
    for position, row in enumerate(certificates, start=2):
        name = row['file']
        payload = certificate_payload(name, position)
        kind = row['kind']
        if kind == 'spectrum_interval':
            check_spectrum_metadata(row, payload, position)
        elif kind == 'fixed_spectrum_grid':
            check_fixed_metadata(row, payload, position)
        elif kind == 'quartic_all_dim':
            check_quartic_metadata(row, payload, position)



# --------------------------------------------------------------------------
# layer 2: the certificate rows (log lines 2..30)
# --------------------------------------------------------------------------

def check_span(span, number, where, label):
    """One covered interval: a two-element list of rational literals."""
    if not isinstance(span, list) or len(span) != 2:
        log_error(number, '%s: %s = %r is not a two-element list'
                  % (where, label, span))
    low = rational(span[0], number, where)
    high = rational(span[1], number, where)
    if low > high:
        log_error(number, '%s: %s = %r is reversed' % (where, label, span))
    return [low, high]


def check_covers(covers, number, where):
    """A record's ``covers`` is one flat pair of endpoints."""
    if not isinstance(covers, list) or len(covers) != 2:
        log_error(number, '%s: covers = %r is not a flat pair of endpoints'
                  % (where, covers))
    check_span(covers, number, where, 'covers')
    return covers


def validate_spectrum_certificate(row, number):
    where = 'spectrum_interval certificate %r' % (row.get('file'),)
    require_keys(row, SPECTRUM_CERT_KEYS, number, where)
    exact_int(row, 'm', number, where, minimum=1)
    exact_int(row, 'n', number, where, minimum=1)
    if row['side'] not in ('L', 'R'):
        log_error(number, '%s: side is %r, not L or R' % (where, row['side']))
    totals = row['totals']
    if not isinstance(totals, dict):
        log_error(number, '%s: totals is not a JSON object' % (where,))
    require_keys(totals, SPECTRUM_TOTAL_KEYS, number, where + ' totals')
    records = row['records']
    if not isinstance(records, list) or not records:
        log_error(number, '%s: records is not a non-empty list' % (where,))
    for position, record in enumerate(records):
        spot = '%s, record %d' % (where, position)
        if not isinstance(record, dict):
            log_error(number, '%s: not a JSON object' % (spot,))
        require_keys(record, SPECTRUM_RECORD_KEYS, number, spot)
        zero_residual(record, 'polynomial_residual_terms', number, spot)
        for key in ('gram_blocks', 'positive_pivots', 'word_evaluations'):
            exact_int(record, key, number, spot, minimum=1)
        for key in ('k', 'low', 'nodes'):
            exact_int(record, key, number, spot, minimum=1)
        exact_int(record, 'variant', number, spot, minimum=0)
        if record['side'] not in ('L', 'R'):
            log_error(number, '%s: side is %r, not L or R'
                      % (spot, record['side']))
        check_record_covers(record, record['L'], number, spot)
        check_min_pivot(record, number, spot)
        # The Pólya metadata is all-or-nothing: a plain record carries
        # (b, j, lam) = (None, None, None), a multiplier record carries an
        # exponent b >= 0, an explicit top shift j >= 2 and a strictly positive
        # rational lam.  Falling back from j to the shift degree k would let a
        # j = 8 record hide behind its k = 6 partner.
        exponent, shift, lam = record['b'], record['j'], record['lam']
        if exponent is None:
            if shift is not None or lam is not None:
                log_error(number, '%s: b is null but j = %r and lam = %r'
                          % (spot, shift, lam))
        else:
            if not is_exact_int(exponent) or exponent < 0:
                log_error(number, '%s: Pólya exponent b = %r is not a '
                          'non-negative exact integer' % (spot, exponent))
            if not is_exact_int(shift) or shift < 2:
                log_error(number, '%s: Pólya record carries j = %r, not an '
                          'exact integer >= 2' % (spot, shift))
            if not isinstance(lam, str) or not lam:
                log_error(number, '%s: Pólya parameter lam = %r is not a '
                          'rational string' % (spot, lam))
            try:
                weight = Fraction(lam)
            except (ValueError, ZeroDivisionError):
                log_error(number, '%s: Pólya parameter lam = %r is not a '
                          'rational literal' % (spot, lam))
            if not weight > 0:
                log_error(number, '%s: Pólya parameter lam = %r is not strictly '
                          'positive' % (spot, lam))
    for key in ('gram_blocks', 'positive_pivots', 'word_evaluations'):
        exact_int(totals, key, number, where + ' totals', minimum=1)
        total = sum(record[key] for record in records)
        if total != totals[key]:
            log_error(number, '%s: totals[%s] = %d, the records sum to %d'
                      % (where, key, totals[key], total))
    shifts = int_list(totals['k'], number, where + ' totals', 'k')
    if len(records) != len(shifts):
        log_error(number, '%s: %d records against %d totals[k] entries'
                  % (where, len(records), len(shifts)))
    if [record['k'] for record in records] != shifts:
        log_error(number, '%s: totals[k] = %r does not list the record shifts '
                  'in order' % (where, shifts))
    return row


def validate_fixed_certificate(row, number):
    where = 'fixed_spectrum_grid certificate %r' % (row.get('file'),)
    require_keys(row, FIXED_CERT_KEYS, number, where)
    totals = row['totals']
    if not isinstance(totals, dict):
        log_error(number, '%s: totals is not a JSON object' % (where,))
    require_keys(totals, FIXED_TOTAL_KEYS, number, where + ' totals')
    records = row['records']
    if not isinstance(records, list) or not records:
        log_error(number, '%s: records is not a non-empty list' % (where,))
    if len(records) != FIXED_GRID_RECORDS:
        log_error(number, '%s: %d records, expected %d'
                  % (where, len(records), FIXED_GRID_RECORDS))
    for position, record in enumerate(records):
        spot = '%s, record %d' % (where, position)
        if not isinstance(record, dict):
            log_error(number, '%s: not a JSON object' % (spot,))
        require_keys(record, FIXED_RECORD_KEYS, number, spot)
        zero_residual(record, 'polynomial_residual_terms', number, spot)
        for key in ('positive_pivots', 'words'):
            exact_int(record, key, number, spot, minimum=1)
        for key in ('levels', 'm'):
            exact_int(record, key, number, spot, minimum=1)
        levels = record['levels']
        spectrum = record['A']
        if not isinstance(spectrum, list) or not spectrum:
            log_error(number, '%s: A = %r is not a non-empty list'
                      % (spot, spectrum))
        if not all(is_exact_int(level) for level in spectrum):
            log_error(number, '%s: A = %r carries a non-integer level (bool and '
                      'float are refused)' % (spot, spectrum))
        if len(spectrum) != levels:
            log_error(number, '%s: levels = %d, but A carries %d entries'
                      % (spot, levels, len(spectrum)))
        if type(record['scaled_schur']) is not bool:
            log_error(number, '%s: scaled_schur = %r is not a boolean'
                      % (spot, record['scaled_schur']))
        if record['grid'] not in ('even', 'odd', 'schur'):
            log_error(number, '%s: grid = %r is not even, odd or schur'
                      % (spot, record['grid']))
        check_min_pivot(record, number, spot)
    keys = sorted((record['grid'], record['m'], record['levels'],
                   tuple(record['A']), record['scaled_schur'])
                  for record in records)
    if len(set(keys)) != len(keys):
        log_error(number, '%s: the fixed-spectrum records repeat a grid: %r'
                  % (where, [key for key in set(keys)
                             if keys.count(key) > 1]))
    if keys != FIXED_GRID_KEYS:
        log_error(number, '%s: the fixed-spectrum key set differs from the '
                  'pinned table (missing %r, unexpected %r)'
                  % (where, sorted(set(FIXED_GRID_KEYS) - set(keys)),
                     sorted(set(keys) - set(FIXED_GRID_KEYS))))
    for key in ('positive_pivots', 'words'):
        exact_int(totals, key, number, where + ' totals', minimum=1)
        total = sum(record[key] for record in records)
        if total != totals[key]:
            log_error(number, '%s: totals[%s] = %d, the records sum to %d'
                      % (where, key, totals[key], total))
    return row


def validate_quartic_certificate(row, number):
    where = 'quartic_all_dim certificate %r' % (row.get('file'),)
    require_keys(row, QUARTIC_CERT_KEYS, number, where)
    order = exact_int(row, 'n', number, where, minimum=1)
    if order not in QUARTIC_ORDERS:
        log_error(number, '%s: n = %d is outside the certified orders %d..%d'
                  % (where, order, QUARTIC_ORDERS[0], QUARTIC_ORDERS[-1]))
    if row['file'] != 'quartic_all_dim/q%d.json' % order:
        log_error(number, '%s: the file name does not carry its order n = %d'
                  % (where, order))
    zero_residual(row, 'polynomial_residual_terms', number, where)
    for key in ('positive_pivots', 'target_monomials', 'transform_row_rank_total'):
        exact_int(row, key, number, where, minimum=1)
    for key in ('blocks', 'bridge_blocks'):
        exact_int(row, key, number, where, minimum=0)
    exact_int(row, 'square_transform_determinants_nonzero', number, where,
              minimum=0)
    total = exact_int(row, 'total', number, where, minimum=0)
    if total not in (0, 1):
        log_error(number, '%s: total = %d is not 0 or 1' % (where, total))
    if total != 1 - order % 2:
        log_error(number, '%s: total = %d does not match the parity of n = %d'
                  % (where, total, order))
    if row['transform_row_rank_total'] + row['bridge_blocks'] \
            != row['positive_pivots']:
        log_error(number, '%s: transform_row_rank_total + bridge_blocks = '
                  '%d + %d, but positive_pivots = %d'
                  % (where, row['transform_row_rank_total'],
                     row['bridge_blocks'], row['positive_pivots']))
    check_min_pivot(row, number, where)
    return row


CERTIFICATE_VALIDATORS.update({
    'quartic_all_dim': validate_quartic_certificate,
    'spectrum_interval': validate_spectrum_certificate,
    'fixed_spectrum_grid': validate_fixed_certificate,
})


def validate_certificate(row, number):
    kind = row.get('kind')
    validator = CERTIFICATE_VALIDATORS.get(kind)
    if validator is None:
        log_error(number, 'unknown certificate kind %r' % (kind,))
    return validator(row, number)


# --------------------------------------------------------------------------
# layer 3: the group rows (log lines 32..40), recomputed from the records
# --------------------------------------------------------------------------

def merge_spans(spans):
    merged = []
    for low, high in sorted(spans):
        if merged and low <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], high)
        else:
            merged.append([low, high])
    return merged


def coverage_by_shift(records, number, where):
    """Merged covered intervals per top shift, rebuilt from ``(side, L)``.

    The span of a record is derived from its own ``side`` and ``L`` with the
    verifier's rule rather than read off ``covers``: the record-level check has
    already forced the two to agree, and deriving here means a rewritten
    ``covers`` cannot widen a shift's coverage on its own.
    """
    spans = {}
    for record in records:
        _, interval = half_interval(record['side'], record['L'], number, where)
        low, high = Fraction(interval[0]), Fraction(interval[1])
        spans.setdefault(record['k'], []).append((low, high))
    return {k: merge_spans(items) for k, items in spans.items()}


def record_terms(record, n, number, where):
    """The verifier's canonical Pólya expansion of one record's metadata."""
    meta = {'k': record['k']}
    for key in ('j', 'b', 'lam', 'low'):
        if record.get(key) is not None:
            meta[key] = record[key]
    try:
        return verifier.canonical_terms(meta, n)
    except verifier.VerificationError as error:
        log_error(number, '%s: the verifier canonical_terms gate rejects the '
                  'record: %s' % (where, error))


def single_shift_coverage(records, n, number, where):
    """Merged covered intervals per shift degree, standalone ``W_k >= 0`` only.

    A record states ``W_k >= 0`` on its interval only when its canonical target
    is the single term ``[k, 0, 1]``.  Every other record is a Pólya multiplier
    combination and is rebuilt by ``multiplier_combination_coverage``; the two
    are never merged into one table, because a combination such as
    ``W_4 + t W_2 >= 0`` says nothing about ``W_4 >= 0`` on its own.
    """
    spans = {}
    for record in records:
        terms = record_terms(record, n, number, where)
        if terms != [[record['k'], 0, Fraction(1)]]:
            continue
        _, interval = half_interval(record['side'], record['L'], number, where)
        spans.setdefault(record['k'], []).append(
            (Fraction(interval[0]), Fraction(interval[1])))
    return {str(k): [[str(low), str(high)] for low, high in merge_spans(items)]
            for k, items in sorted(spans.items())}


def multiplier_combination_coverage(records, n, number, where):
    """Every record that proves a Pólya multiplier combination, and only that."""
    out = []
    for record in records:
        terms = record_terms(record, n, number, where)
        if terms == [[record['k'], 0, Fraction(1)]]:
            continue
        if record['side'] != 'L':
            log_error(number, '%s: a multi-shift record sits on the %r side'
                      % (where, record['side']))
        b = record['b']
        if not is_exact_int(b) or b < 1:
            log_error(number, '%s: multi-shift record without a positive Pólya '
                      'exponent (%r)' % (where, b))
        if record['lam'] not in ('1', '2'):
            log_error(number, '%s: unexpected Pólya parameter %r'
                      % (where, record['lam']))
        if not is_exact_int(record['j']):
            log_error(number, '%s: multi-shift record without a top shift j '
                      '(%r)' % (where, record['j']))
        _, interval = half_interval(record['side'], record['L'], number, where)
        out.append({'b': b, 'lam': record['lam'], 'j': record['j'],
                    'k': record['k'],
                    'terms': [[shift, power, str(weight)]
                              for shift, power, weight in terms],
                    'covers': [[str(Fraction(interval[0])),
                                str(Fraction(interval[1]))]]})
    out.sort(key=lambda item: (item['b'], item['lam'], item['j']))
    return out


def closing_families(records, n, number, where):
    """The single Pólya family that closes each half-interval, from the records.

    Certificates with different multipliers ``(s^2 + lam t)^b`` prove different
    polynomials, so a half-interval is closed only when one common ``(b, lam)``
    family certifies every required top shift ``j = 2 .. n + 2b``.  A record
    without Pólya metadata counts as the ``(0, 0)`` family indexed by its shift
    degree ``k``; a multiplier record is indexed by its own ``j`` only -- the
    record validator has already refused a multiplier record without one.
    """
    out = {}
    for side in ('L', 'R'):
        items = [record for record in records if record['side'] == side]
        if not items:
            log_error(number, '%s: no %s record for the closed half-interval'
                      % (where, side))
        # The verifier refuses a closed half-interval that is not carried at
        # L = 2, and then every record must cover exactly its side's half of
        # [0, 1].  Both are restated here: a record moved to L = 4 covers a
        # quarter interval and can no longer close anything.
        _, half = half_interval(side, '2', number, where)
        for record in items:
            length, covers = half_interval(record['side'], record['L'], number,
                                           where)
            if length != 2:
                log_error(number, '%s: the closed %s half-interval carries a '
                          'record at L = %r, not L = 2'
                          % (where, side, record['L']))
            if covers != half:
                log_error(number, '%s: the closed %s half-interval carries a '
                          'record covering %r, not %r'
                          % (where, side, covers, half))
        families = {}
        for record in items:
            b = record['b'] if record['b'] is not None else 0
            if not is_exact_int(b) or b < 0:
                log_error(number, '%s: Pólya exponent %r is not a non-negative '
                          'integer' % (where, record['b']))
            if b:
                if record['lam'] not in ('1', '2'):
                    log_error(number, '%s: unexpected Pólya parameter %r'
                              % (where, record['lam']))
                lam = record['lam']
            else:
                lam = '0'
            index = record['k'] if record['j'] is None else record['j']
            if not is_exact_int(index):
                log_error(number, '%s: shift index %r is not an integer'
                          % (where, index))
            families.setdefault((b, lam), set()).add(index)
        closing = []
        for (b, lam), shifts in sorted(families.items()):
            required = set(range(2, n + 2 * b + 1))
            if required <= shifts:
                closing.append({'b': b, 'lam': lam,
                                'required_max_shift': n + 2 * b,
                                'verified_shifts': sorted(required)})
        if not closing:
            log_error(number, '%s: no single Pólya family covers j = 2..n+2b on '
                      'the %s side; the families are %r'
                      % (where, side, {('%d/%s' % key): sorted(value)
                                       for key, value in sorted(families.items())}))
        out[side] = closing
    return out


def left_corner_families(records, n, number, where):
    """Certified vs required top shifts per (multiplier exponent, lam)."""
    families = {}
    for record in records:
        if record['side'] != 'L':
            log_error(number, '%s: the left-corner table takes L records only'
                      % (where,))
        b = record['b']
        if not is_exact_int(b):
            log_error(number, '%s: left-corner block without an integer Pólya '
                      'exponent (%r)' % (where, b))
        if record['lam'] not in ('1', '2'):
            log_error(number, '%s: unexpected Pólya parameter %r'
                      % (where, record['lam']))
        index = record['k'] if record['j'] is None else record['j']
        if not is_exact_int(index):
            log_error(number, '%s: shift index %r is not an integer'
                      % (where, index))
        families.setdefault((b, record['lam']), set()).add(index)
    out = {}
    for (b, lam), shifts in sorted(families.items()):
        span = n + 2 * b
        required = list(range(2, span + 1))
        outside = sorted(j for j in shifts if j not in required)
        if outside:
            log_error(number, '%s: left-corner shifts %r lie outside [2, %d] for '
                      'b = %d' % (where, outside, span, b))
        out['%d/%s' % (b, lam)] = {
            'required_max_shift': span,
            'verified_shifts': sorted(shifts),
            'open_shifts': [j for j in required if j not in shifts]}
    return out


def spectrum_group_row(certificates, m, n, number, where):
    """Rebuild one spectrum group row from its certificate records."""
    records = [record for cert in certificates for record in cert['records']]
    desired = verifier.INTERVAL_SHIFTS.get((m, n))
    if desired is None:
        log_error(number, '%s: (%d, %d) is not a group the verifier accepts'
                  % (where, m, n))
    coverage = coverage_by_shift(records, number, where)
    if sorted(coverage) != list(desired):
        log_error(number, '%s: the records cover the shifts %r, not %r'
                  % (where, sorted(coverage), list(desired)))
    closed = all(merged == [[Fraction(0), Fraction(1)]]
                 for merged in coverage.values())
    row = {'group': 'spectrum_interval', 'm': m, 'n': n,
           'certificates': len(certificates),
           'records': len(records),
           'positive_pivots': sum(cert['totals']['positive_pivots']
                                  for cert in certificates),
           'word_evaluations': sum(cert['totals']['word_evaluations']
                                   for cert in certificates),
           'gram_blocks': sum(cert['totals']['gram_blocks']
                              for cert in certificates),
           'nonzero_residuals': sum(record['polynomial_residual_terms']
                                    for record in records),
           'closed': closed}
    if closed:
        row['coverage'] = {str(k): [[str(low), str(high)] for low, high in spans]
                           for k, spans in sorted(coverage.items())}
        row[CLOSED_TABLE] = closing_families(records, n, number, where)
    else:
        # The two tables are rebuilt apart, exactly as the verifier pins them:
        # a record whose canonical target is the single term [k, 0, 1] states
        # W_k >= 0, every other record states a Polya multiplier combination
        # (W_4 + t W_2 >= 0 and the like) and says nothing about one shift.
        row[SINGLE_TABLE] = single_shift_coverage(records, n, number, where)
        row[COMBINATION_TABLE] = multiplier_combination_coverage(
            records, n, number, where)
        row[OPEN_TABLE] = left_corner_families(
            [record for record in records if record['side'] == 'L'], n, number,
            where)
    return row


def group_identity(row, number):
    name = row.get('group')
    if name == 'spectrum_interval':
        m = exact_int(row, 'm', number, 'spectrum_interval group row',
                      minimum=1)
        n = exact_int(row, 'n', number, 'spectrum_interval group row',
                      minimum=1)
        return ('spectrum_interval', m, n)
    if name in ('quartic_all_dim', 'quartic_all_dim_frozen_17_32',
                'quartic_all_dim_frontier_extension', 'fixed_spectrum_grid',
                'all'):
        return (name,)
    log_error(number, 'unknown group name %r' % (name,))


def recompute_group(identity, quartic, spectra, fixed, certificates):
    """The group row the certificate rows imply, key set included."""
    if identity == ('quartic_all_dim',):
        return {
            'group': 'quartic_all_dim',
            'degrees': [row['n'] for row in quartic],
            'certificates': len(quartic),
            'positive_pivots': sum(row['positive_pivots'] for row in quartic),
            'target_monomials': sum(row['target_monomials'] for row in quartic),
            'transform_row_rank_total': sum(row['transform_row_rank_total']
                                            for row in quartic),
            'square_transform_determinants_nonzero': sum(
                row['square_transform_determinants_nonzero']
                for row in quartic),
            'nonzero_residuals': sum(row['polynomial_residual_terms']
                                     for row in quartic)}
    if identity == ('quartic_all_dim_frozen_17_32',):
        frozen = [row for row in quartic if 17 <= row['n'] <= 32]
        return {'group': 'quartic_all_dim_frozen_17_32',
                'certificates': len(frozen),
                'positive_pivots': sum(row['positive_pivots'] for row in frozen),
                'target_monomials': sum(row['target_monomials'] for row in frozen)}
    if identity == ('quartic_all_dim_frontier_extension',):
        later = [row for row in quartic if row['n'] > 32]
        return {'group': 'quartic_all_dim_frontier_extension',
                'degrees': [row['n'] for row in later],
                'certificates': len(later),
                'positive_pivots': sum(row['positive_pivots'] for row in later),
                'target_monomials': sum(row['target_monomials'] for row in later),
                'nonzero_residuals': sum(row['polynomial_residual_terms']
                                         for row in later)}
    if identity == ('fixed_spectrum_grid',):
        return {'group': 'fixed_spectrum_grid',
                'certificates': len(fixed),
                'records': sum(len(row['records']) for row in fixed),
                'positive_pivots': sum(row['totals']['positive_pivots']
                                       for row in fixed),
                'words': sum(row['totals']['words'] for row in fixed),
                'nonzero_residuals': sum(record['polynomial_residual_terms']
                                         for row in fixed
                                         for record in row['records'])}
    if identity == ('all',):
        identities = {'quartic_all_dim': sum(row['target_monomials']
                                             for row in quartic)} if quartic else {}
        pivots = {'quartic_all_dim': sum(row['positive_pivots']
                                         for row in quartic)} if quartic else {}
        for (m, n), certs in sorted(spectra.items()):
            identities['spectrum_%d_%d' % (m, n)] = sum(
                cert['totals']['word_evaluations'] for cert in certs)
            pivots['spectrum_%d_%d' % (m, n)] = sum(
                cert['totals']['positive_pivots'] for cert in certs)
        if fixed:
            identities['fixed_spectrum_grid'] = sum(row['totals']['words']
                                                    for row in fixed)
            pivots['fixed_spectrum_grid'] = sum(row['totals']['positive_pivots']
                                                for row in fixed)
        return {'group': 'all',
                'certificates': len(certificates),
                'identities_itemized': identities,
                'identities_total': sum(identities.values()),
                'positive_pivots_itemized': pivots,
                'positive_pivots': sum(pivots.values()),
                'nonzero_residuals': 0}
    raise AssertionError('unexpected group identity %r' % (identity,))


def check_closure_table(row, number, where):
    table = row[CLOSED_TABLE]
    if not isinstance(table, dict) or not table:
        log_error(number, '%s: %s is not a non-empty JSON object'
                  % (where, CLOSED_TABLE))
    for side, families in table.items():
        if side not in ('L', 'R'):
            log_error(number, '%s: %s carries the side %r'
                      % (where, CLOSED_TABLE, side))
        if not isinstance(families, list) or not families:
            log_error(number, '%s: %s[%s] is not a non-empty list'
                      % (where, CLOSED_TABLE, side))
        for entry in families:
            if not isinstance(entry, dict) or set(entry) != {'b', 'lam',
                                                             'required_max_shift',
                                                             'verified_shifts'}:
                log_error(number, '%s: %s[%s] entry %r has the wrong shape'
                          % (where, CLOSED_TABLE, side, entry))
            exact_int(entry, 'b', number, where, minimum=0)
            exact_int(entry, 'required_max_shift', number, where, minimum=1)
            if not isinstance(entry['lam'], str):
                log_error(number, '%s: Pólya parameter %r is not a string'
                          % (where, entry['lam']))
            int_list(entry['verified_shifts'], number, where, 'verified_shifts')


def check_family_table(row, number, where):
    table = row[OPEN_TABLE]
    if not isinstance(table, dict) or not table:
        log_error(number, '%s: %s is not a non-empty JSON object'
                  % (where, OPEN_TABLE))
    for name, entry in table.items():
        if not isinstance(name, str):
            log_error(number, '%s: %s carries the non-string key %r'
                      % (where, OPEN_TABLE, name))
        if not isinstance(entry, dict) or set(entry) != {'required_max_shift',
                                                         'verified_shifts',
                                                         'open_shifts'}:
            log_error(number, '%s: %s[%r] has the wrong shape'
                      % (where, OPEN_TABLE, name))
        exact_int(entry, 'required_max_shift', number, where, minimum=1)
        int_list(entry['verified_shifts'], number, where, 'verified_shifts')
        int_list(entry['open_shifts'], number, where, 'open_shifts',
                 allow_empty=True)


def check_coverage_table(row, key, number, where):
    """A per-shift coverage table of ``[[low, high], ...]`` interval strings."""
    table = row[key]
    if not isinstance(table, dict) or not table:
        log_error(number, '%s: %s is not a non-empty JSON object'
                  % (where, key))
    for shift, spans in table.items():
        if not isinstance(shift, str) or not shift.isdigit():
            log_error(number, '%s: %s key %r is not a shift' % (where, key, shift))
        if not isinstance(spans, list) or not spans:
            log_error(number, '%s: %s[%r] is not a non-empty list'
                      % (where, key, shift))
        for span in spans:
            check_span(span, number, '%s %s[%s]' % (where, key, shift),
                       'interval')


def check_combination_table(row, number, where):
    """The multi-shift Pólya multiplier combinations of an open group."""
    table = row[COMBINATION_TABLE]
    if not isinstance(table, list) or not table:
        log_error(number, '%s: %s is not a non-empty list'
                  % (where, COMBINATION_TABLE))
    for index, entry in enumerate(table):
        item = '%s %s[%d]' % (where, COMBINATION_TABLE, index)
        if not isinstance(entry, dict) or set(entry) != COMBINATION_KEYS:
            log_error(number, '%s is not a %r object'
                      % (item, sorted(COMBINATION_KEYS)))
        exact_int(entry, 'b', number, item, minimum=1)
        exact_int(entry, 'j', number, item, minimum=2)
        exact_int(entry, 'k', number, item, minimum=2)
        if entry['lam'] not in ('1', '2'):
            log_error(number, '%s: Pólya parameter %r is not 1 or 2'
                      % (item, entry['lam']))
        terms = entry['terms']
        if not isinstance(terms, list) or not terms:
            log_error(number, '%s: terms is not the expansion of a multiplier '
                      'combination' % (item,))
        for position, term in enumerate(terms):
            if not isinstance(term, list) or len(term) != 3:
                log_error(number, '%s: terms[%d] = %r is not a '
                          '[shift, power, weight] triple'
                          % (item, position, term))
            for slot in (0, 1):
                if not is_exact_int(term[slot]) or term[slot] < 0:
                    log_error(number, '%s: terms[%d][%d] = %r is not a '
                              'non-negative exact integer'
                              % (item, position, slot, term[slot]))
            rational_literal(term[2], item, 'terms[%d][2]' % (position,))
        if not isinstance(entry['covers'], list) or len(entry['covers']) != 1:
            log_error(number, '%s: covers is not the single covered interval'
                      % (item,))
        check_span(entry['covers'][0], number, item + ' covers', 'interval')


def check_coverage(row, number, where):
    coverage = row['coverage']
    if not isinstance(coverage, dict) or not coverage:
        log_error(number, '%s: coverage is not a non-empty JSON object' % (where,))
    for shift, spans in coverage.items():
        if not isinstance(shift, str) or not shift.isdigit():
            log_error(number, '%s: coverage key %r is not a shift' % (where, shift))
        if not isinstance(spans, list) or not spans:
            log_error(number, '%s: coverage[%r] is not a non-empty list'
                      % (where, shift))
        for span in spans:
            check_span(span, number, '%s coverage[%s]' % (where, shift),
                       'interval')


def check_group_rows(summaries, certificates):
    """Layers 2 and 3 of the log: the group rows, checked against the records."""
    quartic = sorted((row for row in certificates
                      if row['kind'] == 'quartic_all_dim'),
                     key=lambda row: row['n'])
    # Order, uniqueness and count of the quartic certificates: a duplicated
    # row (say two copies of order 34) must not stand in for a missing order
    # with a matching degree list.
    orders = [row['n'] for row in quartic]
    if sorted(orders) != list(QUARTIC_ORDERS) or len(set(orders)) != len(orders):
        log_error(0, 'the quartic certificates carry the orders %r, expected '
                  '%r exactly once each'
                  % (orders, list(QUARTIC_ORDERS)))
    spectra = {}
    for row in certificates:
        if row['kind'] == 'spectrum_interval':
            spectra.setdefault((row['m'], row['n']), []).append(row)
    fixed = [row for row in certificates
             if row['kind'] == 'fixed_spectrum_grid']
    if sorted(spectra) != sorted(SPECTRUM_GROUP_IDS):
        raise LogError('the certificates carry the spectrum groups %r, expected '
                       '%r' % (sorted(spectra), sorted(SPECTRUM_GROUP_IDS)))

    by_identity = {}
    lines = {}
    for number, row in summaries:
        identity = group_identity(row, number)
        where = 'group row %r' % (identity,)
        if identity in by_identity:
            log_error(number, '%s appears twice' % (where,))
        if identity[0] == 'spectrum_interval':
            certs = spectra.get(identity[1:])
            if not certs:
                log_error(number, '%s: no certificate row carries m = %d, n = %d'
                          % (where, identity[1], identity[2]))
            if sorted(cert['side'] for cert in certs) != ['L', 'R']:
                log_error(number, '%s: the group must carry exactly one L and one '
                          'R certificate, not %r'
                          % (where, sorted(cert['side'] for cert in certs)))
            expected = spectrum_group_row(certs, identity[1], identity[2],
                                          number, where)
        else:
            expected = recompute_group(identity, quartic, spectra, fixed,
                                       certificates)
        require_keys(row, set(expected), number, where)
        if identity != ('quartic_all_dim_frozen_17_32',):
            zero_residual(row, 'nonzero_residuals', number, where)
        for key in GROUP_INT_FIELDS[identity[0]]:
            exact_int(row, key, number, where, minimum=1
                      if key in ('certificates', 'records', 'm', 'n',
                                 'positive_pivots', 'word_evaluations',
                                 'gram_blocks', 'words', 'target_monomials',
                                 'identities_total')
                      else 0)
        if 'degrees' in expected:
            int_list(row['degrees'], number, where, 'degrees')
        if 'closed' in expected:
            if type(row['closed']) is not bool:
                log_error(number, '%s: closed is %r, not a boolean'
                          % (where, row['closed']))
            if 'coverage' in expected:
                check_coverage(row, number, where)
            if CLOSED_TABLE in expected:
                check_closure_table(row, number, where)
            else:
                check_coverage_table(row, SINGLE_TABLE, number, where)
                check_combination_table(row, number, where)
                check_family_table(row, number, where)
        if 'identities_itemized' in expected:
            int_map(row['identities_itemized'], number, where,
                    'identities_itemized')
            int_map(row['positive_pivots_itemized'], number, where,
                    'positive_pivots_itemized')
            if sorted(row['identities_itemized']) != sorted(row['positive_pivots_itemized']):
                log_error(number, '%s: the two itemised tables name different '
                          'groups' % (where,))
        compare_row(row, expected, number, where)
        by_identity[identity] = row
        lines[identity] = number

    missing = [identity for identity in EXPECTED_GROUP_IDS
               if identity not in by_identity]
    if missing:
        raise LogError('missing group rows: %r' % (missing,))
    if len(by_identity) != len(EXPECTED_GROUP_IDS):
        raise LogError('unexpected group rows: %r'
                       % (sorted(set(by_identity) - set(EXPECTED_GROUP_IDS)),))

    # Layer 2 to layer 3: every group row against the itemised all-group row.
    total = by_identity[('all',)]
    number = lines[('all',)]
    for identity, row in by_identity.items():
        if identity == ('quartic_all_dim',):
            metric, key = 'target_monomials', 'quartic_all_dim'
        elif identity[0] == 'spectrum_interval':
            metric = 'word_evaluations'
            key = 'spectrum_%d_%d' % (identity[1], identity[2])
        elif identity == ('fixed_spectrum_grid',):
            metric, key = 'words', 'fixed_spectrum_grid'
        else:
            continue
        if row[metric] != total['identities_itemized'][key]:
            log_error(number, 'group row %r reports %s = %d, the all-group '
                      'itemises %r = %d' % (identity, metric, row[metric], key,
                                            total['identities_itemized'][key]))
        if row['positive_pivots'] != total['positive_pivots_itemized'][key]:
            log_error(number, 'group row %r reports positive_pivots = %d, the '
                      'all-group itemises %r = %d'
                      % (identity, row['positive_pivots'], key,
                         total['positive_pivots_itemized'][key]))
    return by_identity


# --------------------------------------------------------------------------
# the verifier's pinned tables, and the companion search logs
# --------------------------------------------------------------------------

def check_pinned_acceptance(by_group, certificates):
    """The verifier's pinned tables, enforced rather than inferred.

    ``verify_phase5_general_m.py`` does not accept a group because its own
    numbers are self-consistent: it pins the acceptance totals, the two closed
    spectra, the covered rho-intervals of the two open extension groups, their
    record counts and their left-corner families.  Rebuilding those tables from
    the log alone would accept a log that is internally consistent and still
    wrong, so every one of them is compared here against the verifier's own
    constant, and the boundary at rho = 1/2 of a closed spectrum is re-derived
    from both parametrisations.
    """
    quartic = by_group[('quartic_all_dim',)]
    frozen = by_group[('quartic_all_dim_frozen_17_32',)]
    frontier = by_group[('quartic_all_dim_frontier_extension',)]
    for key in ('certificates', 'positive_pivots', 'target_monomials'):
        want = verifier.ACCEPTANCE[('quartic_all_dim', key)]
        if frozen[key] != want:
            raise LogError('the frozen quartic gate %r reports %d, the verifier '
                           'pins %d' % (key, frozen[key], want))
    degrees = list(quartic['degrees'])
    if degrees != list(QUARTIC_ORDERS):
        raise LogError('the quartic degrees %r differ from the verifier orders '
                       '%r' % (degrees, list(QUARTIC_ORDERS)))
    frozen_orders = [order for order in QUARTIC_ORDERS if order <= 32]
    later_orders = [order for order in QUARTIC_ORDERS if order > 32]
    if [order for order in degrees if order <= 32] != frozen_orders:
        raise LogError('the frozen quartic range differs from the verifier '
                       'orders %r' % (frozen_orders,))
    if [order for order in degrees if order > 32] != later_orders:
        raise LogError('the frontier quartic range differs from the verifier '
                       'orders %r' % (later_orders,))
    if frozen['certificates'] != len(frozen_orders) \
            or frontier['certificates'] != len(later_orders):
        raise LogError('the quartic certificate counts %r + %r differ from the '
                       'verifier orders %d + %d'
                       % (frozen['certificates'], frontier['certificates'],
                          len(frozen_orders), len(later_orders)))
    spectra = {identity[1:]: row for identity, row in by_group.items()
               if identity[0] == 'spectrum_interval'}
    if sorted(spectra) != sorted(verifier.INTERVAL_SHIFTS):
        raise LogError('the spectrum groups %r differ from the verifier groups '
                       '%r' % (sorted(spectra), sorted(verifier.INTERVAL_SHIFTS)))
    for (m, n), row in sorted(spectra.items()):
        closed = (m, n) in verifier.CLOSED_SPECTRA
        if row['closed'] is not closed:
            raise LogError('group (%d, %d) reports closed = %r while the '
                           'verifier lists it as %s'
                           % (m, n, row['closed'],
                              'closed' if closed else 'open'))
        if closed:
            shifts = sorted(int(shift) for shift in row['coverage'])
        else:
            # Both open-group tables name shifts, and a shift carried by either
            # one is covered by that statement alone: a combination is never
            # read as standalone coverage.
            shifts = sorted({int(shift) for shift in row[SINGLE_TABLE]}
                            | {entry['k'] for entry in row[COMBINATION_TABLE]})
        if shifts != list(verifier.INTERVAL_SHIFTS[(m, n)]):
            raise LogError('group (%d, %d) covers the shifts %r, the verifier '
                           'requires %r'
                           % (m, n, shifts, list(verifier.INTERVAL_SHIFTS[(m, n)])))
        if closed:
            coverage = row['coverage']
            for shift in shifts:
                if coverage[str(shift)] != [['0', '1']]:
                    raise LogError('shift %d of the closed group (%d, %d) covers '
                                   '%r, not all of [0, 1]'
                                   % (shift, m, n, coverage[str(shift)]))
            for field in ('positive_pivots', 'word_evaluations'):
                want = verifier.ACCEPTANCE[('spectrum_interval',
                                            '%d,%d' % (m, n), field)]
                if row[field] != want:
                    raise LogError('the acceptance gate %r of group (%d, %d) '
                                   'reports %d, the verifier pins %d'
                                   % (field, m, n, row[field], want))
            records = [record for cert in certificates
                       if cert['kind'] == 'spectrum_interval'
                       and (cert['m'], cert['n']) == (m, n)
                       for record in cert['records']]
            for shift in verifier.INTERVAL_SHIFTS[(m, n)]:
                pair = [record for record in records if record['k'] == shift]
                if {record['side'] for record in pair} != {'L', 'R'}:
                    raise LogError('shift %d of the closed group (%d, %d) is '
                                   'missing a side' % (shift, m, n))
                limits = []
                for side in ('L', 'R'):
                    record = next(item for item in pair if item['side'] == side)
                    length = Fraction(record['L'])
                    if side == 'L':
                        levels = (Fraction(0), 1 / length, Fraction(1))
                    else:
                        levels = (Fraction(1), 1 - 1 / length, Fraction(0))
                    limits.append(tuple(sorted(levels)))
                if limits[0] != limits[1]:
                    raise LogError('the two half intervals of shift %d in (%d, '
                                   '%d) disagree at the meeting point rho = 1/2: '
                                   '%r vs %r' % (shift, m, n, limits[0],
                                                 limits[1]))
        else:
            if row['records'] != verifier.EXTENSION_RECORDS[n]:
                raise LogError('the extension group n = %d carries %d records, '
                               'the verifier pins %d'
                               % (n, row['records'], verifier.EXTENSION_RECORDS[n]))
            if 'coverage' in row:
                raise LogError('the extension group n = %d quotes a merged '
                               'coverage table; the standalone and multiplier-'
                               'combination tables must stay apart' % (n,))
            pinned = {str(shift): [[str(low), str(high)] for low, high in spans]
                      for shift, spans
                      in verifier.EXTENSION_SINGLE_SHIFT_COVERAGE[n].items()}
            if row[SINGLE_TABLE] != pinned:
                raise LogError('the single-shift coverage of the extension '
                               'group n = %d differs from the pinned table: '
                               '%r vs %r' % (n, row[SINGLE_TABLE], pinned))
            if row[COMBINATION_TABLE] \
                    != verifier.EXTENSION_MULTIPLIER_COMBINATION_COVERAGE[n]:
                raise LogError('the multiplier-combination coverage of the '
                               'extension group n = %d differs from the pinned '
                               'table: %r vs %r'
                               % (n, row[COMBINATION_TABLE],
                                  verifier.EXTENSION_MULTIPLIER_COMBINATION_COVERAGE[n]))
            # Every shift of the group must be carried by one of the two
            # tables, and a combination must never be read as standalone
            # coverage: for k >= 4 on the left corner only the combination
            # table speaks.
            covered = sorted({int(shift) for shift in row[SINGLE_TABLE]}
                             | {entry['k'] for entry in row[COMBINATION_TABLE]})
            if covered != list(verifier.INTERVAL_SHIFTS[(m, n)]):
                raise LogError('the extension group n = %d says nothing about '
                               'the shifts %r'
                               % (n, sorted(set(verifier.INTERVAL_SHIFTS[(m, n)])
                                            - set(covered))))
            if row[OPEN_TABLE] != verifier.LEFT_CORNER_FAMILIES[n]:
                raise LogError('the left-corner families of n = %d differ from '
                               'the pinned table: %r vs %r'
                               % (n, row[OPEN_TABLE],
                                  verifier.LEFT_CORNER_FAMILIES[n]))
    fixed = by_group[('fixed_spectrum_grid',)]
    if fixed['records'] != FIXED_GRID_RECORDS:
        raise LogError('the fixed-spectrum group carries %d records, the '
                       'verifier pins %d' % (fixed['records'], FIXED_GRID_RECORDS))


def finite_float(text):
    """A JSON float literal that stays finite once parsed."""
    value = float(text)
    if not math.isfinite(value):
        raise LogError('non-finite JSON float literal %r in a search log' % (text,))
    return value


def load_summary(path, label):
    """One companion search log read as strict JSON.

    These files carry numerical evidence, not exact certificates, so floats are
    allowed -- but a duplicated key, a NaN/Infinity constant or a literal that
    overflows to infinity is refused: the report must never quote a number that
    the file does not actually pin down.
    """
    path = Path(path)
    if not path.is_file():
        raise LogError('%s is missing: the report quotes it as evidence'
                       % (label,))
    try:
        return json.loads(path.read_text(), parse_float=finite_float,
                          parse_constant=reject_json_constant,
                          object_pairs_hook=unique_object)
    except LogError:
        raise
    except (ValueError, RecursionError, ArithmeticError) as exc:
        raise LogError('%s is not strict JSON: %s' % (label, exc))


def summary_flag(entry, key, label, expected='not_run'):
    if entry.get(key) != expected:
        raise LogError('%s: %s = %r, expected %r'
                       % (label, key, entry.get(key), expected))


# Exact key sets of the three companion search logs.  A log with a key outside
# these sets carries a claim this report does not read, so it is refused rather
# than quoted.
CONTINUUM_KEYS = frozenset({'external_audit', 'lean', 'multiplier_scan',
                            'reciprocal_obstruction', 'scope',
                            'split_identity'})
CONTINUUM_SPLIT_KEYS = frozenset({'cases', 'result', 'statement'})
CONTINUUM_CASE_KEYS = frozenset({'coefficient_residual', 'exponentials', 'h'})
OBSTRUCTION_KEYS = frozenset({'hyperbolic_reciprocal', 'opposite_vertex_sextic'})
HYPERBOLIC_KEYS = frozenset({'function', 'lambda_min_exact_value_decimal',
                             'lambda_min_upper_bound', 'matrix', 'negative',
                             'note', 'obstruction', 'sinh_2_lower_bound'})
SEXTIC_KEYS = frozenset({'lambda_min', 'matrix', 'negative', 'paths'})
SCAN_KEYS = frozenset({'negative_reciprocal', 'positive_kosaki',
                       'positive_laplace', 'rows', 'samples'})
SCAN_ROW_KEYS = frozenset({'c', 'kosaki_min_eig', 'laplace_min_eig', 'nodes',
                           'reciprocal_min_eig', 'span'})
SCAN_NODES = (5, 6, 8, 12)
SCAN_SPANS = (4, 16, 256, 65536)
SCAN_SCALES = (0.5, 1.0)
SPLIT_NODES = 4
# The eight input tuples of ``solvers/continuum_c4_split.py:split_identity``, in
# the order that script integrates them.  The log must reproduce this list
# case by case: eight copies of one tuple, a truncated list or a reordered list
# is refused before any case is re-integrated.
SPLIT_CASES = ((0, 1, 2, 3), (0, 1, 3, 7), (0, 2, 5, 11), (0, 3, 4, 10),
               (1, 2, 8, 13), (0, 5, 6, 17), (2, 3, 7, 12), (0, 1, 9, 20))
SEXTIC_PATHS = [[1, 2], [2, 1]]

CORNER_KEYS = frozenset({'external_audit', 'grouping', 'lean',
                         'missing_raw_files', 'rejected', 'summary'})
CORNER_FAMILY_KEYS = frozenset({'b', 'lam', 'n', 'open_shifts',
                                'required_max_shift', 'required_shifts',
                                'verified_shifts'})
CORNER_REJECTED_KEYS = frozenset({'b', 'j', 'k', 'lam', 'low', 'n', 'reason',
                                  'variant'})
CORNER_MISSING_KEYS = frozenset({'b', 'file', 'j', 'lam', 'n'})

# The corner watch: exact key sets, the one scanned corner, and the nine real
# entries of L that -- together with (x1, x2) -- fix B = L L^dagger.
WATCH_KEYS = frozenset({'certified_counterexample', 'exact_policy',
                        'external_audit', 'lean', 'note', 'parameterisation',
                        'size_policy', 'targets',
                        'total_top8_endpoints_rechecked', 'upper'})
WATCH_TARGET_KEYS = frozenset({
    'all_float_negatives_rechecked', 'all_float_negatives_strictly_positive',
    'best_float', 'best_rho', 'certified_counterexample', 'corner',
    'corner_respected_exactly', 'distinct_float_negatives', 'exact_checks',
    'exact_corner_violations', 'exact_negatives', 'float_evaluations',
    'float_negative_exact_signs', 'float_negative_extremes',
    'float_negative_min_exact_point', 'float_negative_min_exact_value',
    'float_negative_points', 'float_negatives',
    'float_negatives_distinct_by_spectrum', 'float_rho_above_upper', 'm',
    'max_float_rho', 'max_rho', 'min_rho', 'n', 'starts', 'top8_endpoints',
    'top8_endpoints_min_exact_value', 'top8_endpoints_rechecked',
    'top8_endpoints_strictly_positive', 'top8_overlap_with_float_negatives',
    'trials', 'worst_float'})
WATCH_TRIAL_KEYS = frozenset({'rho', 'trial', 'value', 'x1', 'x2'})
WATCH_ENDPOINT_KEYS = frozenset({'L_digest', 'L_entries', 'exact_sign',
                                 'exact_value', 'float_value', 'in_corner',
                                 'levels', 'rank', 'rho', 'trial', 'x'})
WATCH_NEGATIVE_KEYS = frozenset({'L_entries', 'exact_denominator_digits',
                                 'exact_numerator_digits', 'exact_sign',
                                 'float_value', 'origin', 'rho', 'trial',
                                 'x1', 'x2'})
WATCH_EXTREME_KEYS = frozenset({'L_digest', 'L_entries', 'exact_sign',
                                'exact_value', 'float_value', 'origin', 'rho',
                                'trial', 'x'})
WATCH_MIN_POINT_KEYS = frozenset({'L_digest', 'float_value', 'trial', 'x1',
                                  'x2'})
WATCH_SIGNS_KEYS = frozenset({'negative', 'positive', 'zero'})
WATCH_L_ENTRIES = 9
WATCH_UPPER = '1/16'
WATCH_CORNER = '[0, 1/16]'
WATCH_GROUP_M = {7: 5, 8: 5}
# The number of negative points whose full exact value string is quoted: the
# twenty closest to zero, which ``corner_watch.py`` keeps in
# ``float_negative_extremes``.
WATCH_EXTREMES = 20
# The optimiser's parameter vector: x1, rho and the nine real entries of L.
# ``corner_watch.py`` differentiates numerically, so one L-BFGS-B iteration
# costs at least ``WATCH_PARAMETERS + 1`` objective evaluations.
WATCH_PARAMETERS = 11
# A conservative floor on the evaluation count of each group: half of the count
# the recorded run reports, which is itself well above the structural floor
# ``starts * (WATCH_PARAMETERS + 1)``.  A rewrite that claims the optimiser
# spent fewer than half its evaluations -- in particular one that turns every
# evaluation into a negative -- is refused.
WATCH_EVALUATIONS_FLOOR = {7: 13026, 8: 10968}
# The stored ``rho`` values are recomputed from the recorded spectrum in
# floating point, so they are compared to the last few ulps rather than
# bit-wise; the tolerance is far below the distance between the two levels of
# the spectrum that the corner separates.
WATCH_RHO_TOLERANCE = 1e-12


def summary_keys(mapping, allowed, label, where):
    """The exact key set of an object inside a companion search log."""
    if not isinstance(mapping, dict):
        raise LogError('%s: %s is not a JSON object' % (label, where))
    for candidate in allowed:
        if set(mapping) == candidate:
            return candidate
    raise LogError('%s: %s carries the keys %r, expected one of %r'
                   % (label, where, sorted(mapping),
                      [sorted(candidate) for candidate in allowed]))


def rational_literal(value, where, key):
    """One rational string out of a companion search log or its summary."""
    if not isinstance(value, str):
        raise LogError('%s: %s = %r is not a rational string'
                       % (where, key, value))
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError, TypeError):
        raise LogError('%s: %s = %r is not a rational literal'
                       % (where, key, value))


def sorted_int_list(value, where, key, allow_empty=False):
    """A strictly increasing list of exact integers."""
    if not isinstance(value, list) or not (value or allow_empty) \
            or not all(is_exact_int(item) for item in value):
        raise LogError('%s: %s = %r is not a list of exact integers'
                       % (where, key, value))
    if sorted(value) != value or len(set(value)) != len(value):
        raise LogError('%s: %s = %r is not strictly sorted'
                       % (where, key, value))
    return value


def divided_difference(h):
    """[h0, h1, h2, h3]exp as an exact rational combination of e^{h_k}.

    The same Lagrange form ``solvers/continuum_c4_split.py`` integrates; the
    identity is re-derived here instead of being read off the log.
    """
    out = {}
    for k, x in enumerate(h):
        scale = Fraction(1)
        for l, y in enumerate(h):
            if l != k:
                scale *= Fraction(x) - Fraction(y)
        if scale == 0:
            raise LogError('the split identity nodes %r are not distinct' % (h,))
        out[Fraction(x)] = out.get(Fraction(x), Fraction(0)) + 1 / scale
    return out


def split_integral(h):
    """6 * int_0^1 of the split integrand, in closed form as rational weights.

    ``int_0^1 e^{(slope+d)s} ds = (e^{slope+d} - 1)/(slope+d)``: no quadrature
    enters, so the right-hand side is an exact element of the Q-span of the
    exponentials ``e^q``.
    """
    h = [Fraction(x) for x in h]
    a = (h[0] - h[2]) / 2
    b = (h[1] - h[3]) / 2
    constant = (h[1] + h[3]) / 2
    slope = ((h[0] + h[2]) - (h[1] + h[3])) / 2
    if a == 0 or b == 0:
        raise LogError('the split identity nodes %r are degenerate' % (h,))
    out = {}
    modes = [(Fraction(1), b, a - b), (Fraction(-1), -b, a + b),
             (Fraction(-1), b, -a - b), (Fraction(1), -b, b - a)]
    factor = Fraction(6) / (4 * a * b)
    for sigma, offset, rate in modes:
        denominator = slope + rate
        if denominator == 0:
            raise LogError('the split identity quadrature slope vanishes for %r'
                           % (h,))
        high = constant + offset + slope + rate
        low = constant + offset
        out[high] = out.get(high, Fraction(0)) + factor * sigma / denominator
        out[low] = out.get(low, Fraction(0)) - factor * sigma / denominator
    return {edge: value for edge, value in out.items() if value}


def check_continuum_summary(continuum):
    """The continuum (C_4) search log, every claim recomputed.

    The split identity is re-integrated in the Q-span of ``e^q``, both
    obstruction matrices are rebuilt from their own defining data (the opposite
    vertex paths, the ``sinh d / d`` two-point submatrix) and their negative
    minimum eigenvalues are re-derived exactly, and every multiplier-scan row
    must keep the sign the tallies claim: one non-positive Kosaki or Laplace
    eigenvalue, or one non-negative reciprocal eigenvalue, contradicts the
    sentence the report prints over this file.
    """
    label = 'solvers/continuum_c4_results.json'
    summary_keys(continuum, (CONTINUUM_KEYS,), label, 'the file')
    for key in ('lean', 'external_audit'):
        summary_flag(continuum, key, label)
    if not isinstance(continuum['scope'], str) or not continuum['scope']:
        raise LogError('%s: scope = %r is not a non-empty string'
                       % (label, continuum['scope']))

    # ---- the exact split identity, re-integrated ---------------------------
    split = continuum['split_identity']
    summary_keys(split, (CONTINUUM_SPLIT_KEYS,), label, 'split_identity')
    if not isinstance(split['statement'], str) or not split['statement']:
        raise LogError('%s: split_identity.statement is not a non-empty string'
                       % (label,))
    cases = split['cases']
    result = split['result']
    if not is_exact_int(cases):
        raise LogError('%s: split_identity.cases = %r is not an exact integer'
                       % (label, cases))
    if not isinstance(result, list) or not result:
        raise LogError('%s: split_identity.result is not a non-empty list'
                       % (label,))
    if cases != len(result):
        raise LogError('%s: split_identity.cases = %d but %d cases are recorded'
                       % (label, cases, len(result)))
    if cases != len(SPLIT_CASES):
        raise LogError('%s: split_identity.cases = %d, the split identity of '
                       'solvers/continuum_c4_split.py integrates %d tuples'
                       % (label, cases, len(SPLIT_CASES)))
    for index, case in enumerate(result):
        spot = '%s, split identity case %d' % (label, index)
        summary_keys(case, (CONTINUUM_CASE_KEYS,), label,
                     'split identity case %d' % (index,))
        residual = case['coefficient_residual']
        if not is_exact_int(residual) or residual != 0:
            raise LogError('%s: coefficient_residual = %r; only an exact '
                           'integer 0 supports the exactness claim'
                           % (spot, residual))
        nodes = case['h']
        if not isinstance(nodes, list) or len(nodes) != SPLIT_NODES:
            raise LogError('%s: h = %r is not a %d-element tuple'
                           % (spot, nodes, SPLIT_NODES))
        # Strictly typed before anything is compared: ``true == 1`` and
        # ``1.0 == 1`` must not survive the pinned-tuple comparison below.
        for offset, node in enumerate(nodes):
            if not is_exact_int(node):
                raise LogError('%s: h[%d] = %r is not an exact integer'
                               % (spot, offset, node))
            if node < 0:
                raise LogError('%s: h[%d] = %r is negative'
                               % (spot, offset, node))
        pinned = SPLIT_CASES[index]
        if tuple(nodes) != pinned:
            raise LogError('%s: h = %r is not the pinned input tuple %r of '
                           'solvers/continuum_c4_split.py'
                           % (spot, nodes, list(pinned)))
        if len(set(nodes)) != len(nodes):
            raise LogError('%s: h = %r repeats a node' % (spot, nodes))
        exponentials = case['exponentials']
        if not is_exact_int(exponentials) or exponentials < 1:
            raise LogError('%s: exponentials = %r is not a positive exact '
                           'integer' % (spot, exponentials))
        left = {key: 6 * value
                for key, value in divided_difference(nodes).items()}
        right = split_integral(nodes)
        difference = {key: left.get(key, Fraction(0))
                      - right.get(key, Fraction(0))
                      for key in set(left) | set(right)}
        if any(difference.values()):
            raise LogError('%s: the split identity does not hold at h = %r: %r'
                           % (spot, nodes,
                              {str(key): str(value)
                               for key, value in sorted(difference.items())
                               if value}))
        distinct = len(set(left) | set(right))
        if exponentials != distinct:
            raise LogError('%s: exponentials = %d, the exact expansion carries '
                           '%d distinct exponents' % (spot, exponentials,
                                                      distinct))

    # ---- the two exact obstructions ----------------------------------------
    obstruction = continuum['reciprocal_obstruction']
    summary_keys(obstruction, (OBSTRUCTION_KEYS,), label,
                 'reciprocal_obstruction')
    sextic = obstruction['opposite_vertex_sextic']
    spot = '%s, opposite_vertex_sextic' % (label,)
    summary_keys(sextic, (SEXTIC_KEYS,), label, 'opposite_vertex_sextic')
    # Every path element is typed before the pair is compared: ``true`` would
    # compare equal to 1 and ``1.0`` to 1, so a float or boolean path entry
    # must be refused rather than silently accepted.
    paths = sextic['paths']
    if not isinstance(paths, list) or len(paths) != len(SEXTIC_PATHS):
        raise LogError('%s: paths = %r is not the opposite-vertex pair %r'
                       % (spot, paths, SEXTIC_PATHS))
    for index, path in enumerate(paths):
        if not isinstance(path, list) or len(path) != 2:
            raise LogError('%s: paths[%d] = %r is not a two-element path'
                           % (spot, index, path))
        for offset, value in enumerate(path):
            if type(value) is not int:
                raise LogError('%s: paths[%d][%d] = %r is not an exact integer '
                               '(bool and float are refused)'
                               % (spot, index, offset, value))
    if paths != SEXTIC_PATHS:
        raise LogError('%s: paths = %r is not the opposite-vertex pair %r'
                       % (spot, paths, SEXTIC_PATHS))
    kernel = [[Fraction(1, (p[0] + q[1]) * (p[1] + q[0])) for q in SEXTIC_PATHS]
              for p in SEXTIC_PATHS]
    matrix = sextic['matrix']
    if not isinstance(matrix, list) or len(matrix) != 2 \
            or not all(isinstance(row, list) and len(row) == 2
                       for row in matrix):
        raise LogError('%s: matrix = %r is not a 2x2 matrix' % (spot, matrix))
    for i in range(2):
        for j in range(2):
            entry = rational_literal(matrix[i][j], spot,
                                     'matrix[%d][%d]' % (i, j))
            if entry != kernel[i][j]:
                raise LogError('%s: matrix[%d][%d] = %r, the opposite-vertex '
                               'kernel 1/((p1+q2)(p2+q1)) gives %s'
                               % (spot, i, j, matrix[i][j], kernel[i][j]))
    # Rayleigh quotients at the two exact witnesses: (1, -1) and (1, 1) are
    # eigenvectors of a symmetric 2x2 with equal diagonal, so their quotients
    # are the spectrum and the minimum is the smaller one.
    plus = kernel[0][0] + kernel[0][1]
    minus = kernel[0][0] - kernel[0][1]
    for witness, want in (((1, -1), minus), ((1, 1), plus)):
        numerator = sum(witness[i] * kernel[i][j] * witness[j]
                        for i in range(2) for j in range(2))
        denominator = sum(value * value for value in witness)
        if Fraction(numerator, denominator) != want:
            raise LogError('%s: the Rayleigh quotient at %r is %s, not the '
                           'eigenvalue %s' % (spot, witness,
                                              Fraction(numerator, denominator),
                                              want))
    if not minus < 0:
        raise LogError('%s: the two-point kernel is not indefinite, its '
                       'eigenvalues are %s and %s' % (spot, minus, plus))
    lambda_min = rational_literal(sextic['lambda_min'], spot, 'lambda_min')
    if lambda_min != minus:
        raise LogError('%s: lambda_min = %r, the exact kernel gives %s'
                       % (spot, sextic['lambda_min'], minus))
    if sextic['negative'] is not True:
        raise LogError('%s: negative = %r does not record the certified sign'
                       % (spot, sextic['negative']))

    hyperbolic = obstruction['hyperbolic_reciprocal']
    spot = '%s, hyperbolic_reciprocal' % (label,)
    summary_keys(hyperbolic, (HYPERBOLIC_KEYS,), label, 'hyperbolic_reciprocal')
    for key in ('function', 'note', 'obstruction'):
        if not isinstance(hyperbolic[key], str) or not hyperbolic[key]:
            raise LogError('%s: %s = %r is not a non-empty string'
                           % (spot, key, hyperbolic[key]))
    if hyperbolic['matrix'] != [['1', 'sinh(2)/2'], ['sinh(2)/2', '1']]:
        raise LogError('%s: matrix = %r is not the two-point principal '
                       'submatrix [[1, sinh(2)/2], [sinh(2)/2, 1]]'
                       % (spot, hyperbolic['matrix']))
    lower = rational_literal(hyperbolic['sinh_2_lower_bound'], spot,
                             'sinh_2_lower_bound')
    if lower != Fraction(10, 3):
        raise LogError('%s: sinh_2_lower_bound = %r, the truncated series '
                       '2 + 4/3 gives 10/3' % (spot, hyperbolic['sinh_2_lower_bound']))
    if not math.sinh(2) > float(lower):
        raise LogError('%s: sinh(2) = %r does not exceed the recorded bound %s'
                       % (spot, math.sinh(2), lower))
    upper_bound = rational_literal(hyperbolic['lambda_min_upper_bound'], spot,
                                   'lambda_min_upper_bound')
    if upper_bound != 1 - lower / 2:
        raise LogError('%s: lambda_min_upper_bound = %r, 1 - sinh_2_lower_bound'
                       '/2 is %s' % (spot, hyperbolic['lambda_min_upper_bound'],
                                     1 - lower / 2))
    if not upper_bound < 0:
        raise LogError('%s: the recorded bound %s is not negative'
                       % (spot, upper_bound))
    computed = 1 - math.sinh(2) / 2
    if not computed < float(upper_bound):
        raise LogError('%s: 1 - sinh(2)/2 = %r is not below the recorded bound '
                       '%s' % (spot, computed, upper_bound))
    if hyperbolic['negative'] is not True:
        raise LogError('%s: negative = %r does not record the certified sign'
                       % (spot, hyperbolic['negative']))
    # The quoted decimal is checked in full, not prefix-wise: seven decimals
    # of the recomputed value followed by the exact ellipsis the log uses.  A
    # rewritten exponent or a truncated string cannot survive.
    decimal = hyperbolic['lambda_min_exact_value_decimal']
    expected_decimal = '%.7f...' % computed
    if not isinstance(decimal, str) or decimal != expected_decimal:
        raise LogError('%s: lambda_min_exact_value_decimal = %r is not the '
                       'recomputed %r' % (spot, decimal, expected_decimal))

    # ---- the numerical multiplier scan -------------------------------------
    scan = continuum['multiplier_scan']
    summary_keys(scan, (SCAN_KEYS,), label, 'multiplier_scan')
    rows = scan['rows']
    if not isinstance(rows, list) or not rows:
        raise LogError('%s: multiplier_scan.rows is not a non-empty list'
                       % (label,))
    samples = scan['samples']
    if not is_exact_int(samples) or samples < 1:
        raise LogError('%s: multiplier_scan.samples = %r is not a positive '
                       'exact integer' % (label, samples))
    if samples != len(rows):
        raise LogError('%s: multiplier_scan.samples = %d but %d rows are '
                       'recorded' % (label, samples, len(rows)))
    counted = {'negative_reciprocal': 0, 'positive_kosaki': 0,
               'positive_laplace': 0}
    grid = set()
    for index, row in enumerate(rows):
        spot = '%s, multiplier scan row %d' % (label, index)
        summary_keys(row, (SCAN_ROW_KEYS,), label,
                     'multiplier scan row %d' % (index,))
        nodes = watch_int(row, 'nodes', spot)
        span = watch_int(row, 'span', spot)
        if nodes not in SCAN_NODES or span not in SCAN_SPANS:
            raise LogError('%s: (nodes, span) = (%d, %d) is outside the scanned '
                           'grid %r x %r' % (spot, nodes, span, SCAN_NODES,
                                             SCAN_SPANS))
        scale = watch_number(row, 'c', spot)
        if scale not in SCAN_SCALES:
            raise LogError('%s: c = %r is not one of the scanned scale factors '
                           '%r' % (spot, scale, SCAN_SCALES))
        if (nodes, span, scale) in grid:
            raise LogError('%s: the grid point (nodes, span, c) = %r appears '
                           'twice' % (spot, (nodes, span, scale)))
        grid.add((nodes, span, scale))
        for key in ('kosaki_min_eig', 'laplace_min_eig', 'reciprocal_min_eig'):
            watch_number(row, key, spot)
        if not row['kosaki_min_eig'] > 0:
            raise LogError('%s: kosaki_min_eig = %r is not strictly positive, so '
                           'the scan cannot be quoted as positive'
                           % (spot, row['kosaki_min_eig']))
        if not row['laplace_min_eig'] > 0:
            raise LogError('%s: laplace_min_eig = %r is not strictly positive, '
                           'so the scan cannot be quoted as positive'
                           % (spot, row['laplace_min_eig']))
        if not row['reciprocal_min_eig'] < 0:
            raise LogError('%s: reciprocal_min_eig = %r is not strictly '
                           'negative, so the obstruction is not reproduced'
                           % (spot, row['reciprocal_min_eig']))
        counted['positive_kosaki'] += row['kosaki_min_eig'] > 0
        counted['positive_laplace'] += row['laplace_min_eig'] > 0
        counted['negative_reciprocal'] += row['reciprocal_min_eig'] < 0
    expected_grid = {(nodes, span, scale) for nodes in SCAN_NODES
                     for span in SCAN_SPANS for scale in SCAN_SCALES}
    if grid != expected_grid:
        raise LogError('%s: the scan covers %d of the %d pinned grid points '
                       '(missing %r)' % (label, len(grid), len(expected_grid),
                                         sorted(expected_grid - grid)))
    for key, value in counted.items():
        if not is_exact_int(scan[key]) or scan[key] != value:
            raise LogError('%s: multiplier_scan[%r] = %r, the rows give %d'
                           % (label, key, scan[key], value))


def check_left_corner_summary(corner):
    """The left-corner adoption log against the verifier's pinned table.

    Every family is a closed record; its *raw JSON key* must be the canonical
    ``n/b/lam`` of its own fields (renaming ``7/1/1`` to ``7/1/3`` is refused
    even though the values still rebuild the pinned table), no two families may
    share a semantic ``(n, b, lam)``, every shift list is strictly typed and
    strictly sorted, ``verified_shifts`` and ``open_shifts`` are disjoint and
    together give ``required_shifts``, and the rejected/missing block records
    carry their closed shapes with non-empty explanations.
    """
    label = 'solvers/left_corner_adoption.json'
    summary_keys(corner, (CORNER_KEYS,), label, 'the file')
    for key in ('lean', 'external_audit'):
        summary_flag(corner, key, label)
    if not isinstance(corner['grouping'], str) or not corner['grouping']:
        raise LogError('%s: grouping = %r is not a non-empty string'
                       % (label, corner['grouping']))
    rejected = corner['rejected']
    missing = corner['missing_raw_files']
    if not isinstance(rejected, list) or not isinstance(missing, list):
        raise LogError('%s: rejected and missing_raw_files must be lists'
                       % (label,))
    for index, item in enumerate(rejected):
        spot = '%s, rejected[%d]' % (label, index)
        summary_keys(item, (CORNER_REJECTED_KEYS,), label,
                     'rejected[%d]' % (index,))
        for key in ('n', 'b', 'j', 'k', 'low', 'variant'):
            watch_int(item, key, spot)
        if not rational_literal(item['lam'], spot, 'lam') > 0:
            raise LogError('%s: lam = %r is not strictly positive'
                           % (spot, item['lam']))
        if not isinstance(item['reason'], str) or not item['reason'].strip():
            raise LogError('%s: reason = %r is not a non-empty explanation'
                           % (spot, item['reason']))
    for index, item in enumerate(missing):
        spot = '%s, missing_raw_files[%d]' % (label, index)
        summary_keys(item, (CORNER_MISSING_KEYS,), label,
                     'missing_raw_files[%d]' % (index,))
        for key in ('n', 'b', 'j'):
            watch_int(item, key, spot)
        if not rational_literal(item['lam'], spot, 'lam') > 0:
            raise LogError('%s: lam = %r is not strictly positive'
                           % (spot, item['lam']))
        if not isinstance(item['file'], str) or not item['file']:
            raise LogError('%s: file = %r is not a non-empty file name'
                           % (spot, item['file']))
    summary = corner['summary']
    if not isinstance(summary, dict) or not summary:
        raise LogError('%s: summary is not a non-empty object' % (label,))
    rebuilt = {}
    seen_keys = {}
    for name, entry in summary.items():
        spot = '%s, summary[%r]' % (label, name)
        summary_keys(entry, (CORNER_FAMILY_KEYS,), label,
                     'summary[%r]' % (name,))
        order = watch_int(entry, 'n', spot)
        exponent = watch_int(entry, 'b', spot)
        if not isinstance(entry['lam'], str) or not entry['lam']:
            raise LogError('%s: lam = %r is not a rational string'
                           % (spot, entry['lam']))
        lam = entry['lam']
        weight = rational_literal(lam, spot, 'lam')
        if not weight > 0:
            raise LogError('%s: lam = %r is not strictly positive'
                           % (spot, lam))
        canonical = '%d/%d/%s' % (order, exponent, lam)
        if name != canonical:
            raise LogError('%s: the raw key is not the canonical %r of its own '
                           '(n, b, lam)' % (spot, canonical))
        semantic = (order, exponent, weight)
        if semantic in seen_keys:
            raise LogError('%s: the family (n, b, lam) = %r appears twice, as '
                           '%r and %r' % (spot, semantic, seen_keys[semantic],
                                          name))
        seen_keys[semantic] = name
        span = watch_int(entry, 'required_max_shift', spot)
        if span != order + 2 * exponent:
            raise LogError('%s: required_max_shift = %d, the verifier requires '
                           'n + 2b = %d' % (spot, span, order + 2 * exponent))
        required = entry['required_shifts']
        sorted_int_list(required, spot, 'required_shifts')
        if required != list(range(2, span + 1)):
            raise LogError('%s: required_shifts = %r, the verifier requires '
                           '2..%d' % (spot, required, span))
        verified = sorted_int_list(entry['verified_shifts'], spot,
                                   'verified_shifts')
        open_shifts = sorted_int_list(entry['open_shifts'], spot, 'open_shifts',
                                      allow_empty=True)
        if set(verified) & set(open_shifts):
            raise LogError('%s: a shift is both verified and open: %r'
                           % (spot, sorted(set(verified) & set(open_shifts))))
        if sorted(verified + open_shifts) != required:
            raise LogError('%s: verified_shifts plus open_shifts are not '
                           'required_shifts = %r' % (spot, required))
        rebuilt.setdefault(order, {})['%d/%s' % (exponent, lam)] = {
            'required_max_shift': span,
            'verified_shifts': verified,
            'open_shifts': open_shifts}
    if rebuilt != verifier.LEFT_CORNER_FAMILIES:
        raise LogError('%s: the adopted left-corner families differ from the '
                       'verifier table: %r vs %r'
                       % (label, rebuilt, verifier.LEFT_CORNER_FAMILIES))


def watch_number(entry, key, where):
    """A finite JSON number (int or float) out of a search log."""
    value = entry.get(key)
    if type(value) is bool or not isinstance(value, (int, float)):
        raise LogError('%s: %s = %r is not a number' % (where, key, value))
    if isinstance(value, float) and not math.isfinite(value):
        raise LogError('%s: %s = %r is not finite' % (where, key, value))
    return value


def watch_int(entry, key, where):
    value = entry.get(key)
    if not is_exact_int(value):
        raise LogError('%s: %s = %r is not an exact integer'
                       % (where, key, value))
    return value


def watch_bool(entry, key, where):
    value = entry.get(key)
    if type(value) is not bool:
        raise LogError('%s: %s = %r is not a boolean' % (where, key, value))
    return value


def watch_rational(entry, key, where):
    value = entry.get(key)
    if not isinstance(value, str):
        raise LogError('%s: %s = %r is not a rational string'
                       % (where, key, value))
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError, TypeError):
        raise LogError('%s: %s = %r is not a rational literal'
                       % (where, key, value))


L_DIGEST = re.compile(r'^[0-9a-f]{64}$')


def watch_entries(point, where):
    """The nine real entries of L that, with (x1, x2), fix B = L L^dagger."""
    entries = point.get('L_entries')
    if not isinstance(entries, list) or len(entries) != WATCH_L_ENTRIES:
        raise LogError('%s: L_entries = %r is not the nine real entries of L'
                       % (where, entries))
    for entry in entries:
        if type(entry) is bool or not isinstance(entry, (int, float)) \
                or not math.isfinite(float(entry)):
            raise LogError('%s: L_entries carries the non-finite or non-numeric '
                           'entry %r' % (where, entry))
    return entries


def watch_point_key(x1, x2, entries):
    """The point identity ``corner_watch.py`` deduplicates on: (x1, x2, *L)."""
    return (x1, x2) + tuple(entries)


def watch_digest(entries):
    """The exact L-matrix digest of ``corner_watch.matrix_digest``."""
    text = ';'.join('%d/%d' % (value.numerator, value.denominator)
                    for value in (Fraction(float(item)) for item in entries))
    return hashlib.sha256(text.encode('ascii')).hexdigest()


def watch_ratio(x1, x2):
    """rho recomputed exactly from the sorted spectrum (x1^5, x2^5, 1).

    The same normalisation as ``corner_watch.exact_spectrum_ratio``: the corner
    is a statement about the multiset of levels, so the exact check sorts them.
    """
    levels = sorted((x1 ** 5, x2 ** 5, Fraction(1)))
    return (levels[1] - levels[0]) / (levels[2] - levels[0])


def watch_float_ratio(x1, x2):
    """rho recomputed in floating point, as ``corner_watch.spectrum_ratio``.

    The trials of the optimiser are floating-point points; their stored ratio
    is the one this function returns, computed from the same sorted levels.
    """
    levels = sorted((x1 ** 5, x2 ** 5, 1.0))
    return (levels[1] - levels[0]) / (levels[2] - levels[0])


def watch_digest_field(entry, where):
    digest = entry.get('L_digest')
    if not isinstance(digest, str) or not L_DIGEST.match(digest):
        raise LogError('%s: L_digest = %r is not a sha256 hex digest'
                       % (where, digest))
    return digest


def watch_vector(entry, where, key, length):
    """A ``[x1, x2, 1]`` style vector of exact rational strings."""
    vector = entry.get(key)
    if not isinstance(vector, list) or len(vector) != length:
        raise LogError('%s: %s = %r is not a %d-element vector'
                       % (where, key, vector, length))
    return [rational_literal(item, where, '%s[%d]' % (key, index))
            for index, item in enumerate(vector)]


# --------------------------------------------------------------------------
# the exact rational defect of a recorded corner point (pure stdlib)
#
# ``corner_watch.py`` re-evaluates every recorded point in exact rational
# arithmetic; the evaluator below is that same computation, restated here so
# that this report recomputes the numbers it quotes instead of reading them
# back.  ``corner_watch.py`` imports numpy and scipy at module level, and this
# file stays pure stdlib, so the arithmetic is carried over rather than
# imported: ``B = L L^dagger`` from the nine stored real entries of ``L`` and
# the defect ``W_{n,5}(diag(x^5), B) - Tr((diag(x^n) B)^5)`` from the spectrum
# ``x = (x1, x2, 1)``.
# --------------------------------------------------------------------------

class GaussianRational:
    """a + b i with a, b rational; only the operations the defect needs."""

    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = _as_gaussian(other)
        return GaussianRational(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __sub__(self, other):
        other = _as_gaussian(other)
        return GaussianRational(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        other = _as_gaussian(other)
        return GaussianRational(self.a * other.a - self.b * other.b,
                                self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = GaussianRational(1)
        base = self
        while exponent:
            if exponent & 1:
                result = result * base
            exponent >>= 1
            if exponent:
                base = base * base
        return result

    def conj(self):
        return GaussianRational(self.a, -self.b)

    @property
    def real(self):
        return self.a


def _as_gaussian(value):
    return value if isinstance(value, GaussianRational) else GaussianRational(value)


def _gaussian_sum(values):
    total = None
    for value in values:
        total = value if total is None else total + value
    return total if total is not None else GaussianRational(0)


def _trace_of_power(A, B, m):
    """Re Tr((diag(A) B)^m) for a diagonal A and a 3x3 B."""
    size = len(A)
    product_matrix = [[A[i] * B[i][j] if i == j else B[i][j] * A[i]
                       for j in range(size)] for i in range(size)]
    result = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    for _ in range(m):
        result = [[_gaussian_sum(result[i][k] * product_matrix[k][j]
                                 for k in range(size))
                   for j in range(size)] for i in range(size)]
    return _gaussian_sum(result[i][i] for i in range(size))


def _truncated_multiply(left, right, size, m):
    out = [[[0 for _ in range(m + 1)] for _ in range(size)]
           for _ in range(size)]
    for i in range(size):
        for j in range(size):
            row = out[i][j]
            for k in range(size):
                a, b = left[i][k], right[k][j]
                for p in range(m + 1):
                    if not a[p]:
                        continue
                    for q in range(m + 1 - p):
                        if b[q]:
                            row[p + q] = row[p + q] + a[p] * b[q]
    return out


def _truncated_power(A, B, N, m):
    """Coefficients c_0..c_m of (diag(A) + t B)^N, as 3x3 matrices."""
    size = len(A)
    identity = [[1 if i == j else 0 for j in range(size)]
                for i in range(size)]
    X = [[[A[i] if (i == j and k == 0) else (B[i][j] if k == 1 else 0)
           for k in range(m + 1)] for j in range(size)] for i in range(size)]
    result = [[[identity[i][j] if k == 0 else 0 for k in range(m + 1)]
               for j in range(size)] for i in range(size)]
    power = X
    exponent = N
    while exponent:
        if exponent & 1:
            result = _truncated_multiply(result, power, size, m)
        exponent >>= 1
        if exponent:
            power = _truncated_multiply(power, power, size, m)
    return result


def _exact_defect(levels, B, n, m=5):
    """D = W_{n,m}(diag(x^5), B) - Tr((diag(x^n) B)^m), exactly."""
    N = n + m
    coefficients = _truncated_power([value ** 5 for value in levels], B, N, m)
    word = _gaussian_sum(coefficients[i][i][m] for i in range(3))
    average = word.real / math.comb(N, m)
    target = _trace_of_power([value ** n for value in levels], B, m)
    return average - target.real


_EXACT_DEFECT_CACHE = {}


def corner_defect(x1, x2, entries, n):
    """The exact defect of the binary-float point itself; nothing is rounded.

    ``Fraction(float)`` is the exact binary value, so the point whose floating
    defect the optimiser saw is the point whose sign is computed here.  The
    result is memoised on the complete parameter tuple: the eight endpoints
    and the twenty nearest-to-zero extremes are points of the negative set as
    well, and each distinct point is evaluated once.
    """
    key = (float(x1), float(x2), tuple(entries), n)
    if key in _EXACT_DEFECT_CACHE:
        return _EXACT_DEFECT_CACHE[key]
    q = [Fraction(float(value)) for value in entries]
    L = [[GaussianRational(q[0]), GaussianRational(0), GaussianRational(0)],
         [GaussianRational(q[1], q[2]), GaussianRational(q[3]),
          GaussianRational(0)],
         [GaussianRational(q[4], q[5]), GaussianRational(q[6], q[7]),
          GaussianRational(q[8])]]
    B = [[_gaussian_sum(L[i][k] * L[j][k].conj() for k in range(3))
          for j in range(3)] for i in range(3)]
    levels = [GaussianRational(Fraction(float(x1))),
              GaussianRational(Fraction(float(x2))),
              GaussianRational(1)]
    value = _exact_defect(levels, B, n)
    _EXACT_DEFECT_CACHE[key] = value
    return value


def check_corner_watch(watch):
    """Validate the WP-5A4 counterexample watch before it is quoted.

    The watch is numerical evidence, not an exact certificate, so the file is
    read as strict JSON and its internal arithmetic is *recomputed*: every
    recorded point is deduplicated on the identity key ``corner_watch.py``
    itself uses -- ``(x1, x2, L_11, L_22, L_33, Re L_21, Im L_21, Re L_31,
    Im L_31, Re L_32, Im L_32)`` -- every stored ``rho`` is re-derived from the
    exact sorted spectrum, every ``L_digest`` is recomputed from the stored
    matrix, the endpoint overlap with the floating-point negative set is
    recomputed with the same key, and the rho extrema, the exact check counts,
    the sign tallies and the scan range are compared with the recorded ones.
    A missing file, a flipped endpoint sign, a zeroed count, a duplicated
    negative or endpoint, a rewritten ``x1`` or a certified counterexample is a
    hard error: this report never states "no counterexample is certified" over
    evidence it has not re-derived.
    """
    label = 'counterexample_watch/corner_watch_results.json'
    summary_keys(watch, (WATCH_KEYS,), label, 'the file')
    if watch_bool(watch, 'certified_counterexample', label):
        raise LogError('%s certifies a counterexample: a zero-counterexample '
                       'report cannot be assembled from it' % (label,))
    for key in ('lean', 'external_audit'):
        summary_flag(watch, key, label)
    for key in ('exact_policy', 'parameterisation', 'note', 'size_policy'):
        if not isinstance(watch[key], str) or not watch[key]:
            raise LogError('%s: %s = %r is not a non-empty string'
                           % (label, key, watch[key]))
    if watch['upper'] != WATCH_UPPER:
        raise LogError('%s: upper = %r, the only scanned corner is %r'
                       % (label, watch['upper'], WATCH_UPPER))
    upper = Fraction(WATCH_UPPER)
    targets = watch['targets']
    if not isinstance(targets, list) or len(targets) != len(WATCH_GROUPS):
        raise LogError('%s: targets is not the %d extension groups'
                       % (label, len(WATCH_GROUPS)))
    total = watch_int(watch, 'total_top8_endpoints_rechecked', label)
    endpoints_total = 0
    exact_total = 0
    overlaps = {}
    for position, target in enumerate(targets):
        spot = '%s, target %d' % (label, position)
        summary_keys(target, (WATCH_TARGET_KEYS,), label,
                     'target %d' % (position,))
        order = watch_int(target, 'n', spot)
        if order in overlaps:
            raise LogError('%s: group n = %d appears twice' % (spot, order))
        if order not in WATCH_GROUPS:
            raise LogError('%s: n = %d is not an extension group of the '
                           'verifier (%r)' % (spot, order, list(WATCH_GROUPS)))
        if watch_int(target, 'm', spot) != WATCH_GROUP_M[order]:
            raise LogError('%s: (m, n) = (%r, %d), the scanned group is (%d, %d)'
                           % (spot, target.get('m'), order,
                              WATCH_GROUP_M[order], order))
        if watch_bool(target, 'certified_counterexample', spot):
            raise LogError('%s certifies a counterexample: the report cannot '
                           'claim that none was found' % (spot,))
        if target['corner'] != WATCH_CORNER:
            raise LogError('%s: corner = %r, expected the closed interval %r'
                           % (spot, target['corner'], WATCH_CORNER))
        if not watch_bool(target, 'corner_respected_exactly', spot):
            raise LogError('%s: the search left the corner' % (spot,))
        for key in ('exact_corner_violations', 'float_rho_above_upper',
                    'exact_negatives'):
            if watch_int(target, key, spot) != 0:
                raise LogError('%s: %s = %r, the corner claim needs 0'
                               % (spot, key, target.get(key)))
        if not watch_bool(target, 'all_float_negatives_strictly_positive', spot):
            raise LogError('%s: an exact recheck is not strictly positive'
                           % (spot,))
        if not watch_bool(target, 'top8_endpoints_strictly_positive', spot):
            raise LogError('%s: an endpoint recheck is not strictly positive'
                           % (spot,))
        if watch_int(target, 'exact_checks', spot) < 1:
            raise LogError('%s: exact_checks = %r is not positive'
                           % (spot, target.get('exact_checks')))

        # ---- the optimiser's own trials ------------------------------------
        trials = target['trials']
        if not isinstance(trials, list) or not trials:
            raise LogError('%s: trials is not a non-empty list' % (spot,))
        starts = watch_int(target, 'starts', spot)
        if starts != len(trials) or starts < 1:
            raise LogError('%s: starts = %r for %d recorded trials'
                           % (spot, starts, len(trials)))
        seen_trials = set()
        values = []
        for index, trial in enumerate(trials):
            item = '%s, trial %d' % (spot, index)
            summary_keys(trial, (WATCH_TRIAL_KEYS,), label,
                         'target %d trial %d' % (position, index))
            number = watch_int(trial, 'trial', item)
            if number in seen_trials:
                raise LogError('%s: trial index %d appears twice'
                               % (item, number))
            seen_trials.add(number)
            rho = watch_number(trial, 'rho', item)
            x1 = watch_number(trial, 'x1', item)
            x2 = watch_number(trial, 'x2', item)
            # rho is a stored parameter, so it is not taken on trust: it is
            # recomputed from the recorded spectrum with the same normalisation
            # as ``corner_watch.spectrum_ratio`` (sorted x1^5, x2^5 and 1) and
            # the two have to agree.  A trial whose (x1, x2) no longer gives
            # its stored ratio -- or whose ratio has left [0, 1/16] -- cannot
            # be quoted as a corner-respecting trial.
            recomputed = watch_float_ratio(x1, x2)
            if not math.isfinite(recomputed) \
                    or abs(recomputed - rho) > WATCH_RHO_TOLERANCE:
                raise LogError('%s: rho = %r, the recorded spectrum (%r, %r) '
                               'gives %r' % (item, rho, x1, x2, recomputed))
            if not 0.0 <= rho <= float(upper) + WATCH_RHO_TOLERANCE:
                raise LogError('%s: rho = %r leaves the corner [0, %s]'
                               % (item, rho, WATCH_UPPER))
            values.append(watch_number(trial, 'value', item))
        # The start indices are exactly the trials 0..starts-1: the list is
        # ordered by value, so its indices form a permutation of that range,
        # never a longer list and never a relabelled one.  A trial index outside
        # the range -- even one carried consistently through the endpoints --
        # is refused.
        if sorted(seen_trials) != list(range(starts)):
            raise LogError('%s: the trial indices are %r, not the starts 0..%d'
                           % (spot, sorted(seen_trials), starts - 1))
        if values != sorted(values):
            raise LogError('%s: the trials are not sorted by their value'
                           % (spot,))
        if watch_number(target, 'best_float', spot) != values[0]:
            raise LogError('%s: best_float = %r, the trials give %r'
                           % (spot, target.get('best_float'), values[0]))
        if watch_number(target, 'best_rho', spot) != trials[0]['rho']:
            raise LogError('%s: best_rho = %r, the best trial gives %r'
                           % (spot, target.get('best_rho'), trials[0]['rho']))
        if watch_number(target, 'worst_float', spot) != values[-1]:
            raise LogError('%s: worst_float = %r, the trials give %r'
                           % (spot, target.get('worst_float'), values[-1]))
        max_float_rho = watch_number(target, 'max_float_rho', spot)
        if not max(trial['rho'] for trial in trials) <= max_float_rho \
                <= float(upper):
            raise LogError('%s: max_float_rho = %r does not bound the recorded '
                           'trials inside the corner' % (spot, max_float_rho))

        # ---- the eight lowest endpoints, rechecked one by one ---------------
        endpoints = target['top8_endpoints']
        if not isinstance(endpoints, list) \
                or len(endpoints) != WATCH_ENDPOINTS_PER_GROUP:
            raise LogError('%s: top8_endpoints is not the %d rechecked '
                           'endpoints' % (spot, WATCH_ENDPOINTS_PER_GROUP))
        if watch_int(target, 'top8_endpoints_rechecked', spot) != len(endpoints):
            raise LogError('%s: top8_endpoints_rechecked = %r for %d recorded '
                           'endpoints' % (spot,
                                          target.get('top8_endpoints_rechecked'),
                                          len(endpoints)))
        endpoint_keys = set()
        endpoint_lookup = {}
        endpoint_values = []
        endpoint_rhos = []
        for index, endpoint in enumerate(endpoints):
            item = '%s, endpoint %d' % (spot, index)
            summary_keys(endpoint, (WATCH_ENDPOINT_KEYS,), label,
                         'target %d endpoint %d' % (position, index))
            if watch_int(endpoint, 'rank', item) != index + 1:
                raise LogError('%s: rank = %r, the endpoints are recorded in '
                               'ranking order' % (item, endpoint.get('rank')))
            number = watch_int(endpoint, 'trial', item)
            if number != trials[index]['trial']:
                raise LogError('%s: trial = %d, but the %d-th smallest trial is '
                               '%d' % (item, number, index + 1,
                                       trials[index]['trial']))
            float_value = watch_number(endpoint, 'float_value', item)
            if float_value != trials[index]['value']:
                raise LogError('%s: float_value = %r, the %d-th smallest trial '
                               'records %r' % (item, float_value, index + 1,
                                               trials[index]['value']))
            if endpoint.get('in_corner') is not True:
                raise LogError('%s: in_corner = %r'
                               % (item, endpoint.get('in_corner')))
            vector = watch_vector(endpoint, item, 'x', 3)
            if vector[2] != 1:
                raise LogError('%s: x = %r does not end in the level 1'
                               % (item, endpoint.get('x')))
            x1, x2 = vector[0], vector[1]
            if x1 != Fraction(float(trials[index]['x1'])) \
                    or x2 != Fraction(float(trials[index]['x2'])):
                raise LogError('%s: x = %r is not the exact value of the trial '
                               'spectrum (%r, %r)'
                               % (item, endpoint.get('x'),
                                  trials[index]['x1'], trials[index]['x2']))
            levels = watch_vector(endpoint, item, 'levels', 3)
            if levels != [x1 ** 5, x2 ** 5, Fraction(1)]:
                raise LogError('%s: levels = %r is not (x1^5, x2^5, 1) of the '
                               'recorded point' % (item, endpoint.get('levels')))
            rho = watch_ratio(x1, x2)
            if watch_rational(endpoint, 'rho', item) != rho:
                raise LogError('%s: rho = %r, the point gives %s'
                               % (item, endpoint.get('rho'), rho))
            if not Fraction(0) <= rho <= upper:
                raise LogError('%s: rho = %s leaves the corner [0, %s]'
                               % (item, rho, upper))
            value = watch_rational(endpoint, 'exact_value', item)
            if not value > 0:
                raise LogError('%s: exact_value = %s is not strictly positive; '
                               'the report cannot claim no counterexample'
                               % (item, value))
            if endpoint.get('exact_sign') != _sign_label(value):
                raise LogError('%s: exact_sign = %r contradicts the exact value '
                               '%s' % (item, endpoint.get('exact_sign'), value))
            entries = watch_entries(endpoint, item)
            if watch_digest_field(endpoint, item) != watch_digest(entries):
                raise LogError('%s: L_digest = %r is not the digest of the '
                               'recorded L matrix' % (item,
                                                      endpoint.get('L_digest')))
            # The quoted exact value is recomputed from the recorded point
            # itself -- (x1, x2) and the nine real entries of L -- so a value
            # replaced by a well-formed but different rational ("1"), even one
            # with matching digit counts, is refused here.
            recomputed = corner_defect(float(x1), float(x2), entries, order)
            if recomputed != value:
                raise LogError('%s: exact_value = %s, the exact rational defect '
                               'of the recorded point is %s'
                               % (item, value, recomputed))
            if not recomputed > 0:
                raise LogError('%s: the recomputed exact defect %s is not '
                               'strictly positive' % (item, recomputed))
            key = watch_point_key(float(x1), float(x2), entries)
            if key in endpoint_keys:
                raise LogError('%s: the endpoint repeats an earlier '
                               'parameter tuple' % (item,))
            endpoint_keys.add(key)
            endpoint_lookup[key] = endpoint
            endpoint_values.append(value)
            endpoint_rhos.append(rho)
        pinned_min = watch_rational(target, 'top8_endpoints_min_exact_value',
                                    spot)
        if pinned_min != min(endpoint_values):
            raise LogError('%s: top8_endpoints_min_exact_value = %s, the '
                           'endpoints give %s' % (spot, pinned_min,
                                                  min(endpoint_values)))

        # ---- every distinct floating-point negative, rechecked -------------
        points = target['float_negative_points']
        distinct = watch_int(target, 'distinct_float_negatives', spot)
        checked = watch_int(target, 'all_float_negatives_rechecked', spot)
        raw = watch_int(target, 'float_negatives', spot)
        by_spectrum = watch_int(target, 'float_negatives_distinct_by_spectrum',
                                spot)
        if not isinstance(points, list) or len(points) != distinct:
            raise LogError('%s: float_negative_points carries %r entries for %d '
                           'distinct negatives'
                           % (spot, len(points) if isinstance(points, list)
                              else points, distinct))
        if checked != distinct:
            raise LogError('%s: all_float_negatives_rechecked = %d, but %d '
                           'distinct negatives are recorded'
                           % (spot, checked, distinct))
        if not 1 <= by_spectrum <= distinct <= raw:
            raise LogError('%s: the counts float_negatives = %d, '
                           'distinct_float_negatives = %d and '
                           'float_negatives_distinct_by_spectrum = %d are not '
                           'nested' % (spot, raw, distinct, by_spectrum))
        negative_keys = set()
        negative_lookup = {}
        negative_rhos = []
        spectra = set()
        for index, point in enumerate(points):
            item = '%s, float negative %d' % (spot, index)
            summary_keys(point, (WATCH_NEGATIVE_KEYS,), label,
                         'target %d float negative %d' % (position, index))
            # The trial field is an exact integer in the start range: a
            # negative attributed to a trial that never ran (-1, starts, a
            # boolean or a float) is refused before its point is re-derived.
            negative_trial = watch_int(point, 'trial', item)
            if not 0 <= negative_trial < starts:
                raise LogError('%s: trial = %d is not one of the starts 0..%d'
                               % (item, negative_trial, starts - 1))
            if point.get('origin') != 'optimiser':
                raise LogError('%s: origin = %r is not the optimiser'
                               % (item, point.get('origin')))
            x1 = watch_number(point, 'x1', item)
            x2 = watch_number(point, 'x2', item)
            rho = watch_ratio(Fraction(x1), Fraction(x2))
            if watch_rational(point, 'rho', item) != rho:
                raise LogError('%s: rho = %r, the point gives %s'
                               % (item, point.get('rho'), rho))
            if not Fraction(0) <= rho <= upper:
                raise LogError('%s: rho = %s leaves the corner [0, %s]'
                               % (item, rho, upper))
            if not watch_number(point, 'float_value', item) < 0:
                raise LogError('%s: float_value = %r is not a floating-point '
                               'negative' % (item, point.get('float_value')))
            if point.get('exact_sign') != 'positive':
                raise LogError('%s: exact_sign = %r; every recheck must be '
                               'strictly positive' % (item, point.get('exact_sign')))
            for key in ('exact_numerator_digits', 'exact_denominator_digits'):
                if watch_int(point, key, item) < 1:
                    raise LogError('%s: %s = %r is not a positive digit count'
                                   % (item, key, point.get(key)))
            entries = watch_entries(point, item)
            # The independently recomputed exact defect must be strictly
            # positive and must agree with the recorded sign and with the
            # digit counts of the exact value the optimiser reported.  A point
            # whose L matrix was zeroed while its sign stayed "positive" is
            # refused here, whatever the stored sign and digest say.
            recomputed = corner_defect(x1, x2, entries, order)
            if not recomputed > 0:
                raise LogError('%s: the recomputed exact defect %s is not '
                               'strictly positive' % (item, recomputed))
            if _sign_label(recomputed) != point.get('exact_sign'):
                raise LogError('%s: exact_sign = %r, the recomputed exact '
                               'defect %s has sign %r'
                               % (item, point.get('exact_sign'), recomputed,
                                  _sign_label(recomputed)))
            if len(str(recomputed.numerator)) \
                    != watch_int(point, 'exact_numerator_digits', item) \
                    or len(str(recomputed.denominator)) \
                    != watch_int(point, 'exact_denominator_digits', item):
                raise LogError('%s: the recomputed exact defect %s carries '
                               '(%d, %d) digits, the record states (%r, %r)'
                               % (item, recomputed,
                                  len(str(recomputed.numerator)),
                                  len(str(recomputed.denominator)),
                                  point.get('exact_numerator_digits'),
                                  point.get('exact_denominator_digits')))
            key = watch_point_key(x1, x2, entries)
            if key in negative_keys:
                raise LogError('%s: the point repeats an earlier (x1, x2, *L) '
                               'tuple; %d distinct negatives cannot carry a '
                               'duplicate' % (item, distinct))
            negative_keys.add(key)
            negative_lookup[key] = point
            negative_rhos.append(rho)
            spectra.add((round(x1, 12), round(x2, 12)))
        if by_spectrum != len(spectra):
            raise LogError('%s: float_negatives_distinct_by_spectrum = %d, the '
                           'distinct records carry %d distinct (x1, x2) '
                           'spectra' % (spot, by_spectrum, len(spectra)))

        signs = target['float_negative_exact_signs']
        summary_keys(signs, (WATCH_SIGNS_KEYS,), label,
                     'target %d float_negative_exact_signs' % (position,))
        for key in sorted(WATCH_SIGNS_KEYS):
            watch_int(signs, key, spot)
        if signs['negative'] or signs['zero']:
            raise LogError('%s: float_negative_exact_signs = %r carries a '
                           'non-positive exact sign' % (spot, signs))
        if signs['positive'] != len(points):
            raise LogError('%s: float_negative_exact_signs[positive] = %d for '
                           '%d rechecked points'
                           % (spot, signs['positive'], len(points)))
        if watch_int(target, 'exact_checks', spot) != len(points) + len(endpoints):
            raise LogError('%s: exact_checks = %r, but %d negatives plus %d '
                           'endpoints were rechecked'
                           % (spot, target.get('exact_checks'), len(points),
                              len(endpoints)))
        exact_total += len(points) + len(endpoints)

        # ---- the points closest to zero, quoted verbatim --------------------
        extremes = target['float_negative_extremes']
        if not isinstance(extremes, list) or not extremes:
            raise LogError('%s: float_negative_extremes is not a non-empty list'
                           % (spot,))
        if len(extremes) != WATCH_EXTREMES:
            raise LogError('%s: float_negative_extremes carries %d entries, '
                           'the %d points closest to zero are quoted'
                           % (spot, len(extremes), WATCH_EXTREMES))
        if len(extremes) > distinct:
            raise LogError('%s: %d extremes for %d distinct negatives'
                           % (spot, len(extremes), distinct))
        magnitudes = []
        exact_values = []
        extreme_keys = set()
        extreme_lookup = {}
        first_vector = None
        for index, extreme in enumerate(extremes):
            item = '%s, extreme %d' % (spot, index)
            summary_keys(extreme, (WATCH_EXTREME_KEYS,), label,
                         'target %d extreme %d' % (position, index))
            # An extreme is a point of the optimiser's negative set, so its
            # trial field is an exact integer in the start range, exactly as
            # for a recorded negative.
            trial = watch_int(extreme, 'trial', item)
            if not 0 <= trial < starts:
                raise LogError('%s: trial = %d is not one of the starts 0..%d'
                               % (item, trial, starts - 1))
            if extreme.get('origin') != 'optimiser':
                raise LogError('%s: origin = %r is not the optimiser'
                               % (item, extreme.get('origin')))
            entries = watch_entries(extreme, item)
            vector = watch_vector(extreme, item, 'x', 3)
            if vector[2] != 1:
                raise LogError('%s: x = %r does not end in the level 1'
                               % (item, extreme.get('x')))
            ratio = watch_ratio(vector[0], vector[1])
            if watch_rational(extreme, 'rho', item) != ratio:
                raise LogError('%s: rho = %r, the point gives %s'
                               % (item, extreme.get('rho'), ratio))
            if not Fraction(0) <= ratio <= upper:
                raise LogError('%s: rho = %s leaves the corner [0, %s]'
                               % (item, ratio, upper))
            digest = watch_digest_field(extreme, item)
            if digest != watch_digest(entries):
                raise LogError('%s: L_digest = %r is not the digest of the '
                               'recorded L matrix' % (item,
                                                      extreme.get('L_digest')))
            value = watch_rational(extreme, 'exact_value', item)
            if not value > 0:
                raise LogError('%s: exact_value is not strictly positive'
                               % (item,))
            if extreme.get('exact_sign') != _sign_label(value):
                raise LogError('%s: exact_sign = %r contradicts the exact value '
                               '%s' % (item, extreme.get('exact_sign'), value))
            # The verbatim quote is the recomputed defect of the same point.
            recomputed = corner_defect(float(vector[0]), float(vector[1]),
                                       entries, order)
            if recomputed != value:
                raise LogError('%s: exact_value = %s, the exact rational defect '
                               'of the recorded point is %s'
                               % (item, value, recomputed))
            float_value = watch_number(extreme, 'float_value', item)
            # Every entry is bound to one recorded negative by the complete
            # parameter tuple, and the binding is checked field by field: the
            # trial, the float value, the ratio, the L digest, the exact sign
            # and the digit counts of the quoted exact value must all be the
            # negative's own.
            key = watch_point_key(float(vector[0]), float(vector[1]), entries)
            if key in extreme_keys:
                raise LogError('%s: the extreme repeats an earlier parameter '
                               'tuple' % (item,))
            extreme_keys.add(key)
            negative = negative_lookup.get(key)
            if negative is None:
                raise LogError('%s: the extreme is not one of the recorded '
                               'distinct floating-point negatives' % (item,))
            if negative['trial'] != trial \
                    or negative['float_value'] != float_value:
                raise LogError('%s: (trial, float_value) = (%d, %r), the '
                               'recorded negative gives (%r, %r)'
                               % (item, trial, float_value,
                                  negative['trial'], negative['float_value']))
            if watch_rational(negative, 'rho', item) != ratio:
                raise LogError('%s: rho = %s, the recorded negative gives %s'
                               % (item, ratio, negative.get('rho')))
            if negative.get('exact_sign') != extreme.get('exact_sign'):
                raise LogError('%s: exact_sign = %r, the recorded negative '
                               'gives %r' % (item, extreme.get('exact_sign'),
                                             negative.get('exact_sign')))
            if len(str(value.numerator)) \
                    != watch_int(negative, 'exact_numerator_digits', item) \
                    or len(str(value.denominator)) \
                    != watch_int(negative, 'exact_denominator_digits', item):
                raise LogError('%s: exact_value = %s carries (%d, %d) digits, '
                               'the recorded negative gives (%d, %d)'
                               % (item, value, len(str(value.numerator)),
                                  len(str(value.denominator)),
                                  negative['exact_numerator_digits'],
                                  negative['exact_denominator_digits']))
            if index == 0:
                first_vector = vector
            extreme_lookup[key] = extreme
            energies = abs(value)
            magnitudes.append(energies)
            exact_values.append(value)
        if magnitudes != sorted(magnitudes) or exact_values != sorted(exact_values):
            raise LogError('%s: float_negative_extremes is not ordered by '
                           'distance to zero' % (spot,))
        least = watch_rational(target, 'float_negative_min_exact_value', spot)
        if not least > 0:
            raise LogError('%s: float_negative_min_exact_value is not strictly '
                           'positive' % (spot,))
        if min(magnitudes) != least:
            raise LogError('%s: float_negative_min_exact_value = %s, the kept '
                           'extremes give %s' % (spot, least, min(magnitudes)))
        if exact_values[0] != least:
            raise LogError('%s: float_negative_min_exact_value = %s is not the '
                           'first extreme %s' % (spot, least, exact_values[0]))
        # ---- every endpoint that is also a recorded negative or extreme -----
        # The two layers quote the same point twice; the quotes have to be the
        # same quote.  A numerator nudged by +2 that keeps its digit count, a
        # rewritten float value, a shifted trial or a different L digest is
        # refused here.
        for key in sorted(endpoint_lookup):
            endpoint = endpoint_lookup[key]
            item = '%s, endpoint trial %d' % (spot, endpoint['trial'])
            neighbour = negative_lookup.get(key)
            if neighbour is not None:
                value = watch_rational(endpoint, 'exact_value', item)
                if neighbour['trial'] != endpoint['trial'] \
                        or neighbour['float_value'] != endpoint['float_value']:
                    raise LogError('%s: the endpoint and the recorded negative '
                                   'disagree on (trial, float_value): (%r, %r) '
                                   'against (%r, %r)'
                                   % (item, endpoint['trial'],
                                      endpoint['float_value'],
                                      neighbour['trial'],
                                      neighbour['float_value']))
                if watch_rational(neighbour, 'rho', item) \
                        != watch_rational(endpoint, 'rho', item):
                    raise LogError('%s: the endpoint rho %r and the negative '
                                   'rho %r disagree'
                                   % (item, endpoint['rho'], neighbour['rho']))
                if watch_digest(neighbour['L_entries']) \
                        != watch_digest_field(endpoint, item):
                    raise LogError('%s: the endpoint L_digest and the negative '
                                   'L_entries disagree' % (item,))
                if neighbour['exact_sign'] != endpoint['exact_sign']:
                    raise LogError('%s: the endpoint exact_sign %r and the '
                                   'negative exact_sign %r disagree'
                                   % (item, endpoint['exact_sign'],
                                      neighbour['exact_sign']))
                if len(str(value.numerator)) \
                        != neighbour['exact_numerator_digits'] \
                        or len(str(value.denominator)) \
                        != neighbour['exact_denominator_digits']:
                    raise LogError('%s: the endpoint exact_value carries (%d, '
                                   '%d) digits, the negative (%d, %d)'
                                   % (item, len(str(value.numerator)),
                                      len(str(value.denominator)),
                                      neighbour['exact_numerator_digits'],
                                      neighbour['exact_denominator_digits']))
            quoted = extreme_lookup.get(key)
            if quoted is not None:
                if quoted['trial'] != endpoint['trial'] \
                        or quoted['float_value'] != endpoint['float_value']:
                    raise LogError('%s: the endpoint and the extreme disagree '
                                   'on (trial, float_value): (%r, %r) against '
                                   '(%r, %r)'
                                   % (item, endpoint['trial'],
                                      endpoint['float_value'],
                                      quoted['trial'], quoted['float_value']))
                if quoted['exact_value'] != endpoint['exact_value']:
                    raise LogError('%s: exact_value = %r, the extreme quotes '
                                   '%r' % (item, endpoint['exact_value'],
                                           quoted['exact_value']))
                if quoted['rho'] != endpoint['rho']:
                    raise LogError('%s: the endpoint rho %r and the extreme '
                                   'rho %r disagree'
                                   % (item, endpoint['rho'], quoted['rho']))
                if quoted['L_digest'] != endpoint['L_digest']:
                    raise LogError('%s: the endpoint L_digest %r and the '
                                   'extreme L_digest %r disagree'
                                   % (item, endpoint['L_digest'],
                                      quoted['L_digest']))
                if quoted['exact_sign'] != endpoint['exact_sign']:
                    raise LogError('%s: the endpoint exact_sign %r and the '
                                   'extreme exact_sign %r disagree'
                                   % (item, endpoint['exact_sign'],
                                      quoted['exact_sign']))
                if watch_vector(quoted, item, 'x', 3) \
                        != watch_vector(endpoint, item, 'x', 3):
                    raise LogError('%s: the endpoint x and the extreme x '
                                   'disagree' % (item,))
        min_point = target['float_negative_min_exact_point']
        item = '%s, float_negative_min_exact_point' % (spot,)
        summary_keys(min_point, (WATCH_MIN_POINT_KEYS,), label,
                     'target %d float_negative_min_exact_point' % (position,))
        min_trial = watch_int(min_point, 'trial', item)
        if not 0 <= min_trial < starts:
            raise LogError('%s: trial = %d is not one of the starts 0..%d'
                           % (item, min_trial, starts - 1))
        min_float = watch_number(min_point, 'float_value', item)
        min_x1 = watch_number(min_point, 'x1', item)
        min_x2 = watch_number(min_point, 'x2', item)
        # The recorded minimum is the first extreme -- the point closest to
        # zero of the whole negative set -- and not, say, the second smallest.
        if min_trial != extremes[0]['trial'] \
                or min_float != extremes[0]['float_value']:
            raise LogError('%s: (trial, float_value) = (%d, %r), the closest '
                           'extreme is (%r, %r)'
                           % (item, min_trial, min_float,
                              extremes[0]['trial'], extremes[0]['float_value']))
        if float(first_vector[0]) != min_x1 \
                or float(first_vector[1]) != min_x2:
            raise LogError('%s: (x1, x2) = (%r, %r), the closest extreme is '
                           '(%r, %r)'
                           % (item, min_x1, min_x2, float(first_vector[0]),
                              float(first_vector[1])))
        matches = [point for point in points
                   if point['trial'] == min_point['trial']
                   and point['float_value'] == min_point['float_value']
                   and point['x1'] == min_point['x1']
                   and point['x2'] == min_point['x2']
                   and watch_digest(point['L_entries'])
                   == watch_digest_field(min_point, item)]
        if len(matches) != 1:
            raise LogError('%s: the minimum exact point matches %d of the '
                           'recorded negatives by trial, spectrum, float value '
                           'and L digest' % (item, len(matches)))
        if watch_digest(matches[0]['L_entries']) \
                != extremes[0]['L_digest']:
            raise LogError('%s: L_digest = %r, the closest extreme carries %r'
                           % (item, matches[0]['L_digest'],
                              extremes[0]['L_digest']))

        # ---- the corner extrema and the overlap of the two layers -----------
        rhos = endpoint_rhos + negative_rhos
        if watch_rational(target, 'min_rho', spot) != min(rhos):
            raise LogError('%s: min_rho = %r, the rechecked points give %s'
                           % (spot, target.get('min_rho'), min(rhos)))
        if watch_rational(target, 'max_rho', spot) != max(rhos):
            raise LogError('%s: max_rho = %r, the rechecked points give %s'
                           % (spot, target.get('max_rho'), max(rhos)))
        if not Fraction(0) <= min(rhos) <= max(rhos) <= upper:
            raise LogError('%s: the rho range [%s, %s] is not inside [0, %s]'
                           % (spot, min(rhos), max(rhos), upper))
        overlap = len(endpoint_keys & negative_keys)
        if watch_int(target, 'top8_overlap_with_float_negatives', spot) != overlap:
            raise LogError('%s: top8_overlap_with_float_negatives = %r, the '
                           'recorded data gives %d'
                           % (spot, target.get('top8_overlap_with_float_negatives'),
                              overlap))
        # The evaluation count is the denominator of the negative density, so a
        # rewrite that shrinks it -- in particular one that turns every
        # evaluation into a negative -- is refused.  Three floors apply: every
        # start contributes at least one numerical-gradient iteration, so
        # ``starts * (parameters + 1)`` evaluations; the negative set alone
        # accounts for ``raw`` evaluations, one per start at least; and the
        # group keeps at least the conservative recorded floor.
        evaluations = watch_int(target, 'float_evaluations', spot)
        floor = max(starts * (WATCH_PARAMETERS + 1), starts + raw,
                    WATCH_EVALUATIONS_FLOOR[order])
        if evaluations < floor:
            raise LogError('%s: float_evaluations = %d is below the floor %d '
                           'of %d starts, %d float negatives and %d per-group '
                           'evaluations'
                           % (spot, evaluations, floor, starts, raw,
                              WATCH_EVALUATIONS_FLOOR[order]))
        if evaluations < distinct:
            raise LogError('%s: float_evaluations = %d is smaller than the %d '
                           'distinct negative points'
                           % (spot, evaluations, distinct))
        endpoints_total += len(endpoints)
        overlaps[order] = overlap
    if endpoints_total != total:
        raise LogError('%s: total_top8_endpoints_rechecked = %d, but %d '
                       'endpoints are recorded' % (label, total, endpoints_total))
    expected_total = len(WATCH_GROUPS) * WATCH_ENDPOINTS_PER_GROUP
    if total != expected_total:
        raise LogError('%s: total_top8_endpoints_rechecked = %d, expected %d'
                       % (label, total, expected_total))
    if sorted(overlaps) != list(WATCH_GROUPS):
        raise LogError('%s: the watch covers the groups %r, expected %r'
                       % (label, sorted(overlaps), list(WATCH_GROUPS)))
    return {'total': total, 'per_group': WATCH_ENDPOINTS_PER_GROUP,
            'exact_checks': exact_total, 'overlaps': overlaps}


def _sign_label(value):
    if value > 0:
        return 'positive'
    if value < 0:
        return 'negative'
    return 'zero'



def parse_log(path, manifest_names):
    """Strictly parse the verifier log; return (certificates, summaries).

    Only a log that matches the full expected layout is read at all, and only
    ``RESULT: PASS`` as the final line is accepted as the verifier's verdict.
    """
    try:
        text = Path(path).read_text()
    except OSError as error:
        raise LogError('verification.log cannot be read: %s' % (error,))
    if 'FAIL' in text:
        raise LogError('verification.log contains the word FAIL')
    lines = text.splitlines()
    if not lines:
        raise LogError('verification.log is empty')
    header = HEADER.match(lines[0])
    if header is None:
        raise LogError('verification.log header is not %r: %r'
                       % (HEADER.pattern, lines[0][:120]))
    declared = int(header.group(1))
    if declared != len(manifest_names):
        raise LogError('header declares %d certificates while '
                       'certs/manifest.json lists %d'
                       % (declared, len(manifest_names)))

    position = 1
    certificates = []
    for name in manifest_names:
        if position >= len(lines):
            raise LogError('verification.log ends before the record of %s'
                           % (name,))
        row = parse_json_line(lines[position], position + 1)
        if row.get('file') != name:
            log_error(position + 1, 'record of %r appears where %r is expected'
                      % (row.get('file'), name))
        certificates.append(validate_certificate(row, position + 1))
        position += 1

    if position >= len(lines) or lines[position] != SUMMARY_MARKER:
        log_error(position + 1, 'expected the group-summary marker %r'
                  % (SUMMARY_MARKER,))
    position += 1
    if len(lines) < position + 2:
        raise LogError('verification.log carries no group summaries or no '
                       'result line')
    if lines[-1] != RESULT_PASS:
        raise LogError('the last line of verification.log is not %r: %r'
                       % (RESULT_PASS, lines[-1][:120]))
    summaries = [(position + offset + 1, parse_json_line(line,
                                                         position + offset + 1))
                 for offset, line in enumerate(lines[position:-1])]
    return certificates, summaries


def sha256_tree(root, skip):
    digests = {}
    for path in sorted(root.rglob('*')):
        if not path.is_file():
            continue
        relative = str(path.relative_to(root))
        if relative in skip:
            continue
        digests[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    return digests


def check_manifest(names):
    """The pinned certificate set, the on-disk scan and the verifier preflight.

    ``main`` of the verifier compares the manifest with its own required list
    and then scans ``certs/`` as a directory; a certificate set that merely has
    the right *count* is not enough.  Both gates are replayed here, together
    with ``preflight()`` -- the metadata-only half of the verifier -- so the
    report cannot be assembled over a tree the verifier itself would refuse.
    """
    required = list(REQUIRED_CERTIFICATES)
    if names != required:
        raise LogError('certs/manifest.json lists %r, the required certificate '
                       'set is %r (missing %r, unexpected %r)'
                       % (names, required, sorted(set(required) - set(names)),
                          sorted(set(names) - set(required))))
    module = Path(verifier.__file__).resolve().parent
    if module != ROOT:
        raise LogError('the imported verifier module lives in %r, not in this '
                       'directory %r: its gates would run against a different '
                       'tree' % (module, ROOT))
    if verifier.CERTS != CERTS:
        raise LogError('the verifier reads certificates from %r, this report '
                       'from %r' % (verifier.CERTS, CERTS))
    try:
        on_disk = verifier.certificate_files()
    except OSError as error:
        raise LogError('certs/ cannot be scanned: %s' % (error,))
    if on_disk != required:
        raise LogError('certs/ holds %d files, the manifest covers %d '
                       '(unexpected %r, missing %r)'
                       % (len(on_disk), len(required),
                          sorted(set(on_disk) - set(required)),
                          sorted(set(required) - set(on_disk))))
    # preflight() reads certificate metadata directly; a certificate whose shape
    # makes it raise (a missing key, a non-string rational, a zero denominator)
    # is a refusal with a named context, never a traceback.
    try:
        verifier.preflight()
    except verifier.VerificationError as error:
        raise LogError('the verifier preflight metadata gates fail: %s'
                       % (error,))
    except (KeyError, TypeError, ValueError, ZeroDivisionError, ArithmeticError,
            IndexError, AttributeError) as error:
        raise LogError('the verifier preflight metadata gates raise %s while '
                       'reading certs/: %s' % (type(error).__name__, error))


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--verifier-exit-code', type=int, default=None,
                        help='process exit status observed when the verifier '
                             'was run; when omitted the report states that the '
                             'status was inferred from the RESULT: PASS line')
    args = parser.parse_args(argv)

    manifest = strict_json(MANIFEST)
    # The manifest is the entry point of every later read: its shape is settled
    # before a single field is touched, so a list or a number at the root is a
    # refusal and not an AttributeError.
    if not isinstance(manifest, dict):
        raise LogError('certs/manifest.json carries a %s at its root, not a JSON '
                       'object' % (type(manifest).__name__,))
    if set(manifest) != MANIFEST_KEYS:
        raise LogError('certs/manifest.json carries the keys %r, expected %r'
                       % (sorted(manifest), sorted(MANIFEST_KEYS)))
    names = manifest['certificates']
    if not isinstance(names, list) or not names:
        raise LogError('certs/manifest.json carries no certificate list')
    if not all(isinstance(name, str) and name for name in names):
        raise LogError('certs/manifest.json carries a non-string certificate')
    if len(set(names)) != len(names):
        raise LogError('certs/manifest.json lists a certificate twice')
    if names != sorted(names):
        raise LogError('certs/manifest.json is not sorted')
    for key in ('lean', 'external_audit'):
        if manifest[key] != 'not_run':
            raise LogError('manifest %s metadata is %r' % (key, manifest[key]))
    if manifest['phase'] != '5A':
        raise LogError('manifest phase is %r, not 5A' % (manifest['phase'],))
    if not isinstance(manifest['scope'], str) or not manifest['scope']:
        raise LogError('manifest scope is %r, not a non-empty string'
                       % (manifest['scope'],))
    check_manifest(names)

    certificates, summaries = parse_log(LOG, names)
    check_certificate_metadata(certificates)
    by_group = check_group_rows(summaries, certificates)
    check_pinned_acceptance(by_group, certificates)
    if args.verifier_exit_code is None:
        exit_fields = {
            'verification_log_status': 'PASS',
            'verifier_exit_code_inferred_from_log': 0,
            'exit_code_source':
                'inferred_from_RESULT_PASS_line_in_verification_log'}
    else:
        if args.verifier_exit_code != 0:
            raise LogError('--verifier-exit-code %d contradicts the RESULT: PASS '
                           'line of verification.log'
                           % (args.verifier_exit_code,))
        exit_fields = {
            'verification_log_status': 'PASS',
            'verifier_exit_code': args.verifier_exit_code,
            'exit_code_source': 'measured_process_exit_status_of_the_verifier_run'}

    frozen = by_group[('quartic_all_dim_frozen_17_32',)]
    quartic = by_group[('quartic_all_dim',)]
    frontier = by_group[('quartic_all_dim_frontier_extension',)]
    e66 = by_group[('spectrum_interval', 6, 6)]
    e65 = by_group[('spectrum_interval', 5, 6)]
    n7 = by_group[('spectrum_interval', 5, 7)]
    n8 = by_group[('spectrum_interval', 5, 8)]
    fixed = by_group[('fixed_spectrum_grid',)]
    total = by_group[('all',)]

    continuum = load_summary(HERE / 'continuum_c4_results.json',
                             'solvers/continuum_c4_results.json')
    corner = load_summary(HERE / 'left_corner_adoption.json',
                          'solvers/left_corner_adoption.json')
    watch = load_summary(ROOT / 'counterexample_watch' /
                         'corner_watch_results.json',
                         'counterexample_watch/corner_watch_results.json')
    check_continuum_summary(continuum)
    check_left_corner_summary(corner)
    watch_view = check_corner_watch(watch)

    verifier = {
        'file': 'verify_phase5_general_m.py',
        'imports': ['python standard library',
                    'python-flint (optional exact rank/determinant accelerator)'],
        'solver_imports': [],
        'invocation': 'env -u PYTHONPATH PYTHONDONTWRITEBYTECODE=1 python3 -B '
                      'verify_phase5_general_m.py',
        'result': 'PASS',
        'log': 'verification.log',
        'gates': ('the manifest must equal the declared certificate set '
                  'exactly (20 quartic orders 17..36, both sides of (E_{6,6}) '
                  'and (E_{6,5}), the (E_{7,5})/(E_{8,5}) right files, both '
                  'verified left-corner files and the fixed-spectrum file); a '
                  'certificate set that is empty, reordered, duplicated or '
                  'padded fails the run'),
        'r3_gates': ('every regular file below certs/ is checked, whatever '
                     'its extension, with only the top-level manifest '
                     'exempt; each closed half-interval must be carried by '
                     'one common (b, lam) family over j = 2..n+2b; the '
                     'fixed-spectrum records are checked for uniqueness '
                     'against a pinned key set; certificates and the manifest '
                     'are parsed with parse_float / parse_constant / '
                     'object_pairs_hook hooks that reject every JSON float '
                     'literal, NaN/Infinity and duplicated key before any '
                     'arithmetic sees them'),
        'r4_gates': ('this report re-reads verification.log in three layers: '
                     'the exact line layout; the exact key set of every '
                     'certificate record and group row with strictly typed '
                     'integers (bool, float, Decimal and str refused) and zero '
                     'residual fields, per-record counts re-summed against the '
                     'certificate totals; and the arithmetic, with every group '
                     'row recomputed from the certificate rows -- including the '
                     'Pólya closure and the left-corner family tables, rebuilt '
                     'from the records -- and the itemised all-group totals '
                     'recomputed from the same rows'),
        'r5_gates': ('a fourth layer ties the log to the certificate files: every '
                     'certificate file is re-read with the verifier\'s own '
                     'exact-JSON intake (metadata only, no Gram replay) and the '
                     'record count, the record order and the tuple (side, m, n, '
                     'b, lam, j, k, L, low, variant, gram_blocks) of every record '
                     'must agree with certs/<file>; the covered half-interval is '
                     'derived from (side, L) exactly as the verifier derives it '
                     'and must equal the logged covers; a closed half-interval '
                     'must sit at L = 2 on the matching half of [0, 1] with one '
                     'common (b, lam) family over j = 2..n+2b, each shift counted '
                     'on its own j, and a multiplier record without j is refused; '
                     'min_pivot must be a strictly positive rational (string or '
                     '{decimal, numerator_digits, denominator_digits}); the '
                     'fixed-spectrum keys must equal the verifier\'s pinned set '
                     'without repetition; and the quartic rows must carry orders '
                     '17..36 exactly once each with transform_row_rank_total + '
                     'bridge_blocks == positive_pivots'),
        'r7_gates': ('a fifth layer enforces the verifier\'s own metadata gates '
                     'field by field, using the verifier\'s functions rather '
                     'than a second transcription of them: the manifest must '
                     'equal the pinned 29-file set, certs/ must hold exactly '
                     'those files, the verifier module must be the one in this '
                     'directory, and preflight() must pass; every spectrum '
                     'record\'s Pólya metadata goes through canonical_terms(), '
                     'so the expansion rebuilt from (j, b, lam) must reach the '
                     'shift degree k, an explicit terms list must agree with it '
                     'term by term and a missing one is allowed only for the '
                     'single term [k, 0, 1]; every quartic file is rebuilt with '
                     'quartic_block_specs(), bridge_families() and '
                     'quartic_target(), so the block count, the bridge pivots, '
                     'the width and integrality of every transform row, the '
                     'number of square transforms and the target monomial count '
                     'all follow from n and total alone; every integer read from '
                     'a certificate is type-strict (bool refused), so True == 1 '
                     'and False == 0 cannot carry a level, an exponent or a '
                     'count; the pinned tables CLOSED_SPECTRA, INTERVAL_SHIFTS, '
                     'EXTENSION_SINGLE_SHIFT_COVERAGE, '
                     'EXTENSION_MULTIPLIER_COMBINATION_COVERAGE, '
                     'EXTENSION_RECORDS, '
                     'LEFT_CORNER_FAMILIES and ACCEPTANCE are compared exactly, '
                     'including the boundary continuity at rho = 1/2; '
                     'min_pivot triples must carry digit counts that explain '
                     'their own decimal exponent; and the companion search logs '
                     '(corner_watch_results.json, continuum_c4_results.json, '
                     'left_corner_adoption.json) are read as strict JSON and '
                     'checked for internal arithmetic, with the corner-watch '
                     'verdict and endpoint counts generated from the validated '
                     'fields'),
        'r8_gates': ('a sixth layer leaves no field of any input unchecked. '
                     'Every certificate file and every certificate record must '
                     'carry one of the exact key sets its kind declares, so an '
                     'added, dropped or renamed field is refused; the side, m '
                     'and n of a spectrum file name, of its header, of every '
                     'record in it and of the log row are one pinned tuple, and '
                     'a record whose side disagrees with its certificate is '
                     'refused exactly as the verifier refuses it; an embedded '
                     'left-corner coverage table is rebuilt from the records and '
                     'compared field by field, with canonical n/b/lam keys; the '
                     'fixed-spectrum records are checked for L, faithful, file, '
                     'variant, scale, grid and levels, with scale present '
                     'exactly on the scaled grids; every Gram entry of every '
                     'certificate, spectrum, fixed and quartic, is parsed as an '
                     'exact rational literal; the manifest must carry its exact '
                     'key set and a JSON object at the root. The three companion '
                     'search logs are read against closed key sets and their '
                     'arithmetic is recomputed: the split identity is '
                     're-integrated in the Q-span of e^q for all four nodes, '
                     'both obstruction matrices are rebuilt from their defining '
                     'data and their negative minimum eigenvalues re-derived '
                     'exactly, every multiplier-scan row must keep a strictly '
                     'positive Kosaki and Laplace eigenvalue and a strictly '
                     'negative reciprocal eigenvalue on the complete pinned '
                     'grid; the corner watch is deduplicated on the same '
                     '(x1, x2, *L_entries) key corner_watch.py uses, every rho, '
                     'L_digest, endpoint rank, trial index, spectrum, extrema '
                     'record, min_rho/max_rho, exact-check count and endpoint '
                     'overlap is recomputed, and the endpoint overlap is '
                     'recomputed with that same key rather than with the trial '
                     'index; the adopted left-corner families must carry the '
                     'canonical raw key of their own fields and no duplicate '
                     'semantic (n, b, lam). Every parsing, schema and preflight '
                     'exception is converted into a named refusal, so no '
                     'malformed input exits with a traceback, and a min_pivot '
                     'triple whose decimal does not convert to a finite strictly '
                     'positive float is refused exactly as compact() would '
                     'write it'),
    }
    verifier.update(exit_fields)

    findings = {
        'phase': '5A',
        'track': 'T5 Phase 5 WP-5A1 solidification, WP-5A2/5A3 frontier, '
                 'WP-5A4 dual-track falsification',
        'lean': 'not_run',
        'external_audit': 'not_run',
        'scope': 'Conjectures/RefinedBMV/phase5_general_m only',
        'verifier': verifier,
        'tier_b_exact': {
            'quartic_all_dim_frozen_17_32': frozen,
            'quartic_all_dim_degrees': quartic,
            'quartic_all_dim_frontier_extension': frontier,
            'quartic_frontier_certificates': [
                {'n': row['n'], 'blocks': row['blocks'],
                 'bridge_blocks': row['bridge_blocks'],
                 'positive_pivots': row['positive_pivots'],
                 'target_monomials': row['target_monomials'],
                 'transform_row_rank': row['transform_row_rank_total'],
                 'polynomial_residual_terms': row['polynomial_residual_terms']}
                for row in sorted((row for row in certificates
                                   if row['kind'] == 'quartic_all_dim'),
                                  key=lambda row: row['n'])
                if row['n'] > 32],
            'three_spectrum_e66': e66,
            'three_spectrum_e65': e65,
            'spectrum_e75_partial': n7,
            'spectrum_e85_partial': n8,
            'fixed_spectrum_grids': fixed,
            'totals': total,
            'identity_totals_itemized': total['identities_itemized'],
            'identity_totals_grand': total['identities_total'],
            'continuum_c4': {
                'split_identity': continuum['split_identity'],
                'reciprocal_obstruction': continuum['reciprocal_obstruction'],
            },
            'left_corner_quintic': corner['summary'],
            'left_corner_grouping': corner['grouping'],
            'left_corner_rejected_by_independent_replay':
                len(corner['rejected']),
            'left_corner_missing_raw_files':
                len(corner['missing_raw_files']),
        },
        'numerical': {
            'continuum_multiplier_scan': continuum['multiplier_scan'],
            'falsification_corner_watch': watch,
        },
        'claims': [
            'Tier B: the all-dimension arbitrary-Hermitian-B quartic (E_{n,4}) now holds '
            'for every 1 <= n <= 36: the frozen 17..32 range replays unchanged and '
            'n = 33,34,35,36 are new exact rational certificates replayed here.',
            'Tier B: the ALT transpose corollary gives (E_{4,n}) for A, B >= 0 and '
            '4 <= n <= 36. The argument is symmetric in the pair (A, B) up to the '
            'certified degrees -- the quartic certificates stop at n = 36, so the '
            'transposed statement stops there too -- and the lower-order cases '
            '(E_{4,1}), (E_{4,2}), (E_{4,3}) are taken from the earlier work '
            'packages rather than re-derived here.',
            'Tier B: the Lieb-type statements (L_{n,4}) for 1 <= n <= 36 and '
            '(L_{4,n}) for 4 <= n <= 36 are proved for arbitrary Hermitian exponent '
            'matrices alpha, beta -- no positivity hypothesis on the exponents is '
            'used. The degree range is the certified quartic range: no certificate '
            'above n = 36 exists, so neither corollary is claimed there.',
            'Tier B: full-interval three-spectrum (E_{6,6}) (arbitrary multiplicity, '
            'arbitrary Hermitian B) and (E_{6,5}) (B >= 0) on rho in [0,1], both tails '
            'included, by exact rational Gram certificates.',
            'Tier B: right intervals of the three-spectrum (E_{7,5}) and (E_{8,5}): '
            'every archived right block covers rho in [1/8,1] for n = 7 and '
            'rho in [1/4,1] for n = 8 (blocks with L = 16/15, 8/7, 4/3).',
            'Tier B: exact left-corner blocks of (E_{7,5}) and (E_{8,5}) on '
            'rho in [0,1/16], grouped by the full multiplier key (n, b, lam, j). '
            'A block with exponent b > 0 certifies the positive-multiplier '
            'combination (s^2 + lam t)^b * W and nothing else: only a complete '
            'common-(b, lam) family over every top shift j = 2..n+2b certifies '
            'the full shift sum, so no partial (n, b, lam, j) block is read as '
            'standalone nonnegativity of W_k. Standalone W_k >= 0 is certified '
            'on all of rho in [0,1] for k = 2,3 only; k = 4 is certified on '
            '[1/16,1], k = 5 on [1/8,1], and for n = 7 k = 6,7 on [1/8,1] while '
            'for n = 8 k = 6,7,8 are certified on [1/4,1] only. The remaining '
            'left-corner blocks are multiplier combinations on [0,1/16] (n = 7: '
            'k = 4,5,7 plus the combination 4W_6+4tW_4 at j = 8; n = 8: '
            'k = 4,5,6) and are never quoted as standalone shift coverage. The '
            'open pieces differ by layer. Under single-shift coverage k = 4 is open on '
            '[0,1/16) (the right certificate covers 1/16); for k >= 5 the '
            'left corner [0,1/16] is open, together with the middle '
            'gaps (1/16,1/8) for n = 7 with k = 5,6,7 and for n = 8 with '
            'k = 5, and (1/16,1/4) for n = 8 with k = 6,7,8. Under single-family '
            'Pólya multiplier-combination coverage no single shift is claimed '
            'at all: a family (s^2 + lam t)^b stays open on the shifts recorded '
            'per (b, lam) family as open_shifts against the required set '
            'j = 2..n+2b.',
            'Tier B: the opposite-vertex hyperbolic split identity of the literature '
            'survey is exact in the Q-span of {e^q : q rational}.',
            'Tier B: the reciprocal hyperbolic factor sinh(d)/d is indefinite '
            '(the minimum eigenvalue of the 2x2 principal submatrix '
            '[[1, sinh(2)/2], [sinh(2)/2, 1]] is 1 - sinh(2)/2 < -2/3) and the '
            'opposite-vertex sextic kernel 1/((p1+q2)(p2+q1)) has '
            'lambda_min = -1/72, re-derived here exactly.',
        ],
        'limits': [
            'No continuum (C_4) theorem: the split identity is exact but its hyperbolic '
            'factor is the inverse of the positive-definite Kosaki kernel and is itself '
            'indefinite (1 - sinh(2)/2 < -2/3), so sinh(c*Delta)/(c*Delta) cannot be used '
            'as a nonnegative Schur multiplier. The Kosaki and scaled Laplace kernels '
            'stay positive on every scanned node set (numerical only).',
            'The quintic left corner rho in [0,1/16] is NOT closed, and the two '
            'kinds of record are kept apart. STANDALONE single-shift coverage: a '
            'record whose target is the single term [k, 0, 1] states W_k >= 0 on '
            'its interval, and on the left corner that is only k = 2 and k = 3 '
            'for both n; with the right blocks it gives [0,1] for k = 2,3, '
            '[1/16,1] for k = 4, [1/8,1] for k = 5,6,7 (n = 7) and [1/4,1] for '
            'k = 6,7,8 with [1/8,1] for k = 5 (n = 8). No standalone W_k >= 0 '
            'is certified throughout the left corner for k >= 4. MULTI-SHIFT multiplier '
            'combinations: the left-corner records with more terms prove '
            'positive Pólya combinations such as W_4 + t W_2 >= 0 on [0,1/16] '
            '(n = 7: k = 4,5,7 and the combination 4W_6+4tW_4 at j = 8; '
            'n = 8: k = 4,5,6), and a combination says nothing about any one '
            'shift on its own. The open pieces are not the same for the two '
            'layers. Under single-shift coverage k = 4 is open on [0,1/16) '
            '(the right certificate covers 1/16); for k >= 5 the left corner '
            '[0,1/16] is open, together with the middle gaps (1/16,1/8) '
            'for n = 7 with k = 5,6,7 and for n = 8 with k = 5, and (1/16,1/4) '
            'for n = 8 with k = 6,7,8. Under single-family Pólya '
            'multiplier-combination coverage no single shift is claimed at '
            'all: the open set is the open_shifts recorded per (b, lam) family '
            'against the required set j = 2..n+2b (n = 7: (1,1) missing '
            'j = 5,6,7,8,9, (1,2) j = 6,7,8,9, (2,1) j = 6,8,9,10,11, (2,2) '
            'j = 5,6,7,9,10,11; n = 8: (1,1) j = 7,8,9,10, (1,2) j = 5,7,8,9,10, '
            '(2,1) j = 5,6,7,8,9,10,11,12, (2,2) j = 5,7,8,9,10,11,12). The full '
            'shift sum of a multiplier family '
            '(s^2 + lam t)^b is certified only by a complete common-(b, lam) '
            'family over every j = 2..n+2b, which is the form in which the '
            'verifier accepts a closed half-interval.',
            'No counterexample is certified. The WP-5A4 search parameterises the '
            'spectral ratio rho directly, pulls the reconstructed middle level back '
            'until the ratio recomputed from the sorted spectrum is at most 1/16, and '
            'reports the evaluation count with zero points above the bound. '
            'Floating-point negatives are deduplicated on the complete parameter '
            'tuple that fixes B = L L^dagger (x1, x2 and all nine real L entries: '
            'L_11, L_22, L_33, Re L_21, Im L_21, Re L_31, Im L_31, Re L_32, '
            'Im L_32), not on the (x1, x2) pair alone, and every distinct point is '
            're-evaluated in exact rational arithmetic at the binary-float point '
            'itself, without rounding a single coefficient; the per-group counts '
            'distinct_float_negatives and all_float_negatives_rechecked are equal '
            'and every exact defect is strictly positive. Those {} exact '
            'rational evaluations are not taken on trust: this report recomputes '
            'each one from the recorded (x1, x2, L_entries) in exact rational '
            'arithmetic and requires the recomputed defect to be strictly '
            'positive, to carry the recorded sign and digit counts, and to equal '
            'the quoted exact_value wherever one is quoted. All {} lowest '
            'endpoints of each group -- {} endpoints in total -- are re-checked by '
            'an independent exact rational evaluation, one by one and '
            'independently of that deduplication. This is not a second pass over '
            'the negative set only: in the n = {} group {} of those {} endpoints '
            'and in the n = {} group {} of those {} had already been recorded as '
            'floating-point negatives, while the remaining endpoints had not. '
            'Every endpoint record carries the trial index, the spectrum, the '
            'L-matrix digest, the floating-point value and the exact rational '
            'value, so the correspondence between the two layers is explicit.'
            .format(watch_view['exact_checks'], watch_view['per_group'],
                    watch_view['total'],
                    WATCH_GROUPS[0], watch_view['overlaps'][WATCH_GROUPS[0]],
                    watch_view['per_group'], WATCH_GROUPS[1],
                    watch_view['overlaps'][WATCH_GROUPS[1]],
                    watch_view['per_group']),
            'Quartic degrees above 36 were not attempted; the search cost per degree grows '
            'roughly like the number of monomials.',
            'Lean 4 formalisation and independent external audit were not run in this '
            'work package (lean: not_run, external_audit: not_run).',
        ],
        'certificate_provenance': {
            'certs/manifest.json': 'carries the certificate list and the top-level '
                                   'lean/external_audit metadata',
            'certs/**/*.json': 'pure certificate payloads (kind, metadata, exact Gram '
                               'data); they carry no tier metadata of their own',
            'counterexample_watch/corner_watch_results.json': 'summary JSON with '
                                                               'lean/external_audit',
            'solvers/continuum_c4_results.json': 'summary JSON with '
                                                 'lean/external_audit',
            'solvers/left_corner_adoption.json': 'summary JSON with '
                                                 'lean/external_audit',
            'FINDINGS_PHASE5_GENERAL_M.json': 'this file, with lean/external_audit',
        },
        'remediation': [
            'the verifier asserts the exact required certificate set, filename and '
            'entry uniqueness, the exact quartic orders, per-shift rho coverage and the '
            'complete shift sets, and rejects an empty or padded manifest.',
            'the target term list is rebuilt from (j, b, lam) and compared against '
            'the certificate; every term must satisfy shift + power <= k; the Polya '
            'multiplier, the covered interval and the half-interval meeting point are '
            'checked; one node outside the interpolation set is evaluated as a witness.',
            'the hyperbolic obstruction bound is 1 - (10/3)/2 = -2/3 (the earlier '
            '-7/3 was a typo for 1 - sinh(2)/2 = -0.8134302...).',
            'right-interval labels corrected to [1/8,1] (n = 7) and [1/4,1] '
            '(n = 8); left-corner blocks are grouped by (n, b, lam, j); the required '
            'shift set is 2..n+2b; the search file name carries lam; the variant 31 / '
            'low 5 Taylor correction was added to the verifier basis.',
            'the corner search parameterises rho in [0,1/16]; exact rational '
            'verification covers every distinct floating-point negative plus the eight '
            'smallest finalists per group; full exact L matrices are stored; '
            'certified_counterexample is computed from the exact signs.',
            'the four fixed-spectrum (E_{5,5}) records now carry n = k = m = 5, and '
            'the verifier asserts the fixed-grid metadata.',
            'the ALT corollary statement now separates (E_{4,n}) (needs A, B >= 0, '
            '4 <= n <= 36) from (L_{n,4}) and (L_{4,n}) (arbitrary Hermitian exponents).',
            'every transform row must have the exact width of the basis and exact '
            'integer entries; identity totals are itemised per group and summed.',
            'this file is written first and then included in SHA256SUMS.json; every '
            'summary JSON carries lean/external_audit.',
            'the verifier scans every regular file below certs/ whatever its '
            'extension and exempts only the exact relative path "manifest.json", so a '
            'stray .txt or a nested sub/manifest.json fails the run; the fixed-spectrum '
            'records are checked for uniqueness and against the exact pinned key set '
            '(grid, m, spectrum size, levels, scaled flag), so a duplicated record fails.',
            'merged rho coverage across different Polya multipliers no longer '
            'backs a closed claim; each closed half-interval needs one common (b, lam) '
            'family that certifies every required top shift j = 2..n+2b.',
            'the n = 8, k = 7,8 rows of (E_{8,5}) are stated as [1/4,1] with no '
            'left-corner coverage; the Polya-multiplier semantics are stated explicitly '
            '(a b > 0 block certifies (s^2 + lam t)^b * W, never W_k alone).',
            'floating-point negatives are deduplicated on the complete parameter '
            'tuple (x1, x2, L_11, L_22, L_33, Re L_21, Im L_21, Re L_31, Im L_31, '
            'Re L_32, Im L_32) that fixes B = L L^dagger, not on the (x1, x2) pair '
            'alone, so distinct L matrices at one spectrum are no longer merged; every '
            'distinct point is re-evaluated in exact rational arithmetic at the '
            'binary-float point with zero rounding, the per-group recheck count equals '
            'the distinct count, and the eight lowest endpoints are re-checked '
            'individually with an explicit trial / spectrum / matrix-digest record '
            'before they are counted. The corner search also pulls the reconstructed '
            'middle level back until the ratio recomputed from the sorted spectrum is '
            '<= 1/16, and reports the float evaluation count and the zero overshoot count.',
            'certificates and the manifest are parsed with parse_float and '
            'parse_constant hooks that reject every JSON float literal and NaN/Infinity '
            'outright, plus an object_pairs_hook that rejects a duplicated key, so a '
            'tampered coefficient such as 1.0000000000000001 fails the run instead of '
            'being rounded to 1.0 before it is read.',
            'solvers/make_findings.py parses verification.log against the exact '
            'verifier layout, accepts no unknown or unparseable line, requires the '
            'certificate count to equal certs/manifest.json, requires every expected '
            'group summary exactly once with zero nonzero residuals and positive pivots, '
            'requires the itemised totals to sum to the grand totals, and requires the '
            'last line to read RESULT: PASS with no FAIL anywhere in the file before it '
            'writes this report.',
            'the continuum docstring now names the hyperbolic reciprocal factor '
            'sinh(d)/d sampled at the separation d = 2, with S = sinh(2)/2 > 5/3 and '
            'lambda_min = 1 - sinh(2)/2 < -2/3, matching the computed matrix '
            '[[1, sinh(2)/2], [sinh(2)/2, 1]].',
            'the hyperbolic obstruction is described as the minimum eigenvalue of '
            'a 2x2 principal submatrix, not as a 2x2 minor.',
            'the log is now read in three layers. Every line is parsed with '
            'parse_float=Decimal, so a residual written as 1e-999 stays a Decimal and '
            'fails on its type instead of underflowing to 0.0, and NaN/Infinity and '
            'duplicated keys are refused. Every certificate record and every group row '
            'must carry the exact key set of its kind; every count and residual is a '
            'genuine JSON integer (bool, float, Decimal and str refused); every residual '
            'is 0; each record sums into its certificate totals and the record shifts '
            'match totals[k]. The group rows are then recomputed from the certificate '
            'rows: counts, pivots, monomial and word totals, degrees, and the spectrum '
            'coverage, closed flag, closed_by_polya_family and left_corner_families '
            'tables, all rebuilt from the records (one common (b, lam) family over '
            'j = 2..n+2b). The itemised identities_itemized / positive_pivots_itemized '
            'of the all-group row are recomputed from the same certificate rows and '
            'compared against each group row in both directions.',
            'the report no longer presents a constant as a measured '
            'process exit code. It records verification_log_status = PASS, '
            'verifier_exit_code_inferred_from_log = 0 and an explicit exit_code_source; '
            'the optional --verifier-exit-code argument records a measured status and is '
            'refused when it contradicts the RESULT: PASS line.',
            'the corner-watch parameter tuple now lists all nine real L entries '
            '(L_11, L_22, L_33, Re L_21, Im L_21, Re L_31, Im L_31, Re L_32, Im L_32), '
            'and the endpoint wording states what was done: all eight lowest endpoints '
            'of each group, sixteen in total, are re-checked by an independent exact '
            'rational evaluation with an explicit correspondence, whether or not they '
            'had already appeared as floating-point negatives.',
            'the continuum docstring states the closed-form integral with a '
            'general upper limit b (leading exponent e^{b(B+d)}) and notes that the code '
            'evaluates it on [0,1]; the multiplier scan is stated as spans up to 65536, '
            'the largest span actually scanned.',
            'the covered half-interval of every spectrum record is now derived '
            'from (side, L) with the verifier\'s own rule -- L > 0, [0, 1/L] on the L '
            'side, [1 - 1/L, 1] on the R side -- and the logged covers must equal it '
            'exactly; the per-shift coverage used for the closed verdict is rebuilt from '
            'the derived intervals, not from covers. A closed half-interval must carry '
            'every record at L = 2 with the matching half of [0, 1] and one common '
            '(b, lam) family certifying each required top shift j = 2..n+2b on its own j: '
            'a multiplier record whose j is missing is refused instead of being '
            're-indexed by its shift degree k, so a j = 8 record can no longer hide '
            'behind its k = 6 partner, and a record moved to L = 4 with a matching '
            'quarter interval can no longer be counted toward a closed half-interval.',
            'every certificate row is now checked field by field against its own '
            'certificate file. min_pivot must be strictly positive, as a rational string '
            'or as the exact {decimal, numerator_digits, denominator_digits} triple with '
            'integer digit counts; a spectrum record carries b = null with j = lam = null '
            'or an integer b >= 0 with an integer j >= 2 and a strictly positive rational '
            'lam; k, low, nodes, gram_blocks, positive_pivots and word_evaluations are '
            'positive exact integers and variant a non-negative one; the fixed-spectrum '
            'records carry integer spectrum levels, the right level count, a boolean '
            'scaled flag and the verifier\'s pinned key set without repetition; the '
            'quartic rows name orders 17..36 exactly once each with the parity-correct '
            'total, blocks and bridge_blocks taken from the file, and '
            'transform_row_rank_total + bridge_blocks == positive_pivots. The record '
            'count, the record order and the tuple (side, m, n, b, lam, j, k, L, low, '
            'variant, gram_blocks) are compared against certs/<file> itself, read with '
            'the verifier\'s load_exact_json; gram_blocks, nodes, positive_pivots, '
            'word_evaluations and the stored Gram-entry count are recomputed from that '
            'metadata without replaying a single Gram value.',
            'the corner watch now records the total endpoint recheck count '
            '(total_top8_endpoints_rechecked = 16) and, per group, how many of its eight '
            'endpoints the optimiser had already met as floating-point negatives '
            '(top8_overlap_with_float_negatives: 3 for n = 7, 5 for n = 8); the '
            'exact_policy text states both numbers, built from the measured counts at run '
            'time rather than typed in.',
            'the quartic metadata is rebuilt from the verifier\'s own '
            'quartic_block_specs, bridge_families and quartic_target: the block count, '
            'the bridge pivots, the width of every transform row, the number of square '
            'transforms (hence square_transform_determinants_nonzero, since every '
            'transform must be of full row rank) and the target monomial count all '
            'follow from n and total alone, so a shifted target_monomials total or a '
            'rewritten transform row is refused even when the log row is edited to '
            'match. The frozen and frontier ranges are compared with '
            'verifier.QUARTIC_ORDERS and verifier.ACCEPTANCE directly.',
            'every integer read from a certificate file is type-strict on both '
            'sides: b, j, k, low, variant, m, n, total, local, root, scale, every level '
            'of A and every transform entry are refused when they arrive as bool or '
            'float, and the log side and the file side are compared with type-strict '
            'equality, so b: true cannot stand in for b: 1 and a spectrum level true '
            'cannot stand in for 1.',
            'the Pólya metadata of every spectrum record is put through the '
            'verifier\'s canonical_terms, so the expansion rebuilt from (j, b, lam) '
            'must top out at the shift degree k and bottom out at low; an explicit '
            'terms list must agree with that expansion term by term with exact integer '
            'indices inside shift + power <= k, a missing terms list is accepted only '
            'for the single term [k, 0, 1], an explicit null is refused, and the tuple '
            '(k, side, L, variant, low, j, b, lam) must be unique inside a certificate.',
            'the verifier\'s pinned tables are enforced directly instead of '
            'being read off the log: the frozen quartic acceptance gate, the quartic '
            'degrees 17..36, CLOSED_SPECTRA membership, the shift sets of '
            'INTERVAL_SHIFTS, full coverage of a closed spectrum, the meeting point '
            'rho = 1/2 re-derived from both parametrisations, EXTENSION_RECORDS, '
            'EXTENSION_SINGLE_SHIFT_COVERAGE, '
            'EXTENSION_MULTIPLIER_COMBINATION_COVERAGE and '
            'LEFT_CORNER_FAMILIES of the two open groups, and '
            'the ACCEPTANCE pivot and word totals of the closed spectra.',
            'the manifest must equal the exact pinned 29-file set, certs/ must '
            'contain exactly those files and nothing else, the imported verifier module '
            'and its CERTS directory must be the ones in this tree, and its metadata-'
            'only preflight() must pass before the log is read; the fixed-spectrum '
            'group must carry exactly one certificate, the fixed_grids file.',
            'counterexample_watch/corner_watch_results.json is required and '
            'read as strict JSON (duplicated keys and non-finite literals refused), and '
            'its internal arithmetic is validated: the certified_counterexample flag is '
            'a boolean and agrees with every per-case flag, every endpoint and recheck '
            'carries a sign that matches its exact rational value, the exact rechecks '
            'are strictly positive, total_top8_endpoints_rechecked equals the number of '
            'recorded endpoints and the pinned eight per group, each case\'s overlap '
            'with the floating-point negatives, distinct count, recheck count and exact '
            'check count are recomputed from the recorded data, and the rho range stays '
            'inside the corner. A missing file, a certified counterexample, a negative '
            'exact value or a zeroed count aborts the run with no report written, and '
            'the endpoint sentence is generated from the validated counts. The '
            'continuum and left-corner summary logs are validated the same way: the '
            'split identity needs exact integer zero residuals, the multiplier scan '
            'counts are recomputed from its rows, and the adopted left-corner families '
            'must equal verifier.LEFT_CORNER_FAMILIES.',
            'a min_pivot triple must be one the verifier could actually have '
            'printed: the numerator and denominator digit counts must be positive '
            'integers whose implied rational string exceeds the 240-character limit at '
            'which compact() switches to the triple, and the decimal exponent '
            'floor(log10(decimal)) must be one of the two values nd - dd - 1 and '
            'nd - dd that the digit counts allow.',
            'every Fraction(...) parse on a certificate field goes through one '
            'helper that turns a non-string, a malformed literal or a zero denominator '
            'into a LogError naming the file and the record, so a certificate carrying '
            'L = "1/0" exits 1 with no report and no raw traceback.',
            'the side of a spectrum certificate is one pinned tuple across the '
            'file name, the file header, every record of the file and the log row, so a '
            'record whose side disagrees with its certificate (the verifier\'s "record '
            'side disagrees with certificate side") is refused here, and m and n are '
            'strict integers matching the pinned group of the file name.',
            'every certificate file and record must carry one of the exact key '
            'sets of its kind; L, faithful, file, variant, scale, grid, the embedded '
            'coverage tables and every Gram entry of every certificate are validated '
            'with strict types (bool refused as int) and exact rational parses, and an '
            'embedded left-corner coverage table must equal the one the records '
            'themselves rebuild, key by key and field by field.',
            'the corner-watch negative set is deduplicated on the exact point '
            'identity of corner_watch.py, (x1, x2, L_11, L_22, L_33, Re L_21, Im L_21, '
            'Re L_31, Im L_31, Re L_32, Im L_32): the distinct count, the spectrum-level '
            'count, the eight distinct ranked endpoints with their trial indices, and '
            'the endpoint overlap with the floating-point negatives are all recomputed '
            'with that key, so duplicating a negative or renaming an endpoint\'s x1 is '
            'refused.',
            'every corner-watch field is recomputed: the (m, n) groups are '
            'pinned to (5, 7) and (5, 8), upper to 1/16 and the corner label to '
            '[0, 1/16]; each rho is re-derived from the exact sorted spectrum and kept '
            'inside the corner; each L_digest is recomputed from the stored L matrix; '
            'the endpoint ranks, trial indices, spectra, levels and float values must '
            'match the sorted trials; min_rho, max_rho, the exact-check count, the sign '
            'tallies, the nearest-to-zero extremes and the minimum exact point are '
            'recomputed; and float_evaluations must dominate the recorded trials and '
            'negatives. The top-level and per-group key sets are closed.',
            'continuum_c4_results.json is verified mathematically rather than '
            'by its own flags: the split identity is re-integrated exactly in the '
            'Q-span of e^q for every case with four distinct nodes, the opposite-vertex '
            'sextic matrix is rebuilt from its paths and its -1/72 minimum eigenvalue '
            're-derived from exact Rayleigh quotients, the hyperbolic matrix, the '
            'sinh(2) > 10/3 bound, the -2/3 upper bound and the -0.8134302... value '
            'are recomputed, and every multiplier-scan row must carry a strictly '
            'positive Kosaki and Laplace eigenvalue and a strictly negative reciprocal '
            'eigenvalue on the complete 4 x 4 x 2 grid, with samples equal to the row '
            'count and the tallies re-summed from the rows.',
            'the left-corner adoption log has closed key sets throughout; every '
            'family\'s raw key must be the canonical n/b/lam of its own fields, a '
            'duplicate semantic (n, b, lam) is refused, every shift list is a strictly '
            'sorted list of exact integers, verified_shifts and open_shifts are '
            'disjoint and together give required_shifts, and the rejected and '
            'missing_raw_files records carry their closed shapes with positive '
            'rational lam values and non-empty explanations.',
            'the manifest root must be a JSON object with its exact key set '
            'before any field is read; the on-disk scan and preflight() are wrapped so '
            'that a KeyError, TypeError, ValueError, ArithmeticError, IndexError or '
            'AttributeError inside them becomes a named refusal; and the entry point '
            'converts any residual intake exception into the same REFUSED message, so a '
            'malformed manifest root, a missing A or a zero-denominator rational exits '
            '1 with no traceback and no report.',
            'a min_pivot triple must also survive the float conversion '
            'compact() performs: the decimal has to convert to a finite strictly '
            'positive float, so 1e999 (inf) and 1e-999 (0.0) are refused even when '
            'their digit counts place them inside the permitted exponent band.',
            'single-shift coverage and multi-shift multiplier-combination '
            'coverage are separate tables in the verifier, the log and this report. '
            'Only a record whose canonical target is the single term [k, 0, 1] '
            'states W_k >= 0; a multi-term record states a Polya combination such as '
            'W_4 + t W_2 >= 0 on its interval, and a merged per-k table would have '
            'reported standalone left-corner coverage for k >= 4 that no certificate '
            'states. On the left corner only k = 2,3 are single-shift; the report '
            'quotes the combination table with its (b, lam, j), its expansion and '
            'its covered interval.',
            'every corollary statement carries its certified degree range: '
            '(E_{4,n}) for 4 <= n <= 36 and the Lieb-type (L_{n,4}) for 1 <= n <= 36, '
            '(L_{4,n}) for 4 <= n <= 36, with no unbounded degree claim anywhere in '
            'the file.',
            'the 692 exact rational corner-watch evaluations are recomputed '
            'from the recorded (x1, x2, L_entries) in exact rational arithmetic, '
            'independently of the stored sign, digit counts and value strings: each '
            'must be strictly positive, carry the recorded sign and digit counts and '
            'equal the quoted exact_value where one is quoted. A point whose L matrix '
            'is zeroed, or an endpoint whose value is replaced by another rational, '
            'aborts the run with no report written.',
            'no committed script in this directory raises ModuleNotFoundError '
            'on a clean checkout. The optional numerical search stack is resolved by '
            'solvers/probe_stack.py, which inserts only directories that exist, '
            'imports nothing out-of-tree at load time and turns a missing stack into '
            'one message; the drivers take --solver-dir, and extract_probe_certs.py '
            'takes --probe-dir and exits cleanly when the optional probes directory '
            'is absent, since the certificates it extracted are already committed '
            'under certs/.',
        ],
        'resources': {'gpu': 'none', 'slurm': 'none', 'threads': 1},
    }
    findings['sha256'] = sha256_tree(ROOT, {OUT.name, SUMS.name})
    findings['sha256_count'] = len(findings['sha256'])
    findings['sha256_note'] = ('sha256 of every file under phase5_general_m except '
                               'this file and SHA256SUMS.json; SHA256SUMS.json covers '
                               'every file of the directory including this file')
    OUT.write_text(json.dumps(findings, indent=2, sort_keys=True, allow_nan=False) + '\n')

    sums = sha256_tree(ROOT, {SUMS.name})
    SUMS.write_text(json.dumps({
        'sha256': sums,
        'count': len(sums),
        'covers': 'every file under phase5_general_m except SHA256SUMS.json itself, '
                  'including FINDINGS_PHASE5_GENERAL_M.json',
        'lean': 'not_run',
        'external_audit': 'not_run'}, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'findings': OUT.name,
                      'findings_nested_hashes': findings['sha256_count'],
                      'sums_hashed_files': len(sums),
                      'verifier_result': findings['verifier']['result']}, sort_keys=True))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except LogError as error:
        print('make_findings: REFUSED: %s' % (error,), file=sys.stderr)
        sys.exit(1)
    except (OSError, KeyError, TypeError, ValueError, ArithmeticError,
            IndexError, AttributeError, RecursionError) as error:
        # The intake is written to route every malformed certificate, log line
        # or search log into a LogError; this guard keeps a defect in that
        # routing from escaping as a traceback instead of a refusal.
        print('make_findings: REFUSED: unreadable evidence (%s): %s'
              % (type(error).__name__, error), file=sys.stderr)
        sys.exit(1)
