#!/usr/bin/env python3
"""The optional numerical search stack behind the historical drivers.

The search drivers in this directory (``quartic_push.py``,
``quartic_push_reduced.py``, ``quintic_left_corner.py``, and the extraction
utility ``extract_probe_certs.py``) are kept for provenance: they produced the
raw payloads under ``solvers/raw/`` and the one-off probe outputs of the Phase-5
design tree, from which the certificates under ``certs/`` were assembled.  None
of them is needed to replay a single certificate -- ``certs/**/*.json`` are
self-contained and ``verify_phase5_general_m.py`` replays them with the standard
library alone.

That numerical stack is not part of this directory, so on a clean checkout it
may be absent.  This module is the one place that resolves it:

* nothing here imports a third-party or out-of-tree module at load time, so
  every driver stays importable, and ``--help``-able, when only
  ``phase5_general_m/`` is present;
* a directory that is absent is skipped instead of being inserted as a
  non-existent ``sys.path`` entry;
* an actual run without the stack exits with one message naming what is
  missing, instead of a ``ModuleNotFoundError`` escaping from an incidental
  import halfway through a script.

``--solver-dir`` on any driver prepends a directory of its own, for a checkout
that carries the stack somewhere else.
"""
import importlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent                       # .../phase5_general_m
BMV = ROOT.parent                        # .../RefinedBMV

# The directories the drivers used, in their original order.  Each is inserted
# back to front by ``add_paths``, so the Phase-5 probe tree wins the shared
# module names (``affine``, ``kernels``, ``faces``) of the earlier packages.
DIRECTORIES = ('frontier_beyond', 'kernel_general', 'general_m_frontier_r6',
               'assault_quartic', 'phase5_design/probes_5a')

MESSAGE = (
    '%(driver)s: the optional numerical search stack is not available '
    '(%(error)s).\n'
    'This driver is a provenance script: the payloads it produced are '
    'committed\nunder solvers/raw/ and the certificates extracted from them '
    'under certs/, and\nverify_phase5_general_m.py replays those without the '
    'stack. A checkout that\ncarries the stack can be named with --solver-dir.')


def add_paths(extra=()):
    """Insert the optional module directories that exist; return the ones used.

    The default directories are inserted back to front, so the Phase-5 probe
    tree keeps the highest priority among them.  Explicit ``--solver-dir``
    entries are inserted afterwards, each at index 0, so they end up strictly
    ahead of every default directory: an explicitly named solver directory
    always wins over a legacy or default ``quintic`` module.
    """
    used_default = []
    for name in DIRECTORIES:
        path = Path(name)
        if not path.is_absolute():
            path = BMV / name
        if path.is_dir():
            sys.path.insert(0, str(path))
            used_default.append(str(path))
    used_extra = []
    for name in extra:
        path = Path(name)
        if not path.is_absolute():
            path = BMV / name
        if path.is_dir():
            used_extra.append(str(path))
    for path in reversed(used_extra):
        sys.path.insert(0, path)
    return used_extra + used_default


def require(driver, module):
    """Import ``module`` from the optional stack, or exit with one message."""
    try:
        return importlib.import_module(module)
    except ImportError as error:
        sys.exit(MESSAGE % {'driver': driver, 'error': error})
