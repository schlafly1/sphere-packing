"""Locate the schlafly1/realfp checkout that the migrated N=6 scripts work with.

The scripts in this directory (formerly realfp's grid/n6/) read or import files of a realfp
checkout: grid/gen_nd.py, and the RealFPMathlib/ sources. Since they no longer live inside
realfp, the checkout is found as follows, in order:

  1. REALFP_DIR, if set (the realfp repository root, or its RealFPMathlib/ subdirectory);
  2. the current directory, if it is a realfp root or a RealFPMathlib/ directory inside one
     (the documented invocations run the generators from the realfp checkout);
  3. a directory RealFPMathlib/ or .lake/packages/realfp_mathlib/ below the current directory.

If none matches, the script stops with a message. Nothing here changes the generated output."""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _root_of(p):
    p = os.path.abspath(p)
    if os.path.isfile(os.path.join(p, 'grid', 'gen_nd.py')):
        return p
    if os.path.basename(p) == 'RealFPMathlib' and os.path.isfile(os.path.join(p, '..', 'grid', 'gen_nd.py')):
        return os.path.abspath(os.path.join(p, '..'))
    return None


def realfp_root():
    env = os.environ.get('REALFP_DIR')
    if env:
        r = _root_of(env)
        if r:
            return r
        sys.exit('REALFP_DIR=%s is not a realfp checkout (no grid/gen_nd.py there or in its parent)' % env)
    cwd = os.getcwd()
    for c in (cwd, os.path.join(cwd, 'RealFPMathlib'), os.path.join(cwd, '.lake', 'packages', 'realfp_mathlib')):
        r = _root_of(c)
        if r:
            return r
    sys.exit('%s: cannot find the realfp checkout. Set REALFP_DIR to the realfp repository root, '
             'or run from the realfp checkout (repository root or RealFPMathlib/).' % os.path.basename(sys.argv[0]))


def realfp_mathlib():
    return os.path.join(realfp_root(), 'RealFPMathlib')


def add_grid_to_path():
    """Make realfp's grid/gen_nd.py importable."""
    sys.path.insert(0, os.path.join(realfp_root(), 'grid'))
