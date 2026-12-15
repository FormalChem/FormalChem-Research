from pathlib import Path
import sys
TRACK = Path(__file__).resolve().parents[1]
STAGE4 = TRACK.parent / 'stage4_track_4a1_lean_hermite'
sys.path.insert(0, str(STAGE4))
from cover import Engine, Q, T, U, L, NAME, PROBE, F, up
from candidate import candidate

if __name__ == '__main__':
    e = Engine('1.0999')
    template = (STAGE4/'taylor.lean.in').read_text()
    (TRACK/'proto/M1IntWitness.lean').write_text(template.replace('-- WITNESS',candidate(e)))
