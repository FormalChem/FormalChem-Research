"""Rational radial-data replay for the Li5 collective angular candidate."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import time

from he4_radial import RadialProblem, proposal, replay_level

BETA = Q("2.5174")
THETA = Q(".47")
U = Q("-7.49702")
RAMP = Q(".14")
B = (Q(".75"), Q(2))
D = (Q("2.138995"), Q(".632045"))
RATE = (Q(".2178"), Q(".57248"))
GEOMETRY_TARGET = Q("38.54")
KN = tuple(map(Q, ("0",".12",".27",".43",".62",".85","1.12","1.45","1.85","2.35",
                   "3","4","5.5","8","12","20","40","80","160")))
FIELD = tuple(map(Q, ("0","-.31831","-.71829","-1.34656","-2.47328","-3.80668",
    "-5.07773","-6.20809","-7.15404","-7.89955","-8.32588","-8.68620","-9.02811",
    "-9.13245","-8.92239","-8.01355","-5.18233",".91745","13.19897")))
PROBLEM = RadialProblem(3,BETA,KN,FIELD)
P_EFFECTIVE_ELL = Q(".64455")
assert P_EFFECTIVE_ELL*(P_EFFECTIVE_ELL+1) <= 2*(1-THETA)
THRESHOLDS = ((0,0,Q("-13.57"),-13.562),
              (0,1,Q("-10.184"),-10.175),
              (0,2,Q("-9.0"),-8.8),
              (P_EFFECTIVE_ELL,0,Q("-9.886"),-9.877))


def replay(path):
    start = time.monotonic()
    infos = json.loads(Path(path).read_text())
    assert len(infos) == len(THRESHOLDS)
    radial = [replay_level(info,ell,ncut,tau,PROBLEM)
              for info,(ell,ncut,tau,_) in zip(infos,THRESHOLDS)]
    occupation = 2*THRESHOLDS[0][2]+2*THRESHOLDS[1][2]+min(THRESHOLDS[2][2],THRESHOLDS[3][2])
    conditional_margin = occupation+GEOMETRY_TARGET-BETA*U
    assert conditional_margin > 0
    print(json.dumps(dict(status="radial_replayed_geometry_unverified",radial=radial,
                          occupation=str(occupation),geometry_target=str(GEOMETRY_TARGET),
                          conditional_margin=str(conditional_margin),seconds=time.monotonic()-start),
                     indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data")
    parser.add_argument("--propose",action="store_true")
    args = parser.parse_args()
    if args.propose:
        path = Path(args.data)
        data = json.loads(path.read_text()) if path.exists() else []
        for level,(ell,ncut,tau,_) in zip(data,THRESHOLDS):
            replay_level(level,ell,ncut,tau,PROBLEM)
        for threshold in THRESHOLDS[len(data):]:
            ncut = threshold[1]
            level = proposal(*threshold,PROBLEM)
            print("proposed",ncut,threshold[2],len(level["knots"]),flush=True)
            data.append(level)
            path.write_text(json.dumps(data,indent=2)+"\n")
    replay(args.data)
