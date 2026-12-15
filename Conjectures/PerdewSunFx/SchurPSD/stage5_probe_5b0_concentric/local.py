"""3D Schur dual with spatially varying Gaussian widths. All distances in original units."""
from pathlib import Path
import sys,json,time
import numpy as np
import scipy
from scipy.special import roots_legendre
from scipy.optimize import minimize
from scipy.interpolate import PchipInterpolator
ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'stage4_track_4b2_beyond_m1'
sys.path.insert(0,str(OLD))
from contact import nodes, ShellDual, PS, exact_cloud
import gates
CASES=[('lane',2),('lane',3),('lane',4),('p0',8),('p0',64)]
