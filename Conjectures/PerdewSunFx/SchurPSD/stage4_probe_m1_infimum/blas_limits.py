"""Avoid nested BLAS worker teams on these small matrix products."""
import ctypes, numpy, scipy.linalg
def local_serial():
    for path in set(line.split()[-1] for line in open('/proc/self/maps') if 'openblas' in line):
        lib=ctypes.CDLL(path)
        for name in ['scipy_openblas_set_num_threads64_','scipy_openblas_set_num_threads','openblas_set_num_threads']:
            if hasattr(lib,name):
                getattr(lib,name)(1)
