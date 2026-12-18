"""Compile the angular quadrature in a private temporary directory."""
from contextlib import contextmanager
import os
import subprocess
import tempfile

from kernels import HERE
from solver import load_engine


@contextmanager
def engine():
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        target = os.path.join(tmp, 'angular.so')
        subprocess.run(['g++', '-O3', '-std=c++17', '-fPIC', '-shared',
                        str(HERE / 'angular.cpp'), '-o', target],
                       check=True, env={**os.environ, 'TMPDIR': tmp})
        load_engine(target)
        yield
