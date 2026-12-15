"""Continuous trace means by a single upper-bidiagonal block exponential."""
from math import factorial
import numpy as np
from scipy.linalg import expm


def coefficient_blocks(h, b, order):
    """Return Taylor blocks [t^j] exp(diag(h)+t*b), 0 <= j <= order."""
    d = len(h)
    matrix = np.diag(np.tile(h, order+1)).astype(b.dtype)
    for j in range(order):
        matrix[j*d:(j+1)*d,(j+1)*d:(j+2)*d] = b
    first = expm(matrix)[:d,:]
    return first.reshape(d, order+1, d).transpose(1, 0, 2)


def evaluate(h, b, orders, beta=None):
    coeff = coefficient_blocks(h, b, max(orders))
    values = {}
    for m in orders:
        lhs = factorial(m)*np.trace(coeff[m]).real
        e = np.exp(h/(2*m))
        balanced = np.trace(np.linalg.matrix_power(e[:,None]*b*e[None,:],m)).real
        values[m] = (lhs, balanced, None if beta is None else
                     np.exp(np.linalg.eigvalsh(np.diag(h)+m*beta)).sum())
    return values

