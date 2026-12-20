"""Squared curvature numerator for the interior scaling limit."""

from collections import defaultdict
from math import perm


ONE = {(0, 0, 0, 0): 1}
BETA = {(0, 0, 1, 0): 1}
DELTA = {(0, 0, 0, 1): 1}


def add(*terms):
    result = defaultdict(int)
    for term in terms:
        for key, coefficient in term.items():
            result[key] += coefficient
    return {key: coefficient for key, coefficient in result.items() if coefficient}


def scale(coefficient, term):
    return {key: coefficient * value for key, value in term.items()}


def mul(*terms):
    result = ONE
    for term in terms:
        product = defaultdict(int)
        for (m, n, i, j), u in result.items():
            for (p, q, k, l), v in term.items():
                product[m + p, n + q, i + k, j + l] += u * v
        result = {key: coefficient for key, coefficient in product.items() if coefficient}
    return result


def deriv3(term, *, delta):
    """Three times the partial derivative in beta or delta."""
    terms = defaultdict(int)
    for (m, n, i, j), coefficient in term.items():
        terms[m, n, i, j] += (n if delta else m) * coefficient
        if delta and j:
            terms[m, n, i, j-1] += 3*j*coefficient
        if not delta and i:
            terms[m, n, i-1, j] += 3*i*coefficient
    return {key: coefficient for key, coefficient in terms.items() if coefficient}


def with_exponent(m, n):
    return {(m, n, 0, 0): 1}


def squared_numerator():
    b, s = BETA, DELTA
    a = add(b, s)
    coeff_d = add(scale(2, s), scale(-2, mul(a, with_exponent(-3, 0))),
                  scale(2, mul(b, with_exponent(-3, -3))),
                  scale(-1, mul(s, a, b, with_exponent(-2, -1))))
    d1 = add(mul(a, b, add(scale(2, deriv3(coeff_d, delta=False)), scale(3, coeff_d))),
             scale(-6, mul(add(a, b), coeff_d)))
    z9 = add(mul(b, s, add(scale(2, deriv3(d1, delta=False)),
                            scale(-2, deriv3(d1, delta=True)), scale(3, d1))),
             mul(add(scale(6, b), scale(-12, s)), d1))

    def make_u(q, exp_1, exp_2):
        return add(scale(2, ONE), scale(-2, mul(add(ONE, q), exp_1)),
                   scale(-1, mul(q, q, exp_2)))

    u_a = make_u(a, with_exponent(-3, -3), with_exponent(-2, -2))
    u_b = make_u(b, with_exponent(-3, 0), with_exponent(-2, 0))
    v_a3 = add(mul(a, deriv3(u_a, delta=True)), scale(-6, u_a))
    u_b_prime3 = deriv3(u_b, delta=False)
    v_b3 = add(mul(b, u_b_prime3), scale(-6, u_b))
    w_b9 = add(mul(b, b, deriv3(u_b_prime3, delta=False)),
               scale(-12, mul(b, u_b_prime3)), scale(54, u_b))
    m_b3 = add(v_b3, scale(3, mul(b, u_b)))
    p9 = add(mul(add(mul(b, u_b, v_a3), mul(a, u_a, m_b3)), m_b3),
             scale(2, mul(a, u_a, add(mul(u_b, w_b9), scale(-1, mul(v_b3, v_b3))))))
    return add(mul(z9, z9, u_a, u_b, u_b, u_b), scale(-1, mul(s, s, s, s, p9, p9)))


def summarize(certificate):
    beta_max = max(m for m, _, _, _ in certificate)
    delta_max = max(n for _, n, _, _ in certificate)
    print('terms:', len(certificate), 'max exponent in thirds:', beta_max, delta_max)
    print('exponents:', sorted({(m,n) for m,n,_,_ in certificate}))
    print('joint maxima:', [(i,j,c) for (m,n,i,j),c in sorted(certificate.items())
                            if m == beta_max and n == delta_max])


def derivative_terms(certificate, beta_shift, delta_shift):
    return [(m + 3*beta_shift, n + 3*delta_shift, i, j, c*3**(i+j))
            for (m,n,i,j),c in certificate.items()]


def scan(certificate):
    for shift in (0, 4, 8, 12, 16, 20, 30):
        terms = derivative_terms(certificate, shift, shift)
        for i, j in [(20, 0), (40, 3), (75, 3), (50, 40), (40, 50), (100, 10),
                     (100, 100), (165, 20), (20, 165), (250, 200), (200, 250)]:
            v = sum(c * perm(i, k) * perm(j, l) * m**(i-k) * n**(j-l)
                    for m,n,k,l,c in terms if k <= i and l <= j)
            print(shift, i, j, (v>0)-(v<0))


if __name__ == '__main__':
    certificate = squared_numerator()
    summarize(certificate)
    scan(certificate)


def term_value(term, i, j):
    m,n,k,l,c=term
    if k>i or l>j:
        return 0
    return c*perm(i,k)*perm(j,l)*m**(i-k)*n**(j-l)


def slices(terms, fixed_count):
    for k in range(fixed_count):
        coefficients = defaultdict(int)
        for m,n,i,j,c in terms:
            if i <= k:
                coefficients[n,j] += c*perm(k,i)*m**(k-i)
        yield {degree:c for degree,c in coefficients.items() if c}


def row_value(exponent, degree, coefficient, order):
    if order < degree:
        return 0
    return coefficient*perm(order,degree)*exponent**(order-degree)


def row_tail(row, upper_bound):
    negatives = [(m,k,c) for (m,k),c in row.items() if c<0]
    if not negatives:
        return 0
    (m,k),c = max(row.items())
    if c < 0:
        return None

    def valid(order):
        if not all(l*(order+1-k)<=m*(order+1-j) for l,j,_ in negatives):
            return False
        return row_value(m,k,c,order) + sum(row_value(l,j,d,order) for l,j,d in negatives) > 0

    if not valid(upper_bound):
        return None
    lower = max(degree for _,degree in row)
    while lower < upper_bound:
        middle = (lower + upper_bound)//2
        if valid(middle):
            upper_bound = middle
        else:
            lower = middle + 1
    return lower


def covers(leading, term, i, j):
    m,n,k,l,_ = leading
    p,q,a,b,_ = term
    return (p <= m and q <= n and p*(i+1-k) <= m*(i+1-a)
            and q*(j+1-l) <= n*(j+1-b))


def verify_rectangle_tail(terms, i, j):
    m, n = max(t[0] for t in terms), max(t[1] for t in terms)
    leading = {t:term_value(t, i, j) for t in terms if t[:2] == (m,n) and t[4]>0}
    charges = defaultdict(int)
    for term in terms:
        if term[4] < 0:
            chosen = max((lead for lead in leading if covers(lead, term, i, j)), key=leading.get)
            charges[chosen] -= term_value(term, i, j)
    assert all(amount < leading[lead] for lead,amount in charges.items())
    return max(charges[lead]/leading[lead] for lead in charges)


def verify_strip(terms, fixed_count, start):
    rows = list(slices(terms, fixed_count))
    tails = [row_tail(row, 2000) for row in rows]
    failed = [i for i,tail in enumerate(tails) if tail is None]
    if failed:
        raise AssertionError(f'Missing tail bounds at fixed orders {failed}')
    pairs = {pair for row in rows for pair in row}
    jets = {pair:[row_value(*pair, 1, j) for j in range(max(tails))] for pair in pairs}
    checked = 0
    first_nonzero = None
    for i,(row,tail) in enumerate(zip(rows,tails,strict=True)):
        terms = [(jets[pair],c) for pair,c in row.items()]
        for j in range(start,tail):
            value = sum(c*seq[j] for seq,c in terms)
            if value < 0:
                raise AssertionError(f'Negative derivative at ({i}, {j})')
            if value and first_nonzero is None:
                first_nonzero = (i,j)
            checked += 1
    return max(tails), checked, first_nonzero


def verify_interior():
    i, j = 500, 250
    certificate = squared_numerator()
    terms = derivative_terms(certificate, 21, 8)
    print('interior large-index rectangle maximum charge ratio:',
          verify_rectangle_tail(terms,i,j), flush=True)
    print('interior beta-index strip (tail, checks, first positive):',
          verify_strip(terms,i,0), flush=True)
    terms = [(n,m,l,k,c) for m,n,k,l,c in terms]
    print('interior delta-index strip (tail, checks, first positive):',
          verify_strip(terms,j,i), flush=True)
