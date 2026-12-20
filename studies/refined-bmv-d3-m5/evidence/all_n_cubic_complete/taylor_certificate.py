"""Exact integer Taylor enclosures in x = N * eps, on the unit interval."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import islice
from math import comb, factorial, lcm

from flint import fmpz_mat, fmpz_poly

from interior_taylor import axis_bound


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


@dataclass(frozen=True)
class Jet:
    coefficients: tuple
    mass: int
    error: int


def axis_jets(bases, shift, n, orders, truncation, precision):
    """Enclose precision * (3/max_rate)^k times the origin derivative.

    The coefficient signs alternate because L(s)^d = s^d times the integral
    of exp(-eps*s*sum(t)), where each integration variable lies in [0,1].
    Thus evaluation at x=-1 gives the exact absolute coefficient sum.
    """
    max_rate = max(3*shift + m for m, _, _ in bases)
    powers_n = [n**j for j in range(truncation+1)]
    moments = {}
    for _, step, degree in bases:
        if (step, degree) not in moments:
            moments[step, degree] = [3**(j+degree)*sum(
                (-1)**(degree-i)*comb(degree,i)*(step+i)**(j+degree)
                for i in range(degree+1)) for j in range(truncation+1)]
    endpoints = {n*(3*shift+m)+3*(step+i) for m,step,degree in bases
                 for i in range(degree+1)}
    rates = {3*shift+m for m,_,_ in bases}
    degree_max = max(degree for _,_,degree in bases)
    for order in orders:
        denominator = max_rate**order
        point_denominator = denominator*n**order
        point_powers = {a:a**order for a in endpoints}
        small_powers = {a:[a**(order-h) for h in range(min(order,degree_max+truncation)+1)]
                        for a in rates}
        binomial = [comb(order,j) for j in range(min(order,degree_max+truncation)+1)]
        row = []
        for m, step, degree in bases:
            if degree > order:
                row.append(Jet((),0,0))
                continue
            a = 3*shift+m
            assert a*n > 3*(step+degree)
            local = moments[step,degree]
            coefficients = tuple(precision * binomial[degree+j] * small_powers[a][degree+j]
                                 * local[j] // (denominator*powers_n[j])
                                 for j in range(min(order-degree,truncation)+1))
            assert all(c >= 0 for c in coefficients)
            absolute = precision*n**degree * sum(
                (-1)**(degree-i) * comb(degree,i) * point_powers[n*a+3*(step+i)]
                for i in range(degree+1))
            mass = ceil_div(absolute,point_denominator)
            error = mass - sum(coefficients)
            assert error >= 0
            row.append(Jet(tuple((-1)**j*c for j,c in enumerate(coefficients)),mass,error))
        yield row


def axis_labels(key):
    m,r,u,v,unused,y,z,e = key
    assert unused == 0
    return (m,u,y),(r,v,z),e


def q_chart(polynomial):
    """Rewrite the r=0 sector using 1/Lq = eps + exp(-eps*q)/Lq."""
    result = defaultdict(Fraction)
    for key,c in polynomial.items():
        m,r,u,v,x,y,z,e = key
        if r != 0:
            result[key] += c
            continue
        d = 6-v-z
        assert d >= 0
        for j in range(d+1):
            result[m,r,u,v+j,x,y,6-v-j,e+d-j] += c*comb(d,j)
    return {key:c for key,c in result.items() if c}


def coefficient_table(polynomial, threshold, reverse=False):
    beta,gap = [sorted({axis_labels(key)[axis] for key in polynomial}) for axis in range(2)]
    if reverse:
        beta,gap = gap,beta
    beta_lookup,gap_lookup = ({basis:i for i,basis in enumerate(axis)} for axis in (beta,gap))
    degree = max(key[-1] for key in polynomial)
    denominator = lcm(*(c.denominator for c in polynomial.values()))
    entries = defaultdict(lambda:[0]*(degree+1))
    for key,c in polynomial.items():
        b,q,e = axis_labels(key)
        if reverse:
            b,q = q,b
        integer = denominator*c
        assert integer.denominator == 1
        entries[beta_lookup[b],gap_lookup[q]][e] += int(integer)*threshold**(degree-e)
    return beta,gap,dict(entries),degree


class Packing:
    def __init__(self, bound):
        self.bytes = (bound.bit_length()+8)//8
        self.bits = 8*self.bytes
        self.radix = 1 << self.bits

    def pack(self, coefficients):
        return sum(c << (self.bits*j) for j,c in enumerate(coefficients))

    @cache
    def parameters(self, length):
        mask = (1 << (self.bits*length))-1
        adjustment = mask//(self.radix-1)*(self.radix//2)
        return mask,adjustment

    def unpack(self, value, length):
        mask,adjustment = self.parameters(length)
        digits = ((int(value)+adjustment)&mask).to_bytes(length*self.bytes,'little')
        return [int.from_bytes(digits[i:i+self.bytes],'little')-self.radix//2
                for i in range(0,len(digits),self.bytes)]


def row_matrices(rows, packing):
    return (fmpz_mat([[packing.pack(jet.coefficients) for jet in row] for row in rows]),
            fmpz_mat([[jet.mass for jet in row] for row in rows]),
            fmpz_mat([[jet.error for jet in row] for row in rows]))


def table_matrices(bases, targets, entries, packing):
    return (fmpz_mat(len(bases),len(targets),[
                packing.pack(entries.get((i,j),()))
                for i in range(len(bases)) for j in range(len(targets))]),
            fmpz_mat(len(bases),len(targets),[
                sum(map(abs,entries.get((i,j),())))
                for i in range(len(bases)) for j in range(len(targets))]))


def exact_rectangle(polynomial, beta_shift, gap_shift, threshold, k, l):
    """Match each negative monomial to a positive monomial with spare capacity."""
    epsilon = Fraction(1,threshold)
    anchors = [(key,c) for key,c in sorted(polynomial.items())
               if key[:2] == (-2,0) and key[-1] == 0 and c > 0]
    scale = 2**96

    @cache
    def rounded_axis(order,shift,positive,negative):
        value = axis_bound(order,epsilon,shift,positive,negative)
        if value is not None:
            return ceil_div(scale*value.numerator,value.denominator)
        return None

    candidates = []
    for key,c in polynomial.items():
        if c >= 0:
            continue
        b,q,e = axis_labels(key)
        costs = []
        for index,(anchor,d) in enumerate(anchors):
            ba,qa,_ = axis_labels(anchor)
            beta = rounded_axis(k,beta_shift,ba,b)
            gap = rounded_axis(l,gap_shift,qa,q)
            if beta is not None and gap is not None:
                cost = -c*epsilon**e*beta*gap/(d*scale)
                costs.append((ceil_div(cost.numerator,cost.denominator),index))
        assert costs,key
        candidates.append(sorted(costs))
    charges = [0]*len(anchors)
    for costs in sorted(candidates,key=lambda row:row[0][0],reverse=True):
        cost,index = min(costs,key=lambda item:(charges[item[1]]+item[0],item))
        charges[index] += cost
    return {"start_indices":[k,l], "anchors":len(anchors), "negative_terms":len(candidates),
            "maximum_charge_numerator":max(charges), "maximum_charge_denominator":scale,
            "anchor_charges":[{"monomial":list(key), "charge_numerator":charge}
                              for (key,_),charge in zip(anchors,charges,strict=True)]}


def power_bounds(coefficients):
    lower = upper = coefficients[0]
    for c in coefficients[1:]:
        lower += min(c,0)
        upper += max(c,0)
    return lower,upper


@cache
def bernstein_factors(degree):
    total = factorial(degree)
    reciprocals = fmpz_poly([total//factorial(i) for i in range(degree+1)])
    return total,reciprocals,[factorial(degree-i) for i in range(degree+1)]


def bernstein_bounds(coefficients):
    """Round the exact Bernstein coefficient range outwards to integers."""
    degree = len(coefficients)-1
    while degree and not coefficients[degree]:
        degree -= 1
    floors,ceilings = bernstein_controls(coefficients[:degree+1])
    return min(floors),max(ceilings)


def bernstein_controls(coefficients):
    degree = len(coefficients)-1
    total,reciprocals,weights = bernstein_factors(degree)
    values = fmpz_poly([c*w for c,w in zip(coefficients,weights,strict=True)])*reciprocals
    nums = [int(values[i])*factorial(i) for i in range(degree+1)]
    denominator = total*total
    return ([c//denominator for c in nums], [ceil_div(c,denominator) for c in nums])


def strip_tail(controls, targets, anchor, shift, threshold, baseline, maximum, cache_bounds):
    """Bound each negative term at each coefficient of a common Bernstein basis."""
    anchor_index = targets.index(anchor)
    leaders = controls[anchor_index]
    if min(leaders) <= 0:
        return None
    negatives = [(basis,[(j,-c) for j,c in enumerate(row) if c<0])
                 for basis,row in zip(targets,controls,strict=True) if min(row)<0]
    scale = 2**96

    def charge(order):
        totals = [0]*len(leaders)
        for basis,amounts in negatives:
            key = order,basis
            if key not in cache_bounds:
                bound = axis_bound(order,Fraction(1,threshold),shift,anchor,basis)
                cache_bounds[key] = (None if bound is None else
                                     ceil_div(scale*bound.numerator,bound.denominator))
            bound = cache_bounds[key]
            if bound is None:
                return None
            for j,c in amounts:
                totals[j] += c*bound
        if any(c >= d*scale for c,d in zip(totals,leaders,strict=True)):
            return None
        return max(ceil_div(1_000_000*c,d*scale) for c,d in zip(totals,leaders,strict=True))

    high = baseline
    while high <= maximum:
        bound = charge(high)
        if bound is not None:
            low = max(basis[2] for basis in targets)
            while low < high:
                middle = (low+high)//2
                candidate = charge(middle)
                if candidate is not None:
                    high,bound = middle,candidate
                else:
                    low = middle+1
            return high,bound
        high = ceil_div(5*high,4)
    return None


def exact_strip(polynomial, shift, tail_shift, threshold, orders, anchor, *,
                reverse=False, truncation=32, precision=2**192, maximum=1800):
    bases,targets,entries,degree = coefficient_table(polynomial,threshold,reverse)
    max_entry = max(sum(map(abs,entry)) for entry in entries.values())
    rows = axis_jets(bases,shift,threshold,orders,truncation,precision)
    length = truncation+degree+1
    cache_bounds = {}
    tails = {}
    for first in range(orders.start,orders.stop,16):
        jets = list(islice(rows,16))
        max_jet = max(jet.mass for row in jets for jet in row)
        packing = Packing(max_entry*max_jet*len(bases))
        packed,_,errors = row_matrices(jets,packing)
        table,mass = table_matrices(bases,targets,entries,packing)
        polys,errors = packed*table,errors*mass
        for i in range(len(jets)):
            coefficients = [packing.unpack(polys[i,j],length) for j in range(len(targets))]
            uncertainty = [int(errors[i,j]) for j in range(len(targets))]
            for range_method in (power_bounds,bernstein_bounds):
                bounds = [range_method(p) for p in coefficients]
                bands = [(lo-e,) for (lo,_),e in zip(bounds,uncertainty,strict=True)]
                result = strip_tail(bands,targets,anchor,tail_shift,threshold,100,
                                    min(maximum,350 if reverse else 175),cache_bounds)
                if result is not None:
                    tails[first+i] = (*result,range_method.__name__)
                    break
            else:
                controls = [[c-e for c in bernstein_controls(p)[0]]
                            for p,e in zip(coefficients,uncertainty,strict=True)]
                result = strip_tail(controls,targets,anchor,tail_shift,threshold,100,maximum,cache_bounds)
                if result is None:
                    leader = targets.index(anchor)
                    print('strip failure',first+i,'leader sign',min(controls[leader])>0,
                          'constant and error bits',coefficients[leader][0].bit_length(),
                          uncertainty[leader].bit_length(),flush=True)
                    raise ArithmeticError(f'No tail for frozen order {first+i}')
                tails[first+i] = (*result,'coupled_bernstein')
        print('strip',shift,tail_shift,'through',first+len(jets)-1,'max cutoff',
              max(t[0] for t in tails.values()),flush=True)
    return tails


def exact_box(polynomial, beta_shift, gap_shift, threshold, selected, *,
              truncation=32, precision=2**192, zero=False):
    """Certify the selected pairs, or check their complete zero polynomials."""
    bases,targets,entries,degree = coefficient_table(polynomial,threshold)
    beta_orders = sorted(selected)
    gap_orders = sorted({l for row in selected.values() for l in row})
    beta_jets = list(axis_jets(bases,beta_shift,threshold,beta_orders,truncation,precision))
    gap_jets = list(axis_jets(targets,gap_shift,threshold,gap_orders,truncation,precision))
    gap_index = {l:j for j,l in enumerate(gap_orders)}
    max_beta = max(jet.mass for row in beta_jets for jet in row)
    max_gap = max(jet.mass for row in gap_jets for jet in row)
    mass_table = sum(sum(map(abs,entry)) for entry in entries.values())
    packing = Packing(max(max_gap, max_beta*mass_table*max_gap))
    table,table_mass = table_matrices(bases,targets,entries,packing)
    gap_packed,gap_mass,gap_error = (matrix.transpose() for matrix in row_matrices(gap_jets,packing))
    length = 2*truncation+degree+1
    stats = defaultdict(int)
    failures = []
    for first in range(0,len(beta_orders),8):
        block = beta_jets[first:first+8]
        beta_packed,beta_mass,beta_error = row_matrices(block,packing)
        active_gaps = sorted({l for k in beta_orders[first:first+8] for l in selected[k]})
        active_columns = [gap_index[l] for l in active_gaps]
        active_index = {l:j for j,l in enumerate(active_gaps)}

        def columns(matrix):
            return fmpz_mat([[matrix[i,j] for j in active_columns] for i in range(len(targets))])

        polys = (beta_packed*table) * columns(gap_packed)
        errors = ((beta_error*table_mass)*columns(gap_mass) +
                  (beta_mass*table_mass)*columns(gap_error))
        for i,k in enumerate(beta_orders[first:first+len(block)]):
            for l in selected[k]:
                j = active_index[l]
                stats['pairs'] += 1
                e = int(errors[i,j])
                coefficients = packing.unpack(polys[i,j],length)
                if zero:
                    assert e == 0 and not any(coefficients),(k,l)
                    continue
                power_lower = power_bounds(coefficients)[0]
                if power_lower > e:
                    stats['power'] += 1
                    continue
                if bernstein_bounds(coefficients)[0] > e:
                    stats['bernstein'] += 1
                    continue
                failures.append((k,l))
                if len(failures) <= 10:
                    print('box inconclusive',k,l,'constant and error bits',
                          coefficients[0].bit_length(),e.bit_length(),flush=True)
        if not zero:
            print('box through',beta_orders[first+len(block)-1],
                  'checked',stats['pairs'],'Bernstein',stats['bernstein'],
                  'inconclusive',len(failures),flush=True)
    return dict(stats),failures
