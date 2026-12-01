"""Verify the first differing terms of OEIS A401730 and A401732, using Python 3.8+."""

from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


LIMIT = 627_503_752_500_625


def primes_through(bound):
    primes = []
    for candidate in range(2, bound + 1):
        if all(candidate % p for p in primes if p <= isqrt(candidate)):
            primes.append(candidate)
    return primes


def primorial_weights(primes):
    weight = 1
    weights = {}
    for p in primes:
        weights[p] = weight
        weight *= p
    return weights


def enumerate_hits(limit):
    """Return sorted (k, numerator, weight) hits and support/leaf audit counts."""
    if not 1 <= limit <= LIMIT:
        raise ValueError("limit lies outside the proven cutoff")
    primes = primes_through(43)
    weights = primorial_weights(primes)
    if len(primes) != 14 or 13 * limit >= prod(primes):
        raise ValueError("prime cutoff failed")

    hits = [(1, 0, 0)]
    retained_supports = 0
    leaves = 0

    def visit(support, radical, i, k, numerator, weight):
        nonlocal leaves
        if i == len(support):
            leaves += 1
            if numerator % weight == 0:
                hits.append((k, numerator, weight))
            return
        p = support[i]
        for exponent in range(1, p):
            if k > limit:
                break
            visit(support, radical, i + 1, k,
                  numerator + exponent * (radical // p),
                  weight + exponent * weights[p])
            k *= p

    for size in range(1, 14):
        for support in combinations(primes, size):
            radical = prod(support)
            if radical > limit or sum(weights[p] for p in support) >= size * radical:
                continue
            retained_supports += 1
            # k initially contains one copy of each prime, including unvisited ones.
            visit(support, radical, 0, radical, 0, 0)
    return sorted(hits), retained_supports, leaves


def direct_hits(limit):
    """Factor every integer through a small limit and use reduced Fraction arithmetic."""
    primes = primes_through(limit)
    weights = primorial_weights(primes)
    hits = [(1, 0, 0)]
    for k in range(2, limit + 1):
        remaining = k
        total = Fraction(0)
        weight = 0
        valid = True
        for p in primes:
            if remaining == 1:
                break
            exponent = 0
            while remaining % p == 0:
                exponent += 1
                remaining //= p
            if exponent >= p:
                valid = False
                break
            if exponent:
                total += Fraction(exponent, p)
                weight += exponent * weights[p]
        if valid and total.numerator % weight == 0:
            hits.append((k, total.numerator, weight))
    return hits


def main():
    control_limit = 5005
    expected = direct_hits(control_limit)
    control_hits, _, _ = enumerate_hits(control_limit)
    if control_hits != expected:
        raise ArithmeticError("direct-factorization control failed")

    hits, supports, leaves = enumerate_hits(LIMIT)
    multiples = [k for k, _, _ in hits]
    equal = [k for k, numerator, weight in hits if numerator == weight]
    first = next(i for i, pair in enumerate(zip(multiples, equal), start=1)
                 if pair[0] != pair[1])
    if (first, multiples[first - 1], equal[first - 1]) != (10, 50_726_876_775_575, LIMIT):
        raise ArithmeticError("the reported result does not match the computed rank")
    print(f"Direct control passed through {control_limit}")
    print(f"Supports retained: {supports}; non-unit exponent vectors tested: {leaves}")
    print("k\tA083345(k)\tA276085(k)")
    for row in hits:
        print(*row, sep="\t")
    print(f"First difference at term {first}: {multiples[first-1]} and {equal[first-1]}")


if __name__ == "__main__":
    main()
