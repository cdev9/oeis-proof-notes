"""Cross-check both OEIS sequences by descending primes without support pruning."""
from math import prod

# The source lists this value as a member of the smaller sequence.
LIMIT = 627_503_752_500_625
PRIMES = (47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2)
WEIGHTS = {p: prod(q for q in PRIMES if q < p) for p in PRIMES}

def main():
    # For n <= LIMIT the numerator is at most rad(n)*Omega(n).
    # A prime >= 53 would contribute at least 47# to the weight.
    if prod(PRIMES) <= (LIMIT.bit_length() - 1) * LIMIT:
        raise ArithmeticError("independent prime cutoff failed")
    hits = []
    visited = 0

    def visit(n, radical, factors, weight, start):
        nonlocal visited
        visited += 1
        if weight:
            # As each exponent is strictly between 0 and its prime,
            # each summand but one vanishes mod p, and gcd(num,rad)=1.
            numerator = sum(e * (radical // p) for p, e in factors)
            if numerator % weight == 0:
                hits.append((n, numerator, weight))
        for i in range(start, len(PRIMES)):
            p = PRIMES[i]
            value, exponent = n * p, 1
            while value <= LIMIT and exponent < p:
                visit(value, radical * p, factors + [(p, exponent)],
                      weight + exponent * WEIGHTS[p], i + 1)
                value *= p
                exponent += 1

    visit(1, 1, [], 0, 0)
    hits.sort()
    from verify import enumerate_hits

    fast_hits, _, _ = enumerate_hits(LIMIT)
    if [(1, 0, 0)] + hits != fast_hits:
        raise ArithmeticError("independent enumerations produced different hit tables")
    print("Both enumerations agree on every hit through", LIMIT)
    multiple = [1] + [n for n, _, _ in hits]
    equal = [1] + [n for n, numerator, weight in hits if numerator == weight]
    print("Candidates including 1:", visited)
    print("k | numerator | additive primorial weight")
    for hit in hits:
        print(*hit, sep=" | ")
    for index, (left, right) in enumerate(zip(multiple, equal), 1):
        if left != right:
            print(f"First difference at {index}: {left} versus {right}")
            break

if __name__ == "__main__":
    main()
