"""Check small square arrays and the constants in the accompanying note."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def row_count(n, r):
    """Count arrays directly by keeping the last row and its multiplicity."""
    end = n - 1 - r
    previous = {}
    for i in range(n):
        current = {}
        for start in range(end + 1):
            if i == 0 and start != 0:
                continue
            for increments in product((0, 1), repeat=n - 1):
                row = [start]
                for step in increments:
                    row.append(row[-1] + step)
                if row[-1] > end or (i == n - 1 and row[-1] != end):
                    continue
                if any(abs(value - max(i, j)) > r for j, value in enumerate(row)):
                    continue
                if i == 0:
                    current[tuple(row)] = 1
                    continue
                count = sum(
                    ways for above, ways in previous.items()
                    if all(row[j] - above[j] in (0, 1) for j in range(n))
                    and all(row[j] - above[j - 1] in (0, 1) for j in range(1, n))
                )
                if count:
                    current[tuple(row)] = count
        previous = current
    return sum(previous.values())


def determinant(matrix):
    """Fraction-free elimination on a square integer matrix."""
    size = len(matrix)
    if size == 0:
        return 1
    a = [list(row) for row in matrix]
    sign = previous_pivot = 1
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if a[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            a[pivot_row], a[k] = a[k], a[pivot_row]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(numerator, previous_pivot)
                if rem:
                    raise ArithmeticError("nonintegral elimination step")
        previous_pivot = pivot
    return sign * a[-1][-1]


def minor_count(n, r):
    """Sum complementary minors in the published path formula."""
    indices = list(combinations(range(n - 1), n - 1 - r))
    return sum(
        determinant([[comb(i + j, i) for j in cols] for i in rows])
        for rows in indices for cols in indices
    )


def square_sum_count(n, r):
    """Use the squared binomial minor sums from equation (1), before normalization."""
    indices = list(combinations(range(n - 1), r))
    return sum(
        sum(determinant([[comb(i, j) for j in cols] for i in rows])
            for cols in indices) ** 2
        for rows in indices
    )


def scaled_constant(r):
    """Return the rational factor of C_r and the power of pi multiplying it."""
    rational = Fraction(1, factorial(r))
    sqrt_pi_exponent = 0
    for j in range(1, r + 1):
        if j % 2:
            k = (j + 1) // 2
            rational *= Fraction(2 * factorial(2 * k), 4 ** k * factorial(k))
        else:
            rational *= 2 * factorial(j // 2)
            sqrt_pi_exponent -= 1
    t = r * (r - 1) // 2
    return rational ** 2 * Fraction(4) ** (r * r - t - 2 * r) / 3 ** (r * r), sqrt_pi_exponent


def main():
    for n in range(1, 8):
        counts = []
        for r in range(n):
            count = row_count(n, r)
            if count != minor_count(n, r) or count != square_sum_count(n, r):
                raise ValueError(f"counts disagree at n={n}, r={r}")
            counts.append(count)
        print(f"n={n}, all defects: {counts}")
    fixed_five = [minor_count(n, 5) for n in range(6, 11)]
    if fixed_five != [square_sum_count(n, 5) for n in range(6, 11)]:
        raise ValueError("the two determinant sums disagree at five defects")
    if fixed_five != [1, 923, 414638, 141905658, 44926520946]:
        raise ValueError("mismatch with OEIS A365469")
    print("A365469, n=6 through 10:", fixed_five)
    expected = [
        (Fraction(1, 12), 0), (Fraction(1, 324), -1), (Fraction(1, 4 * 3**9), -1),
        (Fraction(4, 3**16), -2), (Fraction(16, 3**23), -2),
        (Fraction(2**14, 3**34), -3), (Fraction(25 * 2**18, 3**45), -3),
    ]
    for r, want in enumerate(expected, start=1):
        factor, exponent = scaled_constant(r)
        if (factor, exponent) != want:
            raise ValueError(f"constant mismatch at r={r}")
        print(f"C_{r} = {factor} * pi^({exponent})")


if __name__ == "__main__":
    main()
