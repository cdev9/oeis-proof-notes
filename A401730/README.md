# First difference between A401730 and A401732

**The first differing index is 10** (the first term has index 1). The tenth terms are 50,726,876,775,575 for A401730 and 627,503,752,500,625 for A401732.

Antti Karttunen's November 2026 entries listed both values and identified the smaller one as a difference. They left its minimality open. The following finite calculation proves that the two lists agree through their first nine terms and determines the next entry in each. [A401730, pinned OEIS export](https://github.com/oeis/oeisdata/blob/5a2bbe4e2ce4b3305cd79b97086d1bf308a33fb7/seq/A401/A401730.seq) · [A401732, same export](https://github.com/oeis/oeisdata/blob/5a2bbe4e2ce4b3305cd79b97086d1bf308a33fb7/seq/A401/A401732.seq)

## Lean verification

Imagine two clubs that admit positive integers in increasing order. Both clubs start with the same rule about prime factors. Each then calculates two numbers from those factors. The first club admits an integer if one result divides the other evenly. The second requires the two results to be equal. Every member of the second club also belongs to the first. The question was how far down their membership lists you can read before the names differ.

Lean checked that the first nine entries agree. At entry ten, the first club admits 50,726,876,775,575. At that number, its two results are 135,504 and 67,752, exactly a factor of two apart. The second club’s tenth member is 627,503,752,500,625. The proof shows why only fourteen primes could matter below this cutoff and checks every remaining possibility, ruling out an earlier difference. [Standalone Lean proof](Verified.lean) · [Verification receipt](lean-verification.json)

## Definitions

Both lists include 1. For any other candidate, write $k=\prod_{p\in S}p^{e_p}$ over its distinct prime factors and require $1\leq e_p<p$ for each $p\in S$. Let $P(t)$ be the product of all primes strictly smaller than $t$. For example, $P(5)=2\cdot 3=6$ and $P(2)=1$ (the empty product). Set

```math
R=\prod_{p\in S}p,\qquad U=\sum_{p\in S}e_p\frac{R}{p},\qquad V=\sum_{p\in S}e_p P(p).
```

Here $U/R=\sum_{p\in S}e_p/p$ is already in lowest terms. Indeed, modulo each $p\in S$ only the term $e_p R/p$ survives, and it is nonzero. Thus $U$ and $V$ are the values of OEIS sequences A083345 and A276085 at $k$, respectively. The tests for A401730 and A401732 are $V\mid U$ and $V=U$, respectively.

## Finite cutoff

Take $M=627{,}503{,}752{,}500{,}625$. The product of the first 14 primes is $P(47)=13{,}082{,}761{,}331{,}670{,}030>13M$. Therefore any $k\le M$ has at most 13 distinct prime factors. Since every $e_p/p<1$,

```math
U < \lvert S\rvert R \le 13M < P(47).
```

If $S$ contained a prime at least 47, its contribution to $V$ would be at least $P(47)$. That would give $V>U>0$, excluding $k$ from both lists. Thus every eligible $k\le M$ uses only primes through 43.

For each nonempty subset $S$ of these primes with at most 13 elements, the verifier computes its radical $R$. If $R>M$, the support is too large. If $\sum_{p\in S}P(p)\ge \lvert S\rvert R$, every choice of exponents gives $V\ge |S|R>U$ and the support can also be discarded. For each remaining support, the verifier enumerates each $1\le e_p<p$ whose product of prime powers is at most $M$. Every admissible factorization occurs once by uniqueness of prime factorization.

## Computational certificate

Run `python3 -B verify.py` in this directory with Python 3.8 or later. The program first compares the enumeration with direct trial factorization and reduced rational arithmetic for every integer through 5,005. In the full run exactly **556 supports** survive both filters. The program tests **296,885 non-unit exponent vectors** and includes 1 separately. These are all the resulting divisible pairs through $M$.

| Index in A401730 | $k$ | $U$ | $V$ |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 2 | 1 | 1 |
| 3 | 10 | 7 | 7 |
| 4 | 15 | 8 | 8 |
| 5 | 225 | 16 | 16 |
| 6 | 5,005 | 2,556 | 2,556 |
| 7 | 25,050,025 | 5,112 | 5,112 |
| 8 | 4,340,324,450 | 1,333 | 1,333 |
| 9 | 125,375,375,125 | 7,668 | 7,668 |
| 10 | 50,726,876,775,575 | 135,504 | 67,752 |
| 11 | 627,503,752,500,625 | 10,224 | 10,224 |

The first nine rows have $U=V$. The tenth has $U=2V$ and the eleventh has $U=V$, establishing both tenth terms and their minimality.

## Independent enumeration

Run `python3 -B crosscheck.py` from this directory for a second enumeration. It visits the prime factors in descending order, reconstructs the numerator from the full factorization at each node, and uses the larger prime cutoff 47. To see why that cutoff suffices, the total number of prime factors counted with multiplicity is at most 49 because $M<2^{50}$. Hence $U\le49M<P(53)$. A prime factor of 53 or larger would force $V\ge P(53)$ and exclude the candidate. The program visits 12,198,493 integers including 1, without the support-weight pruning used by the first verifier. It compares the complete computed list with the first implementation and exits with an error on any discrepancy.
