# Two exact counts for 10 × 10 symmetric Toeplitz matrices

*Computational note by cdev9, December 1, 2026. Developed with OpenAI Codex.*

**A369831(10) = A369833(10) = 3,628,800.** These are values at index 10. Both OEIS sequences start at index 0. The tables we consulted ran through index 9. The two computations separately establish distinctness within their respective families. [A369831](https://oeis.org/A369831) · [A369833](https://oeis.org/A369833)

A symmetric Toeplitz matrix is determined by its first row. If that row is $(x_0,\ldots,x_9)$, the entry in row $i$ and column $j$ is $x_{|i-j|}$ for indices from 0 to 9. A369831 uses the numbers 1 through 10 in any order. A369833 uses the first ten primes in any order. Stefano Spezia’s entries ask how many different permanents occur. The permanent adds up the products obtained by choosing one entry from every row and from every column. For each of the two sets of numbers, every possible first row gave a different permanent.

## Exhaustive check

The verifier starts with the first row sorted and visits the permutations in lexicographic order. There are exactly $10!=3{,}628{,}800$. For each permutation, let $D(S)$ be the weighted sum of ways of matching the first $|S|$ rows with the columns in $S$. Set $D(\varnothing)=1$. Expanding by the choice for the last row gives

$$
D(S)=\sum_{j\in S}D(S\setminus\{j\})\, x_{\left|(|S|-1)-j\right|}.
$$

The value for the full set of columns is the permanent. The program computes the recurrence modulo $2^{64}$ using unsigned 64-bit integers. It sorts the resulting residues and checks every neighboring pair. All residues were distinct in each enumeration. Equal integer permanents would necessarily have equal residues, so this check proves distinctness over the integers.

The conjectured formulas also make predictions at larger orders. The computation here covers order 10.

## Reproduce

From this directory, run

```sh
c++ -std=c++17 -O3 toeplitz-distinct.cpp -o toeplitz-distinct
./toeplitz-distinct
```

Expected output

```text
A369831 at order 10: 3628800 first rows, all residues distinct: true
A369833 at order 10: 3628800 first rows, all residues distinct: true
```

[Verification source](toeplitz-distinct.cpp)
