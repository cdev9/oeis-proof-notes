# First differences of weakly unimodal composition counts

Let $U(n)$ count compositions of $n$ whose parts weakly increase up to a maximum and then weakly decrease (OEIS A001523). Let $B(m)$ count compositions $(b_1,\ldots,b_t)$ of $m$ satisfying $b_i\ge b_{i+2}$ whenever both indices exist (OEIS A342528). Thus the odd-position parts and the even-position parts each form a partition in decreasing order. The empty composition gives $B(0)=1$.

**Theorem.** For every $n\ge2$,

$$
U(n)-U(n-1)=B(n-1).
$$


Chaz Reid conjectured this identity on November 26, 2026. For example, $U(6)-U(5)=27-15=12=B(5)$. The two proofs below establish the identity for every admissible $n$. Sequence Machine records the identity for 1,002 terms. [Numerical observation](https://sequencedb.net/s/A001523)

The generating functions used for the two sequences have antecedents in contributions by Joerg Arndt (2012) and Andrew Howroyd (2025), respectively. [A001523, December 1 OEIS export](https://github.com/oeis/oeisdata/blob/5a2bbe4e2ce4b3305cd79b97086d1bf308a33fb7/seq/A001/A001523.seq) · [A342528, same export](https://github.com/oeis/oeisdata/blob/5a2bbe4e2ce4b3305cd79b97086d1bf308a33fb7/seq/A342/A342528.seq)

## Lean verification

Think of a composition as a row of positive numbers with a fixed total. In the first group the numbers rise and then fall, with ties allowed. In the second group, reading every other number gives two rows that both go downhill, also allowing ties. Why should the counts be related? Raise the first tallest number in a row by one. This accounts for exactly one larger row for every smaller one. The proof pairs each leftover row with exactly one row in the second group. At size six there are 27 rows in the first group. Raising the tallest number accounts for 15 of them. The remaining 12 correspond to the 12 rows in the second group at size five.

Lean 4.33.1 checked this pairing for every total from two onward. The theorem `UnimodalDifference.first_difference` counts actual lists of parts on both sides. The receipt records the Mathlib version, the file digest and Lean’s axiom report. [Standalone Lean proof](Verified.lean) · [Verification receipt](lean-verification.json)

## Generating-function proof

Set $D_0=1$ and $D_k=\prod_{j=1}^k(1-x^j)$. In formal power series, $1/D_k$ counts partitions with parts at most $k$. Subtracting one from each part and conjugating shows that $x^k/D_k$ counts partitions with exactly $k$ positive parts.

Cut a nonempty unimodal composition at its **first** maximum, of size $k$. Its left side is weakly increasing with parts at most $k-1$. Its right side is weakly decreasing with parts at most $k$. Either side is determined by its part multiplicities. The contribution of peak size $k$ is

$$
S_k=\frac{x^k}{D_{k-1}D_k}\quad(k\ge1),\qquad S_0=0.
$$


Now split a composition counted by $B$ into its odd and even positions. A composition of length $2k$ gives two partitions of length $k$. A composition of length $2k+1$ gives partitions of lengths $k+1$ and $k$, in that order. Interleaving recovers the composition uniquely. The two lengths contribute

$$
G_k=\frac{x^{2k}}{D_k^2}+\frac{x^{2k+1}}{D_kD_{k+1}}.
$$


For $k\ge1$, multiply $S_{k+1}/x-S_k$ by $D_kD_{k+1}$. The numerator is

$$
x^k[1-(1-x^k)(1-x^{k+1})]
   =x^{2k}(1-x^{k+1})+x^{2k+1}.
$$

This gives $G_k=S_{k+1}/x-S_k$. For $k=0$ both sides are $1/(1-x)$. Summing over $k\ge0$ therefore gives

$$
\sum_{m\ge0}B(m)x^m
   =(x^{-1}-1)\sum_{j\ge1}U(j)x^j.
$$

Only finitely many summands contribute to any fixed coefficient. Comparing the coefficients of $x^{n-1}$ proves the theorem for $n\ge2$.

## A bijection

Raise the first maximum of a unimodal composition of $n-1$ by one. The result is a unimodal composition of $n$ with a unique maximum, so lowering it recovers the input. It suffices to give a bijection from the compositions of $n$ outside this image to the compositions counted by $B(n-1)$.

Write a composition of $n$ as $L^{\mathrm{rev}},k+1,R$ by cutting at its first maximum and reversing the portion on its left. Now $L$ and $R$ are partitions, with parts at most $k$ and $k+1$, respectively. For $k\ge1$, the composition is in the image exactly when $R$ has no part $k+1$ and $L$ has no part $k$. Under these conditions lowering the peak leaves it the first maximum. A second peak in $R$ or a part $k$ in $L$ prevents this inversion. For $k=0$ and $n\ge2$ the composition is all ones, and $R$ contains a second peak.

For a partition $P$ with parts at most $r$, let $E_r(P)$ be a partition of length $r$. Its part at position $j$ is one plus the number of parts of $P$ that are at least $j$, counting repetitions. This conjugates $P$, pads with zeros to length $r$, and adds one to each entry. Its size is $|P|+r$, and its inverse subtracts one, drops zero parts, and conjugates. This includes $E_0(\varnothing)=\varnothing$.

For a composition outside the image, remove its distinguished peak and construct the odd and even subsequences of the output as follows. Deleting a part in the table means deleting one copy.

| Condition | Odd-position partition | Even-position partition | Output length |
| --- | --- | --- | --- |
| $R$ contains $k+1$ | Apply $E_{k+1}$ to $R$ after deleting one copy of $k+1$ | $E_k(L)$ | $2k+1$ |
| $R$ has no $k+1$, so $L$ contains $k$ | $E_k(R)$ | Apply $E_k$ to $L$ after deleting one copy of $k$ | $2k$ |

Interleave the indicated partitions, starting with the odd-position partition. In the first row the two removed parts total $2k+2$ and the transforms add back $2k+1$. In the second row the removed parts total $2k+1$ and the transforms add back $2k$. Either construction gives a composition of $n-1$.

Conversely, any composition counted by $B(n-1)$ splits into its odd and even partitions. Its length determines the row of the table and $k$. Invert each $E$, restore the deleted part to the indicated side, and reinsert the peak between $L^{\mathrm{rev}}$ and $R$. The first row ensures another peak on the right. The second row ensures a part $k$ on the left and no second peak on the right. As $n-1>0$, an even output length is at least two, so the restored part $k$ is positive. These operations undo each other, proving the theorem.

For example, $(1,2,2,1)$ has a second peak on the right. Its odd-position partition is $(2,1)$ and its even-position partition is $(2)$, giving $(2,2,1)$. The composition $(1,2,1,1,1)$ has one peak and a part $1$ on its left. It gives odd-position partition $(4)$ and even-position partition $(1)$, hence $(4,1)$. Both inputs sum to six and both outputs sum to five.

## Reproducing the finite checks

Run `python3 -B verify.py` from this directory. For every size from 2 through 18, it enumerates the compositions directly and tests the image, the complement and both directions of the bijection. The two arguments above cover all sizes.
