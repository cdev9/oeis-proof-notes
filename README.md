# Research notes on integer sequences and counting

This repository collects research notes on integer sequences, with worked examples and code for checking the results.

## December 1 research notes

- [How many Hardinian grids are there?](hardinian-arrays/README.md) A proof of the growth formula for every fixed defect, including the first failure of the proposed pattern for the constant.
- [Two exact counts for 10 × 10 Toeplitz matrices](toeplitz-order-10/README.md) Enumerating all 3,628,800 first rows gives a further term of A369831 and A369833.

## 1. Counting mountains made of numbers

An **ordered sum** is a way to write a number as a sum of positive whole numbers. Order matters. For example, 1 + 3 and 3 + 1 are different ordered sums of 4.

Call an ordered sum a **mountain** if its parts can rise, stay level, and then fall. The peak can be at either end. So 1 + 2 + 2 is a mountain, as is 3 + 1. But 2 + 1 + 2 goes down and then back up. That shape has a valley.

There is a second way to count. Read the first, third, fifth, and later odd-position parts as one list. Read the second, fourth, and later even-position parts as another list. Keep the sum only if each of those two lists stays level or goes down. For example, 1 + 1 + 2 fails because its first and third parts go **up** from 1 to 2.

Chaz Reid proposed a link between the counts. Count the mountains of size *n*. Subtract the number of mountains of size *n* − 1. The difference always equals the second count for size *n* − 1.

| Try it with 5 and 4 | Count |
| --- | ---: |
| Mountain sums of 5 (all 16 ordered sums except 2 + 1 + 2) | 15 |
| Mountain sums of 4 (all eight ordered sums) | 8 |
| Ordered sums of 4 that pass the odd-and-even rule (all except 1 + 1 + 2) | 7 |

Here, **15 − 8 = 7**. Why does this work every time? Start with a mountain of size *n* − 1. Raise its first highest part by one. For example, 1 + 2 + 1 becomes 1 + 3 + 1. Now it is a mountain of size *n*. You can undo that move, so no two old mountains give the same new one. The proof pairs each mountain left over with exactly one sum that passes the odd-and-even rule. That pairing works both ways, for every *n* from 2 onward. The paper gives the pairing and a second proof using algebra.

[Read the two proofs and worked examples](A001523/README.md) · [Run the pairing check](A001523/verify.py)

## 2. Where do two lists first disagree?

Antti Karttunen described two lists that use the same pair of scores. To try a number, first split it into prime factors. A prime must appear fewer times than its own value. For example, 2 may appear once, and 3 may appear once or twice. The first list accepts a number if its first score is a whole-number multiple of its second score. The second list accepts a number only if the scores are equal. The rules include 1 in both lists.

For example, take **15 = 3 × 5**. To get the first score, add the reciprocals of its prime factors. That gives 1/3 + 1/5 = 8/15. Take the top number after reducing the fraction. Here it is **8**. To get the second score, multiply the primes below each factor and add the results. Below 3 there is just 2. Below 5 there are 2 and 3. This gives **2 + (2 × 3) = 8**. Both rules accept 15. If a prime appears twice, count its contribution twice in each score.

| Position | Multiples list (A401730) | Equality list (A401732) |
| --- | ---: | ---: |
| 1 through 5 | 1, 2, 10, 15, 225 | 1, 2, 10, 15, 225 |
| 6 through 9 | 5,005 · 25,050,025 · 4,340,324,450 · 125,375,375,125 | Same four values |
| **10** | **50,726,876,775,575** | **627,503,752,500,625** |

**They first disagree at position 10.** For the smaller tenth term, the scores are 135,504 and 67,752. The first score is exactly twice the second, so only the multiples list accepts it. For the larger tenth term, both scores are 10,224.

The two large numbers were already known. The open question was whether a difference came earlier. Checking examples could easily miss one. We proved that below the larger tenth term, a prime factor greater than 43 would make the second score larger than the first. Such a number fails both tests. That leaves a finite list of possible prime factorizations. Two different programs checked the possibilities and agreed on every number that passed.

[Read the bound and full results table](A401730/README.md) · [Run the main check](A401730/verify.py) · [Run the independent check](A401730/crosscheck.py)

## Reproduce the calculations

From this repository's top folder, run these commands with Python 3.8 or later. They use only the Python standard library.

```sh
python3 -B A001523/verify.py
python3 -B A401730/verify.py
python3 -B A401730/crosscheck.py
```

These are research notes shared for review. Codex assisted with the proofs, writing and checks. The linked proof notes credit the original questions and earlier work. The Python checks are reproducible. Formal proof-assistant verification, peer review and worldwide priority have not been established.

[OEIS A001523](https://oeis.org/A001523) · [OEIS A342528](https://oeis.org/A342528) · [OEIS A401730](https://oeis.org/A401730) · [OEIS A401732](https://oeis.org/A401732)
