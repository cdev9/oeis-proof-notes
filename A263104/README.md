# A solution to OEIS A263104: three towns and the fewest round trips

**Result.** Simon R. Donnelly's predicted layout is the unique winner, up to renaming the towns, for every road budget from 22 onward. The last coordinate at 21 roads also agrees with the formula, so this proves the conjecture starting at its stated sequence index 65. [Original conjecture](https://oeis.org/A263104) · [Definition of a trip](https://oeis.org/A263103)

**What are we trying to do?** Imagine three towns. Each pair needs at least one road. Roads joining the same two towns are distinct. A round trip uses at least one road and must return to its start without using a road twice. You may revisit a town. Driving the same route backward or starting at another point on it counts as the same trip. How should we divide the roads to give drivers the fewest possible round trips?

Six roads show the surprise. Building two between every pair creates 33 round trips. Moving one road gives a **1–2–3** layout with just **28**. At larger budgets the rule becomes simple: divide the roads as evenly as possible. If the total splits exactly into thirds, move one road from one pair to another. Thus **7–7–8** wins at 22, **7–8–8** at 23, and **7–8–9** wins at 24. [Donnelly's six-road example](https://oeis.org/A263103)

**How can a proof cover infinitely many road budgets?** Suppose the busiest pair, measured in roads, has at least three more roads than the least connected pair. Move two roads from the fullest pair to the emptiest. We prove that this strictly cuts the number of round trips for every total from 22 onward. A winning layout therefore has a gap of at most two, which leaves just two possibilities for any given total. We compare those two and get the rule above. The even-or-odd split matters because a trip using *every* road needs an even number of road ends at each town. The proof also counts trips that skip roads.

This is a written mathematical proof with an exact finite computation. The project’s full Lean theorem has yet to be kernel-checked. The proposed Lean statement is [PR #123171](https://github.com/lefttosolve2/open-math-agents/pull/123171). The proof and checks below were developed with Codex for **cdev9**.

<details>
<summary><strong>Mathematical proof</strong></summary>

## The count and the reduction

Write $C(a,b,c)$ for the number of the specified round trips on a triangle with road multiplicities $a,b,c$. Let $M$ be the symmetric $3\times3$ matrix with zero diagonal and off-diagonal edge weights $x,y,z$. The trace of $M^j$ counts rooted oriented closed walks by their edge types. For a word using $s$ roads of one type, the number of choices of distinct labels in order is the falling factorial $(a)_s$. After assigning edge labels, each unoriented trip of length $j$ has exactly $2j$ presentations: choose its starting occurrence and its direction. This includes trips of length two on parallel roads. There are no loops.

Summing over $j$ and using $\sum_{a\ge0}(a)_s x^a/a!=x^s e^x$ gives

$$
G=\sum C(a,b,c)\frac{x^ay^bz^c}{a!b!c!}=e^{x+y+z}F,\qquad
F=-\frac12\log P,\qquad P=\det(I-M)=1-x^2-y^2-z^2-2xyz .
$$

Here the determinant formula follows by summing $\operatorname{tr}(M^j)/(2j)$ as a formal series. All subsequent coefficient operations are formal. The variable $c$ used for a third multiplicity in a transfer can be the middle-sized road class, since the count is symmetric.

For each $k\ge22$ the finite set of layouts has a minimum. We prove that every minimizing layout has spread (largest count minus smallest count) at most two. We then prove the strict comparison within that set. These are the two steps described above.


## 1. Even spread of at least four

Let $n\ge1$, $g\ge4$ even, and $c\ge0$. Then
$$
C(n,n+g,c)>C(n+2,n+g-2,c).
$$
In particular, in any minimizing layout every two classes of the same parity differ by at most two.

Use the exponential generating function $G=-e^{x+y+z}\log(P)/2$ where $P=1-x^2-y^2-z^2-2xyz$. The difference divided by $n!(n+g-2)!c!$ is the coefficient of $x^ny^{n+g-2}z^c$ in
$$
(\partial_y^2-\partial_x^2)G=2(y-x)e^{x+y+z}
 \left(\frac{1-z}{P}+\frac{(x+y)(1-z^2)}{P^2}\right).
$$
Write $g=2b+4$. After removing $y-x$ the total $x,y$ degree is $2(n+b)+1$. Choose a total of $2m+1$ factors of $x+y$ from the exponential and any explicit factor of $x+y$. The remaining $j=n+b-m$ factors come from $(x^2+y^2+2zxy)^j$; in $t$ of them choose $2zxy$. In both summands the denominator is $(1-z^2)^{j+1}$, because the extra factor of $1-z^2$ cancels one denominator factor in the expansion of $1/P^2$. The second summand carries a factor $j+1$ from this expansion and an additional factor $2m+1$ from replacing $1/(2m+1)!$ by $1/(2m)!$.

The common coefficient in $x,y$ after removing $(xy)^t$ is the coefficient of $x^{n-t}$ minus that of $x^{n-t-1}$ in
$$
 (1+x)^{2m+1}(1+x^2)^{j-t}.
$$
This is nonnegative. Indeed, write $(1+x)^{2m+1}=(1+x)(1+x^2+2x)^m$ and expand in terms of $x^h(1+x)(1+x^2)^{j-t+m-h}$. Each term has nondecreasing coefficients up to its center, because the coefficients of $(1+x)(1+x^2)^B$ repeat each binomial coefficient twice. The common center is $(n+b-t)+1/2$, which is at least $n-t$. A negative index gives zero by convention.

The remaining coefficient in $z$ is proportional to
$$
 [z^{c-t}](K-z)e^z(1-z^2)^{-j-1},\qquad K=1+(j+1)(2m+1)\ge2.
$$
Put $\beta_w=[z^w]e^z(1-z^2)^{-j-1}$, with $\beta_{-1}=0$. For $w=2l$ or $2l+1$, $\beta_w\ge{j+l\choose l}$, by using the constant or linear term of the exponential. Each binomial factor in $\beta_{w-1}$ is at most ${j+l\choose l}$, since ${j+i\choose i}$ increases weakly in $i$. Accordingly $\beta_{w-1}\le\cosh(1){j+l\choose l}$ for odd $w$, and the same bound with $\sinh(1)$ holds for positive even $w$. Since $\cosh(1)<2$, one has $K\beta_w-\beta_{w-1}>0$ for every $w\ge0$.

All remaining factors in the sum are nonnegative. At $m=n+b,j=t=0$ the coefficient difference in $(1+x)^{2(n+b)+1}$ at index $n$ is strictly positive, and the coefficient in $z$ is strictly positive for every $c\ge0$. This proves the strict inequality.

## 2. Spread three

For $c=n+1$ and $c=n+3$, the strict inequality
$$
 C(n,n+3,c)>C(n+1,n+2,c)
$$
holds for every $n\ge100$. Together with the finite check in Section 5, this covers every total in the conjectured range in these two families. In particular it handles $(q-2,q+1,q+1)$ at all totals $3q\ge22$.

### Central coefficient difference

Put $P=1-x^2-y^2-z^2-2xyz$, and let $G=-e^{x+y+z}\log(P)/2$ be the exponential generating function for the labeled counts. Dividing the desired difference by $n!(n+2)!c!$ gives the coefficient of $x^n y^{n+2}z^c$ in
$$
(\partial_y-\partial_x)G=(y-x)e^{x+y+z}(1-z)/P.
$$
Expand $1/P$ as $\sum_{j\ge0}(x^2+y^2+2zxy)^j/(1-z^2)^{j+1}$. After removing $y-x$, the remaining $x,y$ degree is $2n+1$. Choose $2m+1$ factors from the exponential, so $j=n-m$, and choose $t$ factors $2zxy$. Write $d_{m,t}$ for the coefficient of $x^{n-t}$ minus that of $x^{n-t-1}$ in $(1+x)^{2m+1}(1+x^2)^{n-m-t}$. A pair $m,t$ contributes
$$
 \frac{2^t}{(2m+1)!}{n-m\choose t}d_{m,t}
 [z^{c-t}]\frac{e^z}{(1+z)(1-z^2)^{n-m}}. \tag{2.1}
$$
Only $0\le m\le n$ and $0\le t\le n-m$ occur.

Let $A_s={2s\choose s}/(s+1)$ be a Catalan number. The polynomial $(1+x)(1+x^2)^b$ has each coefficient of its underlying binomial twice in succession. Its central coefficient minus the preceding one equals $A_{b/2}$ for even $b$, and zero for odd $b$. Expanding the remaining $m$ factors with $(1+x)^2=1+x^2+2x$ now gives
$$
 d_{m,t}=\sum_{\substack{0\le h\le m\\n-t-h\text{ even}}}{m\choose h}2^h A_{(n-t-h)/2}\ge0.
$$
In particular, for $t=n-2r$, one has $d_{m,t}/A_r\le (3^m+(-1)^m)/2$ since the Catalan numbers are nondecreasing. For $m=1$ at the two neighbors $t+1,t-1$, the respective differences are $2A_{r-1}$ and $2A_r$ when the corresponding term exists.

### Dominating all negative terms

Put $B(J,i)=[w^i](1-w)^{-J}$, interpreted as zero for $i<0$. For $J\ge1$ this equals ${J+i-1\choose i}$ when $i\ge0$. The coefficient of $z^i$ in $e^z/(1+z)$ is $(-1)^i\sum_{j=0}^i(-1)^j/j!$. At even indices the coefficients are positive, with the constant and quadratic coefficients equal to $1$ and $1/2$. At odd indices they are nonpositive. At indices one and three they are $0,-1/3$, and at subsequent odd indices their absolute values are at most $3/8$ by the alternating-series bound. Consequently a target exponent $2l$ in (2.1) contributes a factor at least
$$
 B(J,l)+\tfrac12 B(J,l-1).
$$
For an odd target exponent $2l+3$, the absolute value of that factor is at most
$$
 B(n,l)/3+\tfrac38\sum_{i=0}^{l-1}B(n,i)
 = B(n,l)(1/3+3l/(8n))
$$
for $J\le n,\ l\ge0$. The exponent one gives zero.

Every negative contribution occurs at $t=n-2r$. Write $d=0$ if $c=n+3$, and $d=1$ if $c=n+1$. The odd target is $2(r-d)+3$, so a negative term requires $r\ge d$. Normalize the group at $t$ by
$$
 W=2^t {n\choose t}A_r B(n,r-d)>0 .
$$
The binomial factor in (2.1) is bounded by ${n\choose t}$. The combined negative magnitude divided by $W$ is therefore at most
$$
 U=\frac{11}{9}\left(\frac13+\frac{3r}{8n}\right).
$$
Indeed $\sum_{m\ge0}(3^m+(-1)^m)/(2(2m+1)!)<11/9$. The first three terms are $1,1/6,5/120$. The remaining terms are bounded by $\sum_{m\ge3}3^m/(2m+1)!\le (27/7!)/(1-1/24)$.

Assign half of each neighboring positive $m=1$ term to this group. Each positive term is used at most twice and receives total weight at most one. Retain just the constant and quadratic exponential coefficients of the positive factor. For $c=n+3$, dividing the assigned sum by $W$ gives the lower bound
$$
 L_3=\frac{n-1}{3n}\frac r{t+1}
 \left(1+\frac{r+1}{2(n+r-1)}\right)
 +\frac{n-1}{12n}\frac{t(n+r)}{(r+1)(r+2)}
 \left(1+\frac{r+2}{2(n+r)}\right).
$$
For example the $t+1$ part before its half share uses
$2^{t+1}/2^t=2$, $d_{1,t+1}/A_r=2(r+1)/(4r-2)$ for $r\ge1$, and ${n-1\choose t+1}/{n\choose t}=2r(2r-1)/(n(t+1))$. The $t-1$ part uses $d_{1,t-1}/A_r=2$ and ${n-1\choose t-1}/{n\choose t}=t/n$. Missing neighbors have zero contribution, as expressed by the factors $r,t$. For $c=n+1$ the same substitutions with the target exponent reduced by two give, for $r\ge1$,
$$
 L_1=\frac{n-1}{3n}\frac {r+1}{t+1}
 \left(1+\frac{r}{2(n+r-2)}\right)
 +\frac{n-1}{12n}\frac{t(n+r-1)}{r(r+1)}
 \left(1+\frac{r+1}{2(n+r-1)}\right).
$$

### Sixteen rational bounds covering every size

For $n\ge100$, put $v=1/100$ and cover $r/n\in[0,1/2]$ with the sixteen intervals $[a,b]=[i/32,(i+1)/32]$. Substituting the lower bounds for positive numerators and upper bounds for positive denominators into either $L_1$ or $L_3$ gives the common lower bound
$$
 L=(1-v)\left(1+\frac{a}{2(1+b)}\right)
 \left(\frac{a}{3(1-2a+v)}
 +\frac{(1-2b)(1+a-v)}{12(b+v)(b+2v)}\right).
$$
The corresponding upper bound on $U$ is $U_b=(11/9)(1/3+3b/8)$. The minimum of $L/U_b$ over the sixteen rational intervals is $8953335/8655556>1$, attained at $i=11$. The exact rational certificate is included below.

Every negative group is dominated strictly by its assigned positive terms. There is at least one such group with positive normalization for each $n\ge100$, proving the result.

### The other two middle classes

For $c=n$ or $n+2$ the same transfer holds for all $n\ge1$, with simpler bounds. Put $c=n+2D$ for $D\in\{0,1\}$. Now negative terms occur at $t=n-2r-1\ge0$. Define
$$
W=2^t{n\choose t}A_rB(n,r+D).
$$
In the exact expression for $d_{m,t}$ only odd $h$ occur, so $d_{m,t}/A_r\le(3^m-(-1)^m)/2$. The sum of these bounds divided by $(2m+1)!$ is less than $2/5$, from its first three terms $0,2/6,4/120$ and the same tail estimate as above. The target exponent in (2.1) is $2(r+D)+1$. If $r+D=0$ its coefficient is zero. Otherwise use $B(n,r+D-1)\le B(n,r+D)$ and $r+D-1\le n/2$. The entire negative magnitude divided by $W$ is at most
$$
\frac25\left(\frac13+\frac3{16}\right)=\frac5{24}.
$$

Assign half of each neighboring positive $m=0$ term. For $t+1$ the Catalan factor is $A_r$, and retaining the constant coefficient of $e^z/(1+z)$ gives the normalized lower bound $(2r+1)/(t+1)$. For $t-1$ the Catalan factor is $A_{r+1}$. Using $B(n,r+D+1)\ge B(n,r+D)$ yields the lower bound $t(2r+1)/(4(r+1)(r+2))$, including zero when the neighbor does not exist. If $t\le4r+3$, the first bound is at least $1/4$. If $t\ge4r+4$, the second bound is at least $(2r+1)/(r+2)\ge1/2$. Thus the assigned positive terms strictly exceed the negative group in every case. For $n\ge1$ at least one such group index exists. This finishes all four possibilities for a middle road multiplicity between $n$ and $n+3$.

## 3. Odd spread of at least five

Let $g=2b+3$, $b\ge1$, $n\ge1$, and $n\le c\le n+g$. Then
$$
 C(n,n+g,c)>C(n+2,n+g-2,c)
$$
whenever $b\ge2$, or $b=1$ and $n\ge6$. The omitted layouts have total at most 25. The existing exact finite check in Section 5 verifies those in the conjectured range beginning at 22. With the even-spread and spread-three proofs, this establishes the strict two-road transfer in every sorted layout of total at least 22 and range at least three.

Put $N=n+b$. Use the same second derivative identity as in the even-spread proof,
$$
 (\partial_y^2-\partial_x^2)G=2(y-x)e^{x+y+z}
 \left(\frac{1-z}{P}+\frac{(x+y)(1-z^2)}{P^2}\right).
$$
We seek its $x^ny^{n+g-2}z^c$ coefficient. After removing $y-x$, the total $x,y$ degree is $2N$. Choose $2m$ factors of $x+y$ from the exponential together with any explicit factor of $x+y$. Then $j=N-m$ factors of $x^2+y^2+2zxy$ remain. Choosing $t$ of their terms $2zxy$ gives, up to the common factor 2, the summand
$$
 \frac{2^t}{(2m)!}{N-m\choose t}\ d_{m,t}\,
 [z^{c-t}]\frac{e^z(K-z)}{(1-z^2)^{j+1}},
 \qquad K=1+2m(j+1).
$$
Here $d_{m,t}$ is the coefficient at index $n-t$ minus the preceding coefficient in $(1+x)^{2m}(1+x^2)^{j-t}$. The index ranges are $0\le m\le N$ and $0\le t\le\min(j,c)$. Terms with $t>n$ vanish.

For $m\ge1$, the polynomial defining $d_{m,t}$ is symmetric unimodal. This follows by expanding $(1+x)^{2m-2}=(1+x^2+2x)^{m-1}$, using that $(1+x)(1+x^2)^u$ repeats each binomial coefficient twice, then multiplying by one further $1+x$. The monomial shifts leave the same center $N-t$ for every term. Thus $d_{m,t}\ge0$ since $n-t\le N-t$.

For $J\ge1$ define $\beta_w^J=[z^w]e^z/(1-z^2)^J$, with negative indices giving zero. The even-spread proof in Section 1 gives $\beta_{w-1}^J\le\cosh(1)\beta_w^J<2\beta_w^J$ at every $w\ge0$. Since $K\ge3$ for $m\ge1$, the $z$ coefficient in those summands is positive.

It remains to absorb $m=0$. At a fixed $0\le t\le n$, write $n-t=2r+\delta$ with $\delta=0$ or 1, and put $w=c-t$, $l=\lfloor w/2\rfloor$. The $m=0$ difference is $(-1)^\delta{N-t\choose r}$. Its $z$ factor is
$$
 [z^w]\frac{e^z(1-z)}{(1-z^2)^{N+1}}
 =[z^w]\frac{e^z}{(1+z)(1-z^2)^N}.
$$
This has sign $(-1)^w$ or vanishes by the alternating coefficients of $e^z/(1+z)$, as verified in the spread-three calculation in Section 2. Thus for $c\equiv n\pmod 2$ there are no negative terms at all. For the opposite parity we bound the magnitude of this term by the $m=1$ contribution at the same $t$.

Use the common normalization $2^t{N\choose t}{N-t\choose r}>0$. At $m=1$ the difference $d_{1,t}$, whether $\delta=0$ or $1$, equals
$$
 {N-1-t\choose r}-{N-1-t\choose r-1}
 =\frac{b+\delta}{N-t}{N-t\choose r}.
$$
The outer binomial ratio is ${N-1\choose t}/{N\choose t}=(N-t)/N$. The normalized positive contribution is therefore at least
$$
 (b+\delta)\left(1-\frac1{2N}\right)\beta_w^N,
$$
using $K=2N+1$, $(2m)!=2$ and $\beta_{w-1}^N<2\beta_w^N$.

If $\delta=1$, the adverse $w=2l$ is even. Its normalized $m=0$ magnitude is at most $\beta_w^{N+1}\le(1+l/N)\beta_w^N$. The last inequality follows by comparing each binomial factor ${N+i\choose i}/{N-1+i\choose i}=(N+i)/N$, where $i\le l$. Because $2l\le c\le n+2b+3$, a sufficient condition for the positive term to dominate is
$$
 2Nb-b-1>n+2b+3
 \quad\Longleftrightarrow\quad
 (2b-1)n+2b^2-3b-4>0.
$$
This holds for $b=1,n\ge6$, and for all $b\ge2,n\ge1$.

If $\delta=0$, the adverse $w=2l+1$ is odd. Its normalized $m=0$ term vanishes for $l=0$. For $l\ge1$, let $B(J,i)={J+i-1\choose i}$. The odd coefficient bound in Section 2, enlarging the denominator exponent from $N$ to $N+1$ in the nonnegative absolute-value sum, gives an upper bound
$$
 B(N+1,l-1)\left(\frac13+\frac{3(l-1)}{8(N+1)}\right).
$$
Since $B(N+1,l-1)/B(N,l)=l/N$ and $\beta_w^N\ge B(N,l)$, this is at most $(17/24)\beta_w^N$. Indeed $l\le\lfloor(n+2b+2)/2\rfloor\le N$ for every $n\ge1$. The normalized $m=1$ contribution is at least $3\beta_w^N/4$ since $b\ge1$ and $N\ge2$.

For opposite parity, $m=1$ strictly dominates $m=0$ already at $t=0$. For matching parity, the $m=1,t=0$ coefficient is strictly positive because $b\ge1$. All further terms are nonnegative, proving strictness in the stated range.

## 4. The final two layouts

For every edge total $k\ge22$, the conjectured layout has strictly fewer
cycles than the other sorted layout of spread at most two. Sections 1–3 have excluded every layout of larger spread.

Let $(e_1,e_2,e_3)$ denote the unit vectors. In the table, coordinates are
ordered to make the comparison $Y=X-e_1+e_2$. In each row $X=(A,B,C)$
has three coordinates of the same parity and $Y$ is the conjectured winner.

| $k$ | $X=(A,B,C)$ | $Y$ |
| --- | --- | --- |
| $3q$ | $(q,q,q)$ | $(q-1,q+1,q)$ |
| $3q+1$ | $(q+1,q-1,q+1)$ | $(q,q,q+1)$ |
| $3q+2$ | $(q+2,q,q)$ | $(q+1,q+1,q)$ |

The elementary inequalities below prove the result for $q\ge150$. The
exact recurrence in Section 5 covers
the remaining $22\le k\le449$, including every sorted competitor there.

### Coefficient ratios

Write $f(i,j,h)=[x^iy^jz^h]F$, where

$$
F=-\tfrac12\log(1-x^2-y^2-z^2-2xyz).
$$

The full cycle count is $i!j!h![x^iy^jz^h]e^{x+y+z}F$, as derived above. The coefficient $f$ vanishes unless all indices have the same
parity. For three indices $A,B,C$ of the same parity it is the sum of
positive weights

$$
w_t=\frac{2^{t-1}(\ell-1)!}{t!u!v!w!},\quad
(u,v,w)=\tfrac12(A-t,B-t,C-t),\quad \ell=t+u+v+w.
$$

The sum runs through $0\le t\le\min(A,B,C)$ with $t\equiv A\pmod 2$
and $\ell\ge1$. These are the four multiplicities in the expansion of a
power of $x^2+y^2+z^2+2xyz$.

Decreasing $A$ by two divides each weight by the factor
$(\ell-1)/u$, with zero new weight when $u=0$. Thus the coefficient
ratio is the weighted mean of $u/(\ell-1)$. If $\ell=1$, its potential
contribution after a removal is zero since $f(0,0,0)=0$. For arbitrary
nonnegative indices the new coefficient is at most twice the old one,
since $u\le\ell\le2(\ell-1)$ for $\ell\ge2$.

When all current coordinates $I,J,K$ lie between $q-15$ and $q+3$
and $q\ge150$, the sharper bound for removing two from $I$ is

$$
\frac{I-t}{I+J+K-t-2}\le\frac{I}{I+J+K-2}
\le\frac{q+3}{3q-29}<\frac{38}{100}=:\rho.
$$

Put $r=f(X-2e_1)/f(X)$. At $X$, the integers $u,v,w$ differ by at most one and $\ell-1\ge q-2$. In particular

$$
\frac{[x^Ay^Bz^C]e^{x+y+z}F}{f(X)}
\ge 1+\frac12\sum_{j=1}^3\frac{f(X-2e_j)}{f(X)}
\ge 1+\frac32r-\frac1{q-2}. \tag{4.1}
$$

### The opposite parity

For $V=(A-1,B+1,C-1)$ we claim $f(V)/f(X)<0.601$. An admissible
term $t'=t-1$ of $f(V)$ has weight $w_t t/[2(v+1)]$ when $t$ is
present in $f(X)$. At $0\le t<16$ the factor is at most
$15/(B-15+2)<0.3$; the expression vanishes when $t=0$.
For $t\ge16$, division by the geometric mean of $w_t$ and $w_{t-2}$
gives the factor

$$
\sqrt{\frac{t(u+1)(w+1)}{(t-1)\ell(v+1)}}.
$$

Indeed $w_t/w_{t-2}=4(u+1)(v+1)(w+1)/(\ell t(t-1))$. Since
$u,w\in[v-1,v+1]$,

$$
\frac{(u+1)(w+1)}{v+1}\le v+3+\frac1{v+1}\le v+4
\le\ell/3,
$$

where the last inequality uses $\ell\ge3v+t-2$. The square root is
at most $\sqrt{16/45}<0.6$. Thus a high-$t$ term is at most
$0.3(w_t+w_{t-2})$, and a low-$t$ term is at most $0.3w_t$. Each
original weight occurs at most twice in the resulting bound.

A term with $t=t'+1>\min X$ occurs only in the second table row, where
$A=C=B+2$ and $t'=B+1$. Its ratio to $w_B$ is exactly
$2/(B+1)^2$, as follows by substitution. Hence
$f(V)/f(X)\le0.6+2/(B+1)^2<0.601$.

### Summing the unused edges

Within the component of $Y$ having the parity of $X$, the largest
allowed indices are $U=X-2e_1$. The unused counts at $U$ are
$(1,1,0)$. Within the opposite component they are $(0,0,1)$ at $V$.
Every other coefficient is obtained by subtracting a nonnegative even
amount $2d_i$ in each coordinate. In the exponential convolution, its
weight is divided by the three unused-count factorials. For all $d_i\le6$
the removal path stays within $[q-15,q+3]$, so the new $f$ coefficient
is at most its value at $U$ or $V$ times $\rho^{d_1+d_2+d_3}$.
For all remaining terms the bound $2^{d_1+d_2+d_3}$ applies.

Define $c(x)=\sum_{d\ge0}x^d/(2d)!$ and
$s(x)=\sum_{d\ge0}x^d/(2d+1)!$. The contribution beyond the local
cutoff, relative to the component's largest coefficient, is at most

$$
3c(2)^2\sum_{d\ge7}\frac{2^d}{(2d)!}<10^{-6}.
$$

For example $c(2)<3$ by summing through $d=2$ and bounding the
tail by a geometric series. The last sum is at most
$(2^7/14!)/(1-2/(15\cdot16))$. At $\rho=0.38$ we have
$c(\rho)<1.197, s(\rho)<1.065$. Both follow by summing through
$d=2$ and bounding the remaining series by its first term times
$1/(1-\rho/56)$. It follows that

$$
c(\rho)s(\rho)^2+10^{-6}<1.37,\qquad
c(\rho)^2s(\rho)+10^{-6}<1.54.
$$

Therefore

$$
\frac{C(Y)}{A!B!C! f(X)}
\le\frac{B+1}{A}\bigl(1.37r+1.54\cdot0.601\bigr)
< 1.5r+0.94,
$$

since $B\le A, A\ge q-1\ge149$. Equation (4.1) exceeds this bound.
This proves $C(Y)<C(X)$ in all three rows.

## 5. The sequence index and the finite certificate

In ascending order, the winning triples are $(q-1,q,q+1)$ at $k=3q$, $(q,q,q+1)$ at $k=3q+1$, and $(q,q+1,q+1)$ at $k=3q+2$. Substitution at indices $3k,3k+1,3k+2$ gives Donnelly's $\lfloor(n+4(n\bmod3)-1)/9\rfloor$. At $k=21$ the unique winner is $(5,8,8)$. Its third coordinate is at index 65 and equals $8=\lfloor(65+8-1)/9\rfloor$. The other two coordinates at 21 roads precede the conjectured range. This proves the published statement in full.

For the finite checks, differentiating $G=e^{x+y+z}F$ gives $P(G_x-G)=e^{x+y+z}(x+yz)$. Equating coefficients after multiplying by $a!b!c!$ computes $C(a+1,b,c)$ exactly from smaller totals. The Python code below implements that identity and tests every sorted positive layout through 520, keeping ties. Its second check verifies the rational intervals in Section 2. The full enumeration reproduces the [OEIS count table](https://oeis.org/A263103/b263103.txt) and [layout table](https://oeis.org/A263104/b263104.txt).

</details>

<details>
<summary><strong>Reproduce the finite checks with Python 3</strong></summary>

Running this program checks 3,917,001 sorted positive layouts, including the unique minimum at 21 and every predicted minimum at totals 22 through 520. It prints the minimum ratio in the spread-three certificate. All comparisons use integers or exact fractions.

```python
"""Compute the exact cycle minima for OEIS A263103 and their layouts for A263104."""

import hashlib
from collections import deque


# SHA-256 of noncomment rows in the public OEIS b-files, normalized to 'i v\n'.
COUNT_TABLE_SHA256 = 'a71b4fce75c078976ace19ea3f2f220b48b6313144ed5818d2b4565e195e2f96'
LAYOUT_TABLE_SHA256 = '6ce327167397c7fe06dcd10e1f1ac7f18a77352d8feacdb8d63c93bec5c8a3d9'


def compute(limit, inspect_layer=None):
    values = {}
    layers = deque()
    all_rows = hashlib.sha256()
    count_table = hashlib.sha256()
    layout_table = hashlib.sha256()
    positive_triples = 0
    discrepancies = []
    samples = {}

    def at(a, b, c):
        return values[tuple(sorted((a, b, c)))]

    for total in range(limit + 1):
        layers.append([])
        if len(layers) > 5:
            for key in layers.popleft():
                del values[key]
        minimum = None
        minimizers = []
        for small in range(total // 3 + 1):
            for middle in range(small, (total - small) // 2 + 1):
                large = total - small - middle
                triple = (small, middle, large)
                if large == 0:
                    value = 0
                else:
                    a, b, c = large - 1, middle, small
                    value = at(a, b, c) + a + b * c
                    if a >= 2:
                        value += a * (a - 1) * (at(a - 1, b, c) - at(a - 2, b, c))
                    if b >= 2:
                        value += b * (b - 1) * (at(a + 1, b - 2, c) - at(a, b - 2, c))
                    if c >= 2:
                        value += c * (c - 1) * (at(a + 1, b, c - 2) - at(a, b, c - 2))
                    if a and b and c:
                        value += 2 * a * b * c * (at(a, b - 1, c - 1) - at(a - 1, b - 1, c - 1))
                values[triple] = value
                layers[-1].append(triple)
                if small == 0:
                    continue
                positive_triples += 1
                if minimum is None or value < minimum:
                    minimum = value
                    minimizers = [triple]
                elif value == minimum:
                    minimizers.append(triple)
        if inspect_layer is not None:
            inspect_layer(total, at)
        if minimum is None:
            continue
        all_rows.update(f'{total} {minimizers} {minimum}\n'.encode())
        if total <= 93:
            if len(minimizers) != 1:
                raise ValueError(f'Published layout is not unique at {total}')
            count_table.update(f'{total} {minimum}\n'.encode())
            for j, coordinate in enumerate(minimizers[0]):
                layout_table.update(f'{3 * total + j} {coordinate}\n'.encode())
        if total >= 22:
            predicted = tuple((3 * total + 5 * j - 1) // 9 for j in range(3))
            if minimizers != [predicted]:
                discrepancies.append({'edges': total, 'minimizers': minimizers, 'predicted': predicted})
        if total in {6, 21, 22, 93, 94, limit}:
            samples[total] = {'minimizers': minimizers, 'minimum_cycle_count': str(minimum)}

    if count_table.hexdigest() != COUNT_TABLE_SHA256 or layout_table.hexdigest() != LAYOUT_TABLE_SHA256:
        raise ValueError('The generated rows differ from the public reference tables')
    return {
        'edge_range': [3, limit], 'positive_sorted_triples': positive_triples,
        'conjectured_triples_checked_from': 22, 'discrepancies': discrepancies,
        'all_minimizers_and_counts_sha256': all_rows.hexdigest(),
        'published_counts_checked': 91, 'published_layout_coordinates_checked': 273,
        'normalized_A263103_bfile_sha256': count_table.hexdigest(),
        'normalized_A263104_bfile_sha256': layout_table.hexdigest(), 'samples': samples,
    }

"""Exact rational certificate for the two difficult gap-three transfers."""

from fractions import Fraction as F


def check():
    # n >= 100 and i/32 <= r/n <= (i+1)/32.
    v = F(1, 100)
    ratios = []
    for i in range(16):
        a, b = F(i, 32), F(i + 1, 32)
        lower = (1 - v) * (1 + a / (2 * (1 + b))) * (
            a / (3 * (1 - 2 * a + v))
            + (1 - 2 * b) * (1 + a - v) / (12 * (b + v) * (b + 2 * v))
        )
        upper = F(11, 9) * (F(1, 3) + 3*b/8)
        ratios.append(lower / upper)
    minimum = min(ratios)
    assert minimum > 1
    return minimum, ratios.index(minimum)

if __name__ == "__main__":
    def transfers(total, at):
        if total < 22:
            return
        for a in range(1, total // 3 + 1):
            for b in range(a, (total-a) // 2 + 1):
                c = total-a-b
                if c-a >= 3:
                    assert at(a,b,c) > at(a+2,b,c-2)
    result = compute(520, transfers)
    assert not result["discrepancies"]
    assert result["positive_sorted_triples"] == 3917001
    assert result["samples"][21]["minimizers"] == [(5, 8, 8)]
    print(result["positive_sorted_triples"], result["all_minimizers_and_counts_sha256"])
    print(check())
```

</details>
