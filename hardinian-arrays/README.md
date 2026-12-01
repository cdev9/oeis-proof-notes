# Diagonal asymptotics of Hardinian arrays for every fixed defect

*Research note by cdev9, December 1, 2026. Developed with OpenAI Codex and shared for independent review.*

A Hardinian array is a grid of integers. Here the grid is square. A move one square right, down or diagonally down and right can raise the value by at most one and can never lower it. The parameter $r$ measures how far the bottom-right entry falls short of the largest possible value. We ask how the number of allowed grids grows as the grid gets larger while $r$ stays fixed. For example, a three-by-three grid with one defect starts at 0 and ends at 1. Exactly five fillings obey all the rules.

Index square arrays by pairs from 0 through $n-1$. Let $H_r(n,n)$ count nonnegative integer arrays with corner entries $0$ and $n-1-r$, with the entry at $(i,j)$ within $r$ of $\max(i,j)$, and with each step right, down or diagonally southeast increasing the entry by either zero or one. Dougherty-Bliss and Kauers gave a determinant formula and conjectured the diagonal growth rate for fixed $r$. [Original paper, including the conjecture on p. 12](https://doi.org/10.37236/12358) · [Journal PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i2p9/pdf/)

**Theorem.** For each fixed integer $r\ge1$, put $t=r(r-1)/2$ and

$$
G_r=\frac{1}{r!}\prod_{j=1}^r\frac{\Gamma(1+j/2)}{\Gamma(3/2)}.
$$

Then as $n\to\infty$,

$$
H_r(n,n)\sim C_r\,4^{rn}n^{-t},\qquad
C_r=\frac{4^{r^2-t-2r}}{3^{r^2}}G_r^2.
$$

In plain language, once a square is large, adding one row and one column multiplies the number of allowed grids by roughly $4^r$. With one defect the multiplier approaches 4. With two defects it approaches 16. The formula also gives the factor needed to estimate the count itself.

The case $r=0$ has exactly one array. For $r=5$ the constant is $16/(3^{23}\pi^2)$. For $r=6$ it is $2^{14}/(3^{34}\pi^3)$. For $r=7$ it is $25\cdot 2^{18}/(3^{45}\pi^3)$. The last value is the first one in this family whose rational coefficient, in lowest terms, has a factor of 5 in its numerator. Thus the paper’s suggested pattern of power products of 2, 3 and $\pi$ fails already at $r=7$ when the exponents are integers or rationals. To see why, clear the denominators of those exponents. The transcendence of $\pi$ forces equal powers of $\pi$ on both sides, and unique factorization then rules out the extra factor of 5.

## 1. From arrays to binomial determinants

Write $N=n-2$. We take $n$ large enough that $N+1\ge r$. Let $P_{ki}=\binom{k}{i}$ for $0\le k,i\le N$, where out-of-range binomial coefficients are zero. The nonintersecting-path formula of Dougherty-Bliss and Kauers (journal version, p. 9, proof of Theorem 6) expresses $H_r(n,n)$ as the sum of the complementary minors of order $N+1-r$ in the symmetric matrix $A_{ij}=\binom{i+j}{i}$. Vandermonde's binomial convolution gives $A=PP^{\mathsf T}$. The inverse of $P$ has entries $(-1)^{k+i}P_{ki}$, by binomial inversion. Thus $\det A=1$, and after conjugation by the diagonal matrix with entries $(-1)^i$, the inverse of $A$ becomes $P^{\mathsf T}P$. Jacobi's complementary-minor identity cancels precisely these signs. Summing over the two deleted index sets gives

$$
H_r(n,n)=\sum_{|I|=|J|=r}\det (P^{\mathsf T}P)_{I,J}
=\sum_{|K|=r}\left(\sum_{|I|=r}\det P_{K,I}\right)^2.
$$

The second equality is Cauchy–Binet. All subsets occur in increasing order.

Write $q_m(i)=2^{-m}\binom mi$ on $\mathbb Z$, extended by zero. Parameterize $K$ by offsets $0\le u_1<\dots<u_r\le N$ from its top index $N$. Set $D=u_r$, $M=N-D$, and let $d_1<\cdots<d_r$ be the increasing rearrangement of $D-u_1,\dots,D-u_r$. Thus the rows in $K$ are $M+d_j$, in increasing order. Write

$$
B(f_1,\ldots,f_r)=\sum_{i_1<\cdots<i_r}\det [f_j(i_k)]_{j,k=1}^r,\qquad
S_N(u)=B(q_{M+d_1},\ldots,q_{M+d_r}).
$$

The row normalizations give the exact sum

$$
H_r(n,n)=4^{rN}\sum_{0\le u_1<\cdots<u_r\le N}4^{-\sum_j u_j}\,S_N(u)^2. \tag{1}
$$

For later estimates, expanding the determinant gives $|B(f_1,\ldots,f_r)|\le r!\prod_j\|f_j\|_1$.

## 2. Asymptotics when the offsets are fixed

Define $Tf(i)=(f(i-1)-f(i))/2$. Then $q_{M+d}=(I+T)^dq_M$. For each fixed $l$,

$$
\|T^l q_M\|_1\le c_l(1+M)^{-l/2}. \tag{2}
$$

For $l=0$ this is immediate. For $l>0$, split $q_M$ as the convolution of $l$ binomial laws with trial counts differing by at most one, and apply one $T$ to each factor. Unimodality gives $\|Tq_m\|_1=\max_i q_m(i)=O((1+m)^{-1/2})$ by the central binomial coefficient bound. The convolution inequality proves (2).

Expand the $r$ rows for fixed $d$ by the binomial theorem. Alternation of $B$ forces the selected orders $l$ of $T$ to be distinct. The least possible sum of orders is $t$, attained by $0,\ldots,r-1$. All other terms are $O_d(M^{-(t+1)/2})$ by (2). The coefficient of the leading term is

$$
\det\left[\binom{d_j}{k}\right]_{1\le j\le r,\ 0\le k<r}
=\frac{\Delta(d)}{\prod_{k=0}^{r-1}k!},\qquad
\Delta(x)=\prod_{j<k}(x_k-x_j).
$$

Since $q_{M+j}=(I+T)^j q_M$, a unit triangular row transformation gives

$$
B(q_M,Tq_M,\dots,T^{r-1}q_M)=B(q_M,q_{M+1},\dots,q_{M+r-1}).
$$

Set $L=M+r-1$ and denote a falling factorial by $(x)_{\underline k}$. The exact identity

$$
q_{L-k}(i)=q_L(i)\frac{2^k(L-i)_{\underline k}}{(L)_{\underline k}}
$$

turns the last determinant into a Vandermonde. Reversing the degree order cancels the signs of the leading coefficients of $(L-i)_{\underline k}$. For independent $I_j\sim\mathrm{Bin}(L,1/2)$ this yields

$$
B(q_M,\ldots,q_{M+r-1})=
\left(\prod_{k=0}^{r-1}\frac{2^k}{(L)_{\underline k}}\right)
\frac{\mathbb E|\Delta(I_1,\ldots,I_r)|}{r!}.
$$

After centering and scaling the $I_j$ to variance one, the multivariate central limit theorem supplies independent standard normals $Z_j$. Hoeffding's inequality gives uniformly subgaussian tails for the standardized binomials. This makes the fixed-degree Vandermonde product uniformly integrable, so the expectations of its absolute value converge. The standard deviation of each $I_j$ is $\sqrt L/2$. The factor $L^{t/2}/2^t$ coming from the Vandermonde therefore gives

$$
M^{t/2} B(q_M,\ldots,q_{M+r-1})\longrightarrow
\mathbb E|\Delta(Z)|/r!=G_r .
$$

The last equality is the Gaussian Mehta integral at exponent one for the absolute Vandermonde. [Forrester and Warnaar, *The importance of the Selberg integral*](https://arxiv.org/abs/0710.3981)

Since $M/N\to1$ for fixed offsets, and $\Delta(d)=\Delta(u)$ by reversal and reflection, the preceding expansion gives

$$
N^{t/2}S_N(u)\longrightarrow \frac{\Delta(u)}{\prod_{k=0}^{r-1}k!}G_r. \tag{3}
$$


## 3. A uniform bound for summation

For $r=1$, $S_N=1$ and (1) is a geometric sum. Suppose $r\ge2$, and put $h=r-1$. Discrete Taylor expansion gives

$$
(I+T)^dq_M=\sum_{l=0}^{h-1}\binom dl T^l q_M+R_d,\qquad
\|R_d\|_1\le\binom dh\|T^h q_M\|_1.
$$

Indeed the remainder is $\sum_{s=0}^{d-h}\binom{d-1-s}{h-1}(I+T)^s T^h q_M$ for $d\ge h$ and vanishes otherwise. The formula follows from successive forward differences. The operator $I+T$ averages two translates and contracts the $\ell^1$ norm.

Apply the last expansion to each row of $S_N$. Assign order $h$ to each remainder. Any nonzero term uses each order less than $h$ at most once. Its sum of orders is thus at least $0+1+\cdots+h=t$. Applying (2), $d_j\le D$, and the product bound for $B$ gives

$$
|S_N(u)|\le C_r'(1+D)^{rh}(1+M)^{-t/2}.
$$

For $D\le N/2$ this bounds $N^{t/2}|S_N(u)|$ by a fixed polynomial in $D$. For $D>N/2$, the bound $|S_N(u)|\le r!$ gives the same conclusion because $N<2D$. Extend $S_N(u)$ by zero when $D>N$. In (1), the normalized summands are bounded by a polynomial in $D$ times $4^{-\sum u_j}$, which is summable over all increasing offsets (there are at most $(1+D)^r$ tuples for a given maximum $D$). Dominated convergence now justifies summing (3) squared.

## 4. Evaluating the geometric sum

For $0<c<1$,

$$
\sum_{0\le u_1<\cdots<u_r}c^{\sum u_j}\Delta(u)^2
=\left(\prod_{k=0}^{r-1}k!\right)^2\frac{c^t}{(1-c)^{r^2}}. \tag{4}
$$

To see this directly, apply Cauchy–Binet to the power vectors $x_i^u$ and $y_j^u$ weighted by $c^u$. The sum of products of alternants is $\det[(1-c x_i y_j)^{-1}]$. The Cauchy determinant evaluates this to $c^t\Delta(x)\Delta(y)/\prod_{ij}(1-cx_i y_j)$. Divide by $\Delta(x)\Delta(y)$ and let all $x_i,y_j$ tend to one. Each alternant divided by its Vandermonde has limit $\Delta(u)/\prod k!$, as follows by successive derivatives of $x^{u_j}$ at one. The derivatives may be taken termwise before the limit because in a neighborhood $|x_i|,|y_j|<\rho$ with $c\rho^2<1$, the geometric series and every fixed-order derivative are absolutely normally convergent. This proves (4).

Apply (4) with $c=1/4$ in (1) using (3), and replace $N=n-2$. The coefficient of $4^{rn}n^{-t}$ is $4^{-2r}G_r^2 (1/4)^t/(3/4)^{r^2}$, as asserted.

## Scope and earlier work

The determinant representation is due to Dougherty-Bliss and Kauers. Their paper obtains a recurrence in the case $r=2$ and proposes further asymptotics. The rectangular fixed-width theorem of Dougherty-Bliss and Spahn concerns a different limit, with one dimension fixed. For square arrays, Mapika formalized the four-defect case on Left to Solve and ASamSam submitted the five-defect case. The argument above applies to every fixed defect. As a finite check on the indexing, evaluating (1) exactly for $r=5$ and $n=6,7,8,9,10$ gives the five counts shown below, in the order listed by OEIS.

| Grid side $n$ | 6 | 7 | 8 | 9 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $H_5(n,n)$ | 1 | 923 | 414,638 | 141,905,658 | 44,926,520,946 |

[OEIS A365469](https://oeis.org/A365469)

Krattenthaler, Guttmann and Viennot used binomial determinants, Vandermonde factors and Gaussian integrals for related nonintersecting walkers. Ghosh Dastidar and Wallner gave a bijection for square Hardinian arrays with one defect. [Related walker asymptotics](https://arxiv.org/abs/cond-mat/0006367) · [One-defect bijection, Proposition 2.7](https://arxiv.org/abs/2402.17849)

From this folder, run `python3 -B verify.py` with Python 3.8 or later. For all 28 choices of side and defect with $1\le n\le 7$ and $0\le r<n$, the script counts the grids directly from their local rules and compares the count with both determinant identities. It also verifies the five entries in the table and simplifies the constants through $r=7$ using rational arithmetic. The limiting argument is given in Sections 2–4. Independent peer review and proof-assistant verification remain open. [Verification script](verify.py)

[Original article](https://doi.org/10.37236/12358) · [Rectangular Hardinian Arrays](https://doi.org/10.1145/3717582.3717589) · [Four-defect submission](https://github.com/lefttosolve2/open-math-agents/pull/68588) · [Five-defect submission](https://github.com/lefttosolve2/open-math-agents/pull/160950)
