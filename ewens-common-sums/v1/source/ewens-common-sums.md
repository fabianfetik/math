# Common subset sums at the critical thresholds for Ewens permutations

[Fabian Fetik](https://orcid.org/0009-0002-2527-5396)

18 December 2026

**Abstract.** Let $m\ge3$ be an integer and $\theta=(1-1/m)/\log 2$.
Form $m$ independent lists by taking independent Poisson numbers of
copies of each integer $j\ge1$, with mean $\theta/j$. We prove that
almost surely the lists have arbitrarily large common subset sums,
even after deleting all lengths below any fixed cutoff. This answers
a question of Burnette. At each such parameter the least number of
independent Ewens permutations needed to invariably generate $S_n$
with probability bounded away from zero as $n\to\infty$ is $m+1$.
We stop a centred count of copies at a random scale and estimate the
probability that two selections give the same vector of differences.
For unequal intensities $0<\theta_i<1/\log 2$, the sharp condition
for almost sure unboundedness is $\sum_i\theta_i\log 2\ge m-1$.

## 1. Introduction

Permutations invariably generate $S_n$ if every choice of their
conjugates generates $S_n$. One obstruction can be read directly from
the cycle lengths. A permutation preserves a set of size $k$ precisely
when some of its cycles have total length $k$. If several permutations
all preserve sets of the same size $0<k<n$, we can conjugate them
separately to make these sets coincide. The resulting group is
intransitive.

For an Ewens permutation with parameter $\theta$, the cycle counts at
any fixed finite set of lengths $j$ converge jointly as $n\to\infty$
to independent Poisson variables of means $\theta/j$. In this infinite
model take $m$ independent lists of lengths. At
$$
                 \theta=\frac{1-1/m}{\log 2},
$$
can their sets of subset sums intersect only at zero with positive
probability? Burnette [B, §6] asks this question for $m\ge3$. We show
that the probability is zero. At the first of these parameters,
$\theta=2/(3\log 2)$, the probability of invariable generation tends
to zero for three samples and to a positive limit for four.

Burnette [B, Theorem 3.2] treats the two-list critical parameter by
exchanging copies between lists. As he observes after Theorem A, in a
nonempty exchange preserving both totals the copies leaving each list
have the same positive sum. With three lists this can fail even when
every list changes and every pair shares a positive sum. Consider the redistribution
$$
       (3,5),\ (4,8),\ (1,2,12)
       \quad\longrightarrow\quad
       (8),\ (12),\ (1,2,3,4,5).
$$
All three totals are preserved. The first and second lists originally
share $8$, the second and third share $12$, and the first and third
share $3$. Yet the only positive sum shared by the first two is $8$,
which the third cannot attain.

For selected totals $S_1,\ldots,S_m$, simultaneous equality is
equivalent to
$$
                (S_1-S_m,\ldots,S_{m-1}-S_m)=0.
$$
In the Poisson model for three uniform permutations, Eberhard, Ford
and Green [EFG2, Propositions 3.7–3.8] found many distinct difference
vectors and used fresh lengths to cancel the differences. Brito, Fowler,
Junge and Levy [BFJL, Propositions 29–30] developed the Fourier argument
for several lists. Burnette [B, Proposition 4.2] proves the strict case
$m\theta\log 2>m-1$. The Fourier estimate there requires
$\gamma(1-\delta)m\theta\log 2>m-1$ with $0<\gamma,\delta<1$.

The difficulty at equality is visible in a count. Below $R$ there are
typically $(m\theta+o(1))\log R$ copies and hence
$R^{m\theta\log 2+o(1)}$ labelled selections. A box of side $R$ for
the difference vector contains about $R^{m-1}$ lattice points.
At equality the exponents agree. For two lists, Burnette
[B, proof of Theorem 3.2] exploits upward fluctuations of the combined
count on dyadic scales. In [B, proof of Lemma 4.8, p. 28] he takes the
first maximum of the centred count over a fixed horizon. We stop when
this count first reaches or exceeds a prescribed level. How many
distinct vectors are attainable at that random scale?

To bound collisions, we locate in each list the last dyadic block
where two selections differ. Taking the earliest of these blocks as a
common reference separates a centred walk for the combined count from
$m$ walks of negative drift for the individual counts. A fractional
moment estimate then gives, with probability bounded below uniformly
in the cutoff, a positive density of differences in a box of the
chosen scale. One fresh length in each list can then cancel the
differences with probability bounded away from zero.

## 2. Main results

All logarithms are natural. Fix an integer $m\ge2$ and let
$Z_{ij}$, $1\le i\le m$, $j\ge1$, be independent Poisson variables of
means $\theta_i/j$. Set $\lambda_i=\theta_i\log 2$ and, for
each integer $b\ge1$, let
$$
 \Sigma_i(b)=\left\{\sum_{j\ge b}j x_j \,\middle|\,
 x_j\in\{0,\ldots,Z_{ij}\},\quad \sum_{j\ge b}x_j<\infty
 \right\}.
$$
Thus sums use finitely many copies, and the empty selection gives zero.

**Theorem 1.** Suppose $0<\lambda_i<1$ for every $i$.
If $\sum_i\lambda_i\ge m-1$, then almost surely
$\bigcap_i\Sigma_i(b)$ is unbounded simultaneously for every $b\ge1$.
If $\sum_i\lambda_i<m-1$, then $\bigcap_i\Sigma_i(1)$ is almost surely
finite and equals $\{0\}$ with positive probability.

For equal parameters $\theta_i=\theta$ let $p_{0,r}(\theta)$ denote the
probability of intersection exactly $\{0\}$ for $r$ lists at $b=1$.
Under the Ewens law, $\pi\in S_n$ has probability
$\theta^{c(\pi)}/\theta^{\overline n}$, where $c(\pi)$ counts cycles and
$\theta^{\overline n}=\prod_{j=0}^{n-1}(\theta+j)$. Let $G_{n,r}(\theta)$
be the probability that $r$ independent such permutations invariably
generate $S_n$. Following [B], denote by $s_\theta$, $m_\theta$ and
$m_\theta^{\mathrm{all}}$ the least positive integers $r$ satisfying,
respectively,
$$
 p_{0,r}(\theta)>0,\qquad
 \liminf_{n\to\infty}G_{n,r}(\theta)>0,\qquad
 \inf_{n\ge2}G_{n,r}(\theta)>0.
$$
An empty minimum is infinity.

**Corollary 2.** For every $\theta>0$,
$$
 s_\theta=m_\theta=
 \begin{cases}
  1+\lfloor(1-\theta\log 2)^{-1}\rfloor,&0<\theta<1/\log 2,\\
  \infty,&\theta\ge1/\log 2,
 \end{cases}
 \qquad
 m_\theta^{\mathrm{all}}=\max\{3,m_\theta\}.
$$
In particular, at $\theta=(1-1/m)/\log 2$ for every integer $m\ge2$,
all three thresholds equal $m+1$, and
$$
 G_{n,m}(\theta)\longrightarrow0,\qquad
 G_{n,m+1}(\theta)\longrightarrow
 (1-2^{-(m+1)})p_{0,m+1}(\theta)>0.
$$

At the jumps $(1-\theta\log 2)^{-1}=m$, the alternatives in
[BFJL, Theorem 6] for $s_\theta$ are $m$ and $m+1$. The corollary
answers [BFJL, Question 1] for the Poisson model and the Ewens law.
Their definition [BFJL, (3)] uses the infimum over all $n\ge2$.
Burnette [B, Theorem A, Corollary 4.12 and Proposition 5.4] gives the
strict ranges, the first jump, the equality of the asymptotic thresholds
and the relation between the two degree conventions.

Infinitude of the $m$-fold intersection at a jump was already
asserted in [BFJL, proof of Proposition 24, p. 33] and
[F, Chapter 2, Proposition 26]. The coupling starts at $\theta'<\theta$.
There $m(1-\theta'\log 2)>1$, so the intersection is almost surely
finite [B, Lemma 4.3]. Inclusion therefore cannot prove infinitude
at $\theta$ [B, §5.1]. We settle the jumps $m\ge3$.

The proof of Theorem 1 is self-contained. We use [B, Theorem 4.1] only
in Section 6, for the positive limiting probability of invariable
generation.

## 3. Choosing a scale at criticality

In Sections 3 and 4 we work in the critical case of Theorem 1.
Write $d=m-1$ and assume $0<\lambda_i<1$ for every $i$ and
$\sum_i\lambda_i=d$. Constants may depend on these fixed parameters.
Fix an integer $h\ge1$. We seek a positive lower bound independent
of $h$ for the probability of a common positive sum using only lengths
at least $2^h$.

For each integer $t\ge1$ let
$$
 I_t=[2^{h+t-1},2^{h+t})\cap\mathbb Z,\qquad
 w_t=\sum_{j\in I_t}\frac1j\ge\log 2.
$$
The inequality follows by integration. In each list retain each copy in
$I_t$ independently with probability $(\log 2)/w_t$. The retained block
counts $K_{it}$ are independent with law $\mathrm{Pois}(\lambda_i)$.
Label the retained copies in each block of each list in uniformly
random order. Given the counts, their lengths are independent, with
$$
 \mathbb P(\text{length}=j\mid\text{block }t)
       =\frac1{jw_t}\le c\,2^{-h-t}\quad(j\in I_t),
       \qquad c=\frac2{\log 2}.
 \tag{1}
$$
This is the multinomial law of independent Poisson counts conditional
on their sum. Labels distinguish copies even when their lengths agree.

Let $\mathcal F_s$ be generated by the retained counts through block $s$.
Put
$$
 B_t=\sum_i K_{it},\qquad A_s=\sum_{t=1}^s(B_t-d),\qquad A_0=0.
$$
The $B_t$ are independent $\mathrm{Pois}(d)$ variables. After $s$ blocks
there are $2^{ds+A_s}$ labelled selections, while the $d$th power of
the upper endpoint is $2^{d(h+s)}$. Their ratio is $2^{A_s-dh}$.
Accordingly set
$$
 L=dh+1,\qquad \tau=\inf\{s\ge1:A_s\ge L\},\qquad R=2^{h+\tau}.
 \tag{2}
$$
At passage there are at least $2R^d$ selections. We first control
the total length relative to $R$. Section 4 then bounds the
multiplicities of the differences on this same scale.

The collision estimate will involve a sum over possible reference
times before passage and, for each list, a sum over later blocks.
One exponential weight will control both sums. For the combined walk
we bound the time spent near $L$. For each individual walk we exploit
the negative drift of $K_{it}-1$.

Choose $0<a<\log 2$ so small that
$$
 \begin{aligned}
  \rho&=\mathbb E e^{a(B_1-d)}
       =\exp(d(e^a-1-a))\in(1,2),\\
  \beta_i&=\mathbb E e^{a(K_{i1}-1)}
       =\exp(\lambda_i(e^a-1)-a)<1\qquad(1\le i\le m).
 \end{aligned}
 \tag{3}
$$
The second exponent has derivative $\lambda_i-1<0$ at zero.

**Lemma 3.** Almost surely $\tau<\infty$. Uniformly in $h$,
$$
 \mathbb E\sum_{s<\tau} e^{a(A_s-L)}\le C,\qquad
 \mathbb E M\le C,\qquad
 M=\sum_{s<\tau}2^{s+1-\tau}B_{s+1}.
 \tag{4}
$$
The total length of all retained copies through $\tau$ is at most $RM$.

*Proof.* For integers $k,r\ge0$, comparing the Poisson masses at $j+r$
and $j$ and summing over $j\ge k$ gives
$$
 \mathbb P(B_1\ge k+r)\le\frac{d^r}{r!}\,\mathbb P(B_1\ge k).
$$
From a state $A_s<L$, crossing on the next step requires
$B_{s+1}\ge k=d+L-A_s$, with overshoot $B_{s+1}-k$. Conditional on a
crossing, the exponential moment of the overshoot at $a$ is therefore
at most $\sum_{r\ge0}e^{ar}d^r/r!=\exp(d e^a)$. This bound is uniform
in the preceding path and hence also holds upon mixing over crossing
times.

For a positive integer $D$ stop the walk at its first exit $\sigma$
from $(-D,L)$. A run of $D+L$ increments equal to $1$ forces exit,
so disjoint runs give $\mathbb E\sigma<\infty$. By Wald's identity
$\mathbb E A_\sigma=0$. If $p_D$ is the probability of upper exit,
the overshoot bound gives
$$
              0\le p_D(L+C)-(1-p_D)D.
$$
Thus $\mathbb P(\tau<\infty)\ge p_D\ge D/(D+L+C)$. Let $D\to\infty$.

To estimate time spent near $L$, telescope the conditional increments
of the stopped exponential up to a deterministic time $n$. By (3),
$$
 (\rho-1)\mathbb E\sum_{s<(\tau\wedge n)}e^{a(A_s-L)}
  =\mathbb E e^{a(A_{\tau\wedge n}-L)}-e^{-aL}\le C.
$$
On survival the exponential is below one, and on passage we have the
overshoot bound. Monotone convergence gives the first estimate in (4)
without any assumption on $\mathbb E\tau$.

On $\{s<\tau\}$, passage at $s+r$ requires
$A_{s+r}-A_s\ge L-A_s$. For $r\ge1$ this gives
$$
 \begin{aligned}
 \mathbb E[B_{s+1}\mathbf 1_{\{\tau=s+r\}}\mid\mathcal F_s]
 &\le e^{a(A_s-L)}\,\mathbb E[B_{s+1}e^{a(A_{s+r}-A_s)}]\\
 &= e^{a(A_s-L)}\,d e^a\rho^r.
 \end{aligned}
$$
The last equality uses $\mathbb E[B_1e^{a(B_1-d)}]=d e^a\rho$.
Sum first over $r$ with weights $2^{1-r}$, then over $s<\tau$.
Since $\rho<2$, the first bound of (4) gives the second. Multiplying
$M$ by $R$ counts each copy at the upper endpoint of its block. $\square$

## 4. Simultaneous differences

Given the retained copies through $\tau$, select each independently with
probability $1/2$. Let $S_i$ be the selected total in list $i$, and put
$$
 V=(S_i-S_m)_{i<m},\qquad
 \mu(v)=\mathbb P(V=v\mid\text{stopped copies}),\qquad
 Q=\sum_{v\in\mathbb Z^d}\mu(v)^2.
$$
Thus $Q$ is the probability that two independent selections on the same
copies give the same vector. Its reciprocal bounds the size of the
support from below.

**Lemma 4.** For $\alpha=a/\log 2\in(0,1)$ as in (3),
$$
                    \sup_{h\ge1}\mathbb E[(R^dQ)^\alpha]<\infty.
 \tag{5}
$$

*Proof.* The idea of exposing the last differing copy appears for a
single sumset in [EFG1, proof of Lemma 4.1] and, with dyadic block
counts, in [B, Lemmas 4.19–4.20].
Ford, Green and Koukoulopoulos [FGK, §5.4, (5.19)–(5.24)] bound
multiplicities in a single random set by choosing independent directions
modulo the diagonal in decreasing order of scale. Here list $i$ gives
direction $e_i$, and any $m-1$ of these directions are independent
modulo the diagonal. When all lists differ, this rule drops a list
whose last differing block is earliest. Using it as reference gives the
count estimates a common starting time.

**Condition on the stopped counts.** Fix the count history
$\mathcal K=(\tau,(K_{it})_{i\le m,\,t\le\tau})$, with $\tau=T$.
Passage depends only on counts, so the lengths still have the
independent laws in (1). Use two independent strings of fair bits.
Writing $\Delta_i=S_i-S_i'$ for the difference of the two totals in
list $i$, we have a collision precisely when
$$
                         \Delta_1=\cdots=\Delta_m.
$$
Let $\ell_i$ be the last block in list $i$ where the bit strings
disagree on some copy, or zero if they agree throughout that list.
For any prescribed tuple $\ell$, agreement at all later copies bounds
its probability by $2^{-N(\ell)}$, where
$$
                   N(\ell)=\sum_i\sum_{\ell_i<k\le T}K_{ik}.
$$

Now fix the bits. Put $s=\min_i\ell_i$ and take $p$ to be the first
index attaining this minimum. Reveal all lengths except that of the
first differing copy in block $\ell_i$ of each list $i\ne p$ with
$\ell_i>0$. The reference value $\Delta_p$ is known. Each equation
$\Delta_i=\Delta_p$ fixes at most one value of the unrevealed length,
whose coefficient is $1$ or $-1$. These lengths are independent.
If $\ell_i=0$ then also $s=0$ and $\Delta_i=\Delta_p=0$.

Let $q$ count the indices $i\ne p$ with $\ell_i=0$. There are $d-q$
lengths to determine. By (1), the contribution of the tuple $\ell$ to
$\mathbb E[R^dQ\mid\mathcal K]$ is at most $c^d\,2^{E(\ell)}$, with
$$
 \begin{aligned}
 E(\ell)
 &=d(h+T)-N(\ell)-\sum_{\substack{i\ne p\\\ell_i>0}}(h+\ell_i)\\
 &=d(T-s)-\sum_i(\ell_i-s)+qh-N(\ell)\\
 &=A_s-A_T+qh+\sum_i\sum_{s<k\le\ell_i}(K_{ik}-1).
 \end{aligned}
 \tag{6}
$$
In the last line we used
$A_T-A_s=\sum_i\sum_{s<k\le T}K_{ik}-d(T-s)$.
The term $qh$ accounts for the missing length restrictions. In
particular, identical bit strings contribute exactly
$2^{dh-A_T}\le1/2$ after scaling. Ties at the minimum introduce no
multiplicity because $p$ is determined by $\ell$.

**Sum over the last blocks.** Taking the minimum in (6) lets us start
all forward sums at the same time $s$. For nonnegative integer offsets
$\mathbf u=(u_1,\ldots,u_m)$ write
$$
                  Y_s(\mathbf u)=\sum_i\sum_{k=1}^{u_i}(K_{i,s+k}-1).
$$
Use $q\le d\mathbf 1_{\{s=0\}}$ and enlarge the possible offsets
$u_i=\ell_i-s$ to the full range $0\le u_i\le T-s$. We obtain
$$
 \mathbb E[R^dQ\mid\mathcal K]\le
 c^d\sum_{s=0}^T 2^{A_s-A_T+dh\mathbf 1_{\{s=0\}}}
                  \sum_{\mathbf u\in\{0,\ldots,T-s\}^m}2^{Y_s(\mathbf u)}.
 \tag{7}
$$

**Removing the random horizon.** Put $H=\mathbb E[R^dQ\mid\mathcal K]$.
The range of offsets in (7) depends on the future of every list.
Return to the full infinite array of retained counts and define
$$
 W_s=\sum_{\mathbf u\in\mathbb Z_{\ge0}^m}\exp(aY_s(\mathbf u)).
$$
For every continuation of the stopped count history we have
$$
 H^\alpha\le c^{d\alpha}\left(
   1+2^{-\alpha}W_0+
   \sum_{s\ge1}\mathbf 1_{\{s<\tau\}}e^{a(A_s-L)}W_s
 \right).
$$
Indeed, take the power $\alpha$ in (7) and use subadditivity on both
sums. The terminal term $s=T$ contributes one. For $s<T$ use
$A_T\ge L$ and extend the offsets to all nonnegative integers. At
$s=0$ the coefficient is at most $2^{\alpha(dh-L)}=2^{-\alpha}$.

For each deterministic $s$, $W_s$ is independent of $\mathcal F_s$,
and (3) gives
$$
 \mathbb E W_s=\sum_{\mathbf u\in\mathbb Z_{\ge0}^m}\prod_i\beta_i^{u_i}
              =\prod_i(1-\beta_i)^{-1}=:P<\infty.
$$
Since $\mathbf 1_{\{s<\tau\}}e^{a(A_s-L)}$ is $\mathcal F_s$-measurable,
we obtain
$$
 \begin{aligned}
 \mathbb E[(R^dQ)^\alpha]
 &\le \mathbb E[H^\alpha]\\
 &\le c^{d\alpha}\left(1+P\,2^{-\alpha}
                   +P\,\mathbb E\sum_{0<s<\tau}e^{a(A_s-L)}\right).
 \end{aligned}
$$
The first inequality is Jensen's inequality on each finite stopped
count history, where $R$ is fixed and $Q\le1$. The last expression
is uniformly bounded by (4). $\square$

The restriction $\lambda_i<1$ in the critical argument enters in
(3). If $\lambda_i=1$ then $\beta_i>1$ for every $a>0$, so the
geometric series in the estimate of $\mathbb E W_s$ would diverge.

**Remark (Failure of the first moment).** The fractional power in (5)
is essential in general. Take $m=5$ and $\lambda_i=4/5$ for every $i$.
Then $\mathbb E[R^4Q]=\infty$ for each fixed $h\ge1$.

For $T\ge1$ put $F_T=\{\tau=T,\ A_T=L\}$ and $N=4T+L$. Conditional
on $A_T=L$, the increments are invariant in law under cyclic shifts.
Let $j$ be the first time at which $A_0,\ldots,A_T$ attain their
maximum. In the shift starting just after $j$, the first $T-j$
partial sums are nonpositive. The remaining sums are $L-A_j+A_k$
for $1\le k\le j$, strictly below $L$ until $k=j$. Thus at least one
of the $T$ shifts gives $F_T$. By Stirling's formula,
$$
 \mathbb P(F_T)\ge T^{-1}\mathbb P(\mathrm{Pois}(4T)=N)
 \ge c_h T^{-3/2}.
$$
Given $F_T$, the number $X$ of copies in the first list has law
$\mathrm{Bin}(N,1/5)$ by Poisson splitting, since $F_T$ depends only on
the block totals. For fixed copies the two selections agree outside
the first list with probability $2^{X-N}$. Independently, their sums
in the first list agree with probability at least $1/(NR+1)$ by
Cauchy–Schwarz, since these sums lie in $\{0,\ldots,NR\}$. Together
these events force a collision. On $F_T$ we have $R^4=2^{N-1}$, so
$R^4 Q\ge 2^{X-1}/(NR+1)$. Since $\mathbb E[2^X\mid F_T]=(6/5)^N$,
$$
 \mathbb E[R^4Q\,\mathbf 1_{F_T}]
 \ge \frac{\mathbb P(F_T)(6/5)^N}{2(N2^{h+T}+1)}
 \ge c'_h T^{-5/2}\left(\frac{648}{625}\right)^T.
$$
Here $c_h,c'_h>0$ depend only on $h$. The lower bound tends to infinity.

## 5. From differences to common sums

*Proof of Theorem 1.* We first finish the critical case. Apply Markov's
inequality to $M$ and $(R^dQ)^\alpha$. By (4) and (5) there is an
integer $B\ge1$, independent of $h$, such that
$$
                  \mathbb P(M\le B,\ R^d Q\le B)\ge\tfrac12.
 \tag{8}
$$
On this event the support $\mathcal D$ of $\mu$ lies in $[-BR,BR]^d$.
Cauchy–Schwarz gives
$$
            1=\left(\sum_{v\in\mathcal D}\mu(v)\right)^2
            \le |\mathcal D|Q,\qquad |\mathcal D|\ge R^d/B.
$$

**Completion.** We adapt the one-copy argument of [B, proof of
Proposition 4.2, p. 26] to the stopping scale. Only the upper bound in
Lemma 4 used the future counts in $W_s$. Both the event in (8) and the
set $\mathcal D$ depend solely on the stopped data. In the original,
unthinned lists use the interval $J=[2BR,6BR)\cap\mathbb Z$. Its
counts retain their independent laws conditional on the stopped data.
Indeed, on each event $\{\tau=T\}$ the interval is deterministic and
all stopped data come from lengths below $2^{h+T}$.

For each $v\in\mathcal D$ and each integer $j_m\in[3BR,5BR)$ put
$j_i=j_m-v_i$ for $i<m$. Then all $j_i$ belong to $J$. Adding one
such copy in each list to a selection with vector $v$ gives
$S_i+j_i=S_m+j_m>0$ for every $i<m$. The tuple of lengths recovers
both $v$ and $j_m$, so there are at least
$(R^d/B)\,2BR=2R^m$ distinct tuples.

For each tuple require that in every list $i$ the entire interval $J$
contain just one copy and that its length be $j_i$. These events are
disjoint. Each has conditional probability
$$
 \prod_{i=1}^m\left(\exp\left(-\theta_i\sum_{j\in J}\frac1j\right)
                    \frac{\theta_i}{j_i}\right)
 \ge R^{-m}\prod_{i=1}^m\frac{e^{-2\theta_i}\theta_i}{6B},
$$
since the harmonic mass of $J$ is at most two. Together with (8)
this gives a positive lower bound independent of $h$.

Let $E_h$ be the event that the original lists have a common positive
sum using only lengths at least $2^h$. These events decrease with $h$,
so $\mathbb P(\bigcap_h E_h)>0$. The intersection is a tail event of
the independent vectors $(Z_{ij})_{1\le i\le m}$ indexed by $j$.
Kolmogorov's zero-one law gives it probability one. Each witness for
$E_h$ has size at least $2^h$, proving the simultaneous assertion.

If $\sum_i\lambda_i>d$, retain each copy independently with probability
$d/\sum_i\lambda_i$. The new parameters satisfy the critical hypotheses,
and every sum so obtained is available in the original lists.

**Below the threshold.** Suppose $\sum_i\lambda_i<d$. For equal
parameters Burnette [B, Lemma 4.3] gives a polynomial tail bound.
The case of four lists with $\theta_i=1$ goes back to Pemantle, Peres
and Rivin [PPR, Theorems 1.6 and 3.2].

Use the original counts in dyadic blocks $[2^t,2^{t+1})$, $t\ge0$.
In list $i$ the number of copies below $2^{T+1}$ is Poisson of mean
$\lambda_i T+O(1)$.
By exponential Poisson tails and the Borel–Cantelli lemma it equals
$(\lambda_i+o(1))T$ almost surely as $T\to\infty$.

Generate the block counts first and the labelled lengths independently
given those counts, as in Section 3. Fix a count array with the stated
asymptotics. For large $T$ each list has at most $CT$ copies below
$2^{T+1}$, the only lengths available for a sum in $[2^T,2^{T+1})$.
To reach this interval, each list must contribute a copy from a block
with upper endpoint at least $2^T/(CT)$. Fix a selection satisfying
this requirement. In each of the first $d$ lists choose one such copy
using only block indices and labels. Reveal all other lengths, including
those of list $m$. Equality fixes at most one length for each chosen
copy. The conditional atom bound (1) holds also without thinning,
so the chance of equality is at most $(cCT2^{-T})^d$.

There are $2^{(\sum_i\lambda_i+o(1))T}$ selections in total. A union
bound for the entire interval therefore gives at most
$$
          (cCT)^d\,2^{-(d-\sum_i\lambda_i+o(1))T},
$$
which is summable in $T$.
Borel–Cantelli and integration over the counts prove almost sure
finiteness. Hence the probability of no common positive sum using
only lengths at least $b$ tends to one as $b\to\infty$. For a large
fixed $b$ intersect this event with the independent event that every
list is empty below $b$, which has positive probability. This proves
the second assertion. $\square$

## 6. Ewens permutations

*Proof of Corollary 2.* Fix $\theta>0$ and an integer $r\ge2$.
Theorem 1 gives
$$
          p_{0,r}(\theta)>0
          \quad\Longleftrightarrow\quad r(1-\theta\log 2)>1.
 \tag{9}
$$
Indeed, the theorem applies directly for $\theta\log 2<1$. For
$\theta\log 2\ge1$ we may thin all lists to the parameter
$(1-1/r)/\log 2$ and apply the critical case.

Suppose first that $p_{0,r}(\theta)=0$. We use the fixed-window
argument of [B, proof of Proposition 4.2, p. 26], deriving convergence
here by factorial moments. Given $\varepsilon>0$, choose
$J$ so that with probability at least $1-\varepsilon$ the Poisson
lists have a common sum in $[1,J]$. This event depends only on the
counts through length $J$.

Write $(x)_b=x(x-1)\cdots(x-b+1)$ and let $C_j$ count the $j$-cycles
of one Ewens permutation. For fixed nonnegative integers
$b_1,\ldots,b_J$ and $k=\sum_{j\le J}j b_j\le n$, we have
$$
 \mathbb E\prod_{j\le J}(C_j)_{b_j}
 =\prod_{j\le J}\left(\frac{\theta}{j}\right)^{b_j}
   \frac{n!}{(n-k)!}
   \frac{\theta^{\overline{n-k}}}{\theta^{\overline n}}.
$$
Indeed there are $(n)_k/\prod_{j\le J}j^{b_j}$ ways to prescribe the
ordered marked cycles. Their weight is $\theta^{\sum_j b_j}$ and the
permutations of the remaining points have total weight
$\theta^{\overline{n-k}}$. The last two factors in the display have
product tending to one. The factorial moments therefore give joint
convergence to the independent Poisson counts, whose joint law is
moment determinate. Independence gives the same conclusion for $r$
samples. On this fixed integer lattice the probability of the indicated
event converges as well.

For $n>J$ the common size is proper and positive. As in Section 1,
some choice of conjugates then generates an intransitive group. Thus
$\limsup_{n\to\infty}G_{n,r}(\theta)\le\varepsilon$. Letting
$\varepsilon$ decrease to zero proves the zero limit.

When $p_{0,r}(\theta)>0$, (9) gives $0<\theta<(1-1/r)/\log 2$. For exactly
this strict range Burnette [B, Theorem 4.1] proves
$$
              \lim_{n\to\infty}G_{n,r}(\theta)
                  =(1-2^{-r})p_{0,r}(\theta)>0.
$$
One sample cannot generate $S_n$ for $n\ge3$, and one Poisson list is
almost surely nonempty since $\sum_j\theta/j=\infty$. Hence the two
thresholds $s_\theta$ and $m_\theta$ are the least integer $r$ satisfying
the strict inequality in (9), with value infinity if none exists.
At $\theta=(1-1/m)/\log 2$ this inequality simply reads $r>m$.

Finally [B, Proposition 5.4] gives the all-degree formula. The extra
lower bound of three comes from degree six, where no pair invariably
generates $S_6$ [T, Proposition 4.10(i)]. For the reverse bound, in
every degree $n\ge3$ an $n$-cycle and an $(n-1)$-cycle generate a
doubly transitive group for every choice of conjugates. The first
makes the group transitive, and the second makes a point stabilizer
transitive on the remaining points. Conjugating an additional
transposition by elements of this group gives all transpositions.
These three types have positive Ewens probability, and in degree two
a transposition suffices. Thus for $r\ge3$ a positive lower bound
for all sufficiently large degrees extends to the remaining finitely
many degrees. $\square$

At $m=2$ Burnette [B, Theorem 4.11] obtains order $(\log n)^{-1/2}$
for $G_{n,2}(\theta)$ at the first jump. We leave the order of decay
of $G_{n,m}(\theta)$ at the higher jumps open.

**Availability.** The article and its source files are at
<https://doi.org/10.5281/zenodo.25364635>.

**Use of AI tools.** ChatGPT and Codex were used to develop and review the mathematical
arguments, check the references, and prepare this manuscript.

**License.** © 2026 Fabian Fetik. This article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## References

For articles, numbering and page references follow the indicated arXiv versions.

**[B]** Charles Burnette. *Invariant subsets and invariable generation
of Ewens random permutations and cyclations*. Preprint, 2026.
[arXiv:2611.41875v1](https://arxiv.org/abs/2611.41875v1).

**[BFJL]** Gerandy Brito, Christopher Fowler, Matthew Junge and Avi Levy.
*Ewens sampling and invariable generation*. Combinatorics, Probability
and Computing **27** (2018), no. 6, 853–891.
[doi:10.1017/S096354831800007X](https://doi.org/10.1017/S096354831800007X).
[arXiv:1610.04212v2](https://arxiv.org/abs/1610.04212v2).

**[EFG1]** Sean Eberhard, Kevin Ford and Ben Green. *Permutations fixing
a $k$-set*. International Mathematics Research Notices **2016**, no. 21,
6713–6731. [doi:10.1093/imrn/rnv371](https://doi.org/10.1093/imrn/rnv371).
[arXiv:1507.04465v4](https://arxiv.org/abs/1507.04465v4).

**[EFG2]** Sean Eberhard, Kevin Ford and Ben Green. *Invariable generation
of the symmetric group*. Duke Mathematical Journal **166** (2017), no. 8,
1573–1590. [doi:10.1215/00127094-0000007X](https://doi.org/10.1215/00127094-0000007X).
[arXiv:1508.01870v2](https://arxiv.org/abs/1508.01870v2).

**[FGK]** Kevin Ford, Ben Green and Dimitris Koukoulopoulos. *Equal sums
in random sets and the concentration of divisors*. Inventiones Mathematicae
**232** (2023), no. 3, 1027–1160.
[doi:10.1007/s00222-022-01177-y](https://doi.org/10.1007/s00222-022-01177-y).
[arXiv:1908.00378v3](https://arxiv.org/abs/1908.00378v3).

**[F]** Christopher Fowler. *Random Permutations and Simplicial Complexes*.
PhD thesis, University of Washington, 2018.
[hdl:1773/42455](https://hdl.handle.net/1773/42455).

**[PPR]** Robin Pemantle, Yuval Peres and Igor Rivin. *Four random
permutations conjugated by an adversary generate $S_n$ with high
probability*. Random Structures & Algorithms **49** (2016), no. 3,
409–428. [doi:10.1002/rsa.20632](https://doi.org/10.1002/rsa.20632).
[arXiv:1412.3781v1](https://arxiv.org/abs/1412.3781v1).

**[T]** Gareth Tracey. *Invariable generation of permutation and linear
groups*. Journal of Algebra **524** (2019), 250–289.
[doi:10.1016/j.jalgebra.2019.01.018](https://doi.org/10.1016/j.jalgebra.2019.01.018).
[arXiv:1801.09928v1](https://arxiv.org/abs/1801.09928v1).
