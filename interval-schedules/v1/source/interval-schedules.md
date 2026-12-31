# Sharp return gaps for intervals in matroid schedules

[Fabian Fetik](https://orcid.org/0009-0002-2527-5396)

18 December 2026

**Abstract.** Given feasible rational frequencies on a matroid, we
order its elements and schedule independent sets so that each interval
receives the floor or ceiling of its total rate every day.
For either outcome of frequency $x$, every return gap $b\ge3$
satisfies $xb\le5/\phi^2$, where $\phi$ is the golden ratio.
For a common denominator $D$ we attain this sharp bound with exact
frequencies, period $O(D^2)$ and logarithmic count error in every time
window. A quadratic period is necessary for infinitely many $D$ even
at rank one. On these equal-rate examples the bound forces a fixed
Fibonacci step, apart from isolated steps one cell shorter. We find
the optimal constant for each such $D$. Relaxing it to $2$
permits period $D$.

## 1. The cost of serving consecutive groups

Serve one of $D$ labels each day, all equally often. Repeating a
permutation serves each label every $D$ days. On a circle, $w$
consecutive labels have mean return gap $D/w$. How small can the
ratio of largest gap to mean be for all such groups at once?

For $D=3194$ a single permutation keeps every gap within twice
the mean. Reduce the factor to $5/\phi^2=1.9098\ldots$, still
allowing gaps of two days. Each label must now occur at least
**89 times** per period, even with free choice of circular order.
On an infinite family this minimum multiplicity grows linearly with $D$.

### Schedules and rounding

Let $M$ be a matroid on a set $E$ of $n\ge1$ labels. Take $g$
in the convex hull of the incidence vectors of independent sets, with
$Dg$ integral for some positive integer $D$. Write
$g(I)=\sum_{e\in I}g_e$. A schedule of period $P$ selects an
independent set $S_d$ each day, with $S_{d+P}=S_d$. It is *exact*
if each $e$ occurs $Pg_e$ times per period. The least common
denominator of the rates then divides $P$.

Choose one order of $E$. An *interval* consists of consecutive
labels, possibly the whole list. When $g(E)$ is integral we also
include intervals crossing the end of the list. We require
$$
  |S_d\cap I|\in\{\lfloor g(I)\rfloor,\lceil g(I)\rceil\}
  \quad\text{for every day }d\text{ and interval }I.   \tag{1}
$$
For nonintegral $g(I)$, exactness forces the upper count to occur
with frequency $\{g(I)\}$, the fractional part of $g(I)$, and the
lower count with frequency $1-\{g(I)\}$. For either event let $x$
be its frequency
and $b$ the largest gap in days between successive occurrences,
including across periods. We ask for
$$
  xb\le\max\{C,2x\}.                 \tag{2}
$$
Only gaps of length at least three are constrained. In a window $W$
of $t$ consecutive days we measure the absolute count error for either
event by the following quantity, which vanishes for integral $g(I)$
by (1).
$$
  \Delta(I,W)=
  \left|\sum_{d\in W}|S_d\cap I|-t g(I)\right|.
$$

Set $\phi=(1+\sqrt5)/2$, $\alpha=\phi^{-2}$, $H=5\alpha$
and $C_D=5\lfloor D\alpha\rfloor/D$. Use Fibonacci numbers
$F_0=0,\ F_1=1,\ F_{i+2}=F_{i+1}+F_i$.

**Theorem 1.** Let $M,g,D$ be as above.

1. There is an order and an exact schedule
   satisfying (1) and (2) with $C=H$ and period $P<750D^2$
   divisible by $D$. For $D\ge3000$ the same schedule works at $C_D$.
2. Suppose $D=2F_k$ for odd $k\ge9$. On the uniform rank-one matroid
   $U_{1,D}$ at rates $1/D$, any exact schedule meeting (2)
   with $C=H$ in some order has
   $$
     P\ge D F_{k-6}\sim \frac{D^2}{2\phi^6}.
   $$
   On this input the least coefficient over all orders and periods
   is $C_k^*=\max\{C_D,16F_{k-3}/D\}$. The construction in part 1
   attains this guarantee for every $M,g$ at this $D$.
3. For the same $D=2F_k$, every $M,g$ admits an order and an
   exact schedule satisfying (1) and (2) with $C=2$ and $P=D$.

Both constructions use at most $n+1$ distinct daily sets, at most $n$
for integral total. With an absolute implied constant they satisfy
$$
  \Delta(I,W)=O(\log(2+\min\{t,D\}))\quad
  \text{for all }I,W.                               \tag{3}
$$
Preprocessing and access to any day modulo $P$ take polynomial
time in the binary input, including $D$. Only preprocessing uses
the Boolean independence oracle.

For $D=3194=2F_{17}$, part 2 forces at least $F_{11}=89$
visits per label. The first two optima in this family are $128/68$
and $336/178$. From $466=2F_{13}$ onwards $C_k^*=C_D\to H$,
so $H$ is the best uniform coefficient. The period lower bound
does not require (3). Section 5 explains the sharpness of (3).

An Euler tour turns the rounding events into arcs of one circle.
We visit it in blocks of a Fibonacci rotation. For the converse,
four-day windows bound each step and longer windows bound the
accumulated shortfall. Over a period it must reach a full turn.

### Related problems

Wu and Chen [12, Section III] assign each label a distinct slot
in channel allocation. Their additive error for a cyclic group is
$b-\lceil D/w\rceil$. We bound $b/(D/w)$ for $b\ge3$ and
allow repeated visits within a period.

In bamboo trimming label $e$ grows by $g_e$ daily before selected
labels reset to zero. A gap of $b$ days costs $bg_e$ just before
the next cut. The largest cyclic gap bounds the first wait from
zero as well. Unit rates are served daily. Thus part 1 gives pre-cut
height at most $\max\{H,2g_*\}<2$, where $g_*$ is the largest
strictly fractional rate or zero if none exists.

For rational base vectors, Mendoza-Cadena et al. [8, Section 3 of
the expanded version] use matroid intersection to round individual
prefix counts over a common denominator period. Arndt, Moseley and
Pruhs [2, Theorem 2] efficiently achieve constant individual prefix
discrepancy. Even prefix errors below one allow long gaps.
The repeated word $b\,b\,a\,a\,a\,b\,b$ at rates
$3/7,4/7$ for $a,b$ has both errors at most $6/7$, yet the
gap from day 2 to day 6 costs $16/7$ at $b$. The missed-run
formula in [8, proof of Lemma 3.1] counts three days here.
Pre-cut height includes growth on the cut day too.

Wang [11, Theorem 1] samples arcs at Fibonacci steps to achieve
pre-cut height below two in period at most $200n+1$ with free
service frequencies. We use Wang's placement algorithm. Exact
frequencies can force periods exponential in the input length.

## 2. Reduction to a word on a circle

A *word* of period $P$ visits each cell of $\mathbb Z/D\mathbb Z$
exactly $P/D$ times per period. A cyclic interval of $w$ cells
is hit with frequency $w/D$.

**Proposition 2.** One can order $E$ and assign an independent set
to each cell so that reading these sets along any word gives an exact
schedule satisfying (1). Each nonconstant rounding event is a hit on
one cyclic interval of cells. The assignment has the support and
preprocessing bounds of Theorem 1.

Conversely, on $U_{1,D}$ at rates $1/D$ exactness forces a
singleton every day. Numbering the labels in order gives a word
testing all cyclic intervals. Even linear intervals suffice by
complementation when both outcomes are tested. Thus for fixed
$D,P$, gap and count bounds in terms of $x,t$ are feasible
for every input with $Dg$ integral if and only if one word meets
them on all nonempty proper cyclic intervals.

**Proof.** Put $h=\lceil g(E)\rceil$. For nonintegral total adjoin
a coloop of rate $h-g(E)$. Truncate to rank $h$ in either case.
The rank inequalities $g(A)\le r(A)$ hold by averaging and persist
since the coloop adds one rank and the new total is $h$. Delete
zero rates temporarily to remove all loops. The all-zero case is immediate.

The integer widths $v_e=Dg_e$ satisfy $v(A)\le D r(A)$ for all
$A$. By the weighted circle theorem of van den Heuvel and Thomassé
[5, Theorem 2.1 of the preprint], each label can be placed on $v_e$
consecutive cells so that the labels covering each cell form an
independent set. Wang [11, Appendix A,
Proposition 4] computes the starts in time polynomial in the number
of labels and $\log(2D)$. Each modified independence test takes at
most one original query. The widths sum to $Dh$, so every cover
has size exactly $h$.

Direct each proper positive arc from its start to its exclusive end.
Constant coverage balances indegree and outdegree at every endpoint.
If the underlying graph is disconnected, rotate one component clockwise
until an endpoint meets another component. The cyclic order persists
until contact. When endpoints coalesce, the intervening runs vanish
and the cover following the last endpoint remains by the half-open
convention. Even simultaneous contacts create no new cover. Each
rotation reduces the endpoint count. Minimizing forward distance
over moving and stationary endpoint pairs avoids scanning the grid.

Attach full and empty arcs as loops anywhere on the connected graph,
creating a vertex if necessary. Take an Euler tour ending with the
extra label if present, then drop that label. Rotate the start to
zero. In the resulting order $e_1,\ldots,e_n$, put $s_0=0$ and
$s_i=\sum_{\ell=1}^i v_{e_\ell}$. The arc of $e_i$ is the
projection of $[s_{i-1},s_i)$ modulo $D$.

An interval $I$ now traces $Dg(I)$ consecutive cells with
multiplicity, also across the ends when the total is integral.
Each full turn covers every cell once. The remainder gives an
extra copy on a cyclic interval of $D\{g(I)\}$ cells. It and its
complement represent the two outcomes. Reading the cover of each
visited cell gives exactness since $e$ covers $v_e$ cells.
Covers change only at the $n+1$ prefix residues, the first and
last coinciding for integral total. Storing the prefixes suffices
for direct access. $\square$

The order matters. Allow at most one label from each of $\{a,b\}$
and $\{c,d\}$, all at rate $1/2$. In the order $a,c,b,d$, each
adjacent pair must contribute one label. Both alternating choices
are dependent. The order $a,b,c,d$ works.

One visit per cell gives (1) in period $D$. Which orders of visits also give (2) and (3)?

## 3. Two ways to order the visits

Identify cell $a$ with $[a/D,(a+1)/D)$ on the unit circle.
A sample names the cell containing it. We choose the samples in blocks
of a rotation, shifting the blocks to make the frequencies exact.

The constant $H$ already
appears for the irrational rotation by $\alpha$. By Slater's
three-gap theorem [1, Section 4], the largest return gap to a
half-open arc of length $\phi^{-3}<x<\phi^{-2}$ is five.
Indeed four successive points leave a spacing $\alpha$, and five
leave at most $\phi^{-3}$. Thus $xb$ approaches $H$ from below.

We use translated blocks of $q=F_s$ samples at step $u=F_{s-2}/q$.
The corresponding slot order, up to reflection and translation,
occurs in golden ratio scheduling [6, Section V] [9, Appendix].
The points $(i/q,\{iu\})$, $0\le i<q$, form the Fibonacci lattice.
Its largest empty axis-parallel rectangle on the torus has area
$2/q$ [3, Theorem 2 of the preprint]. Wang [11, Lemma 3] gives
the first bound in (4) at $L=F_i$ after reflection and scaling.
We need the margin below two and the traversal used in Section 4.

### 3.1. Spacings and counts within a block

For $s\ge4$, let $G_s(L)$ be the largest circular spacing of
$L$ consecutive samples. Translation makes it independent of the
starting day.

**Lemma 3.** If $2\le L<q$ and $F_i\le L<F_{i+1}$, then
$$
  G_s(L)\le \frac{F_{s-i+2}}{q},\qquad (L+1)G_s(L)\le2.       \tag{4}
$$
If also $s\ge i+4$ and $L\ne4$, then $(L+1)G_s(L)<1.90$.
For any arc of length $x$, the number of hits in $v\le q$
consecutive samples differs from $vx$ by $O(\log(2+v))$.

**Proof.** The Fibonacci recurrence gives
$$
 F_h F_{s-2}-F_{h-2}F_s=(-1)^h F_{s-h}\qquad(2\le h\le s).
 \tag{5}
$$
Traverse the first $F_i$ time indices by adding
$(-1)^{i-1}F_{i-1}$ modulo $F_i$. Consecutive Fibonacci numbers
are coprime, so this is a single cycle. Its two possible jumps in
time are $(-1)^{i-1}F_{i-1}$ and $(-1)^i F_{i-2}$.
By (5) they advance clockwise by $F_{s-i+1}/q$ and
$F_{s-i+2}/q$, respectively. For a jump of $-1$ use
$-F_{s-2}\equiv F_{s-1}\pmod q$. The clockwise jumps visit every
point, so each spacing is covered by some jump. Further samples
can only subdivide spacings.

For the product bound put $a=i-2,\ r=s-i-1$. Fibonacci addition gives
$$
 (L+1)G_s(L)\le\frac{F_{i+1}F_{s-i+2}}{F_s}
  =2-\frac{F_aF_r}{F_s}.                         \tag{6}
$$
When $s\ge i+4$, we have $r\ge3$. For $i\ne4$, both
$z=F_{a-1}/F_a$ and $z'=F_{r-1}/F_r$ are at most $2/3$.
Expanding the Fibonacci numbers gives
$$
  \frac{F_s}{F_aF_r}
  =\frac{F_{a+4}F_r+F_{a+3}F_{r-1}}{F_aF_r}
  =5+3z+(3+2z)z'\le 89/9<10 .
$$
When $i=4$ and $L\ne4$ we have $L=3$, so the first inequality
in (6) gains a factor $4/5$.

Split $v$ greedily into $O(\log(2+v))$ distinct Fibonacci lengths
$F_h$, $h\ge2$. On each piece keep the starting point and replace
$u$ by $F_{h-2}/F_h$. By (5) each sample moves at most
$F_{s-h}/q\le1/F_h$. The resulting uniform grid has count error
at most one. Only constantly many grid points lie within $1/F_h$
of either endpoint, so each piece costs bounded error. $\square$

Since $qu$ is integral, consecutive unshifted blocks continue the
same rotation, even across periods. Shifts in a range of length
$\eta$ increase the largest spacing by at most $\eta$. Indeed,
subtract the midpoint of the range from all shifts. Trimming
$\eta/2$ at each end of an empty arc after shifting leaves an
empty arc for the original points.

### 3.2. Two blocks at coefficient two

For $D=2F_k$ as in part 3 of Theorem 1 put $q=F_k,\ p=F_{k-2}$.
Use two blocks of $q$ days, with shifts $0$ and $1/D$, giving
$$
  2(ip\bmod q)+e,\qquad 0\le i<q,\quad e=0,1,
$$
with $e$ fixed per block. Before shifting, the pairs of days and
cells scaled by $1/D$ form the doubled Fibonacci lattice of generator
$2p$ and dispersion $2/D$ [3, end of the proof of Theorem 3 in the preprint].
Each even cell occurs twice. Shifting the second block gives a permutation.

In a return gap $b\ge3$ for $w$ consecutive cells, the $L=b-1$
intervening days leave a spacing of at least $w+1$ grid units.
Before shifting, the largest spacing is at most $2D/b$ by (4) if
$L<q$, and exactly two if $L\ge q$, again at most $2D/b$
since $b\le D$. Shifting costs at most one unit, so
$$
  w+1\le 2D/b+1,\qquad wb/D\le2 .
$$

Removing full periods leaves at most three block pieces.
Lemma 3 gives (3) and the permutation formula gives direct access,
proving part 3.

### 3.3. Shorter gaps by using more blocks

A single block visits all cells equally often precisely when
$D\mid F_s$, since its samples form a uniform grid. For
$D=2F_k$ as in part 2 with $3\nmid k$, this forces $3k\mid s$.
Indeed $\gcd(F_k,F_s)=F_{\gcd(k,s)}$ by Fibonacci addition and
the Euclidean algorithm, and $F_s$ is even exactly when $3\mid s$.
So even one such block takes at least $F_{3k}=\Omega(D^3)$ days.

For $D=1$ use the constant word. Otherwise take the first even
$s$ with $q=F_s\ge250D$. Then $q<750D$. Put
$p=F_{s-2}$, $u=p/q$. By recurrence,
$$
  F_s\alpha-F_{s-2}=(-1)^s\phi^{-s},               \tag{7}
$$
so $0.38<u<\alpha<0.382$. For each $r=0,\ldots,D-1$ use the block
$$
  y_{r,i}=\left\{iu+\frac{r}{Dq}\right\},
  \qquad 0\le i<q.                        \tag{8}
$$
Sort the padded binary expansions of $r$ lexicographically from
the least significant bit. For $D=6$ this gives $0,4,2,1,5,3$.
Since $ip\bmod q$ runs through all residues, each point of the
$Dq$-grid occurs once and each cell $q$ times in period $P=Dq$.
The shifts control gaps by their size and count error by their order.

**Return gaps.** For an arc of frequency $x=w/D\in(0,1)$ take
$L=\max\{2,\lfloor C/x\rfloor\}$, where $C=H$ or, for
$D\ge3000$, $C=C_D$. It suffices to hit the arc in every
$L$-day window. We have $L+1\le2D$ and $x>C/(L+1)$.
For $F_i\le L<F_{i+1}$, $F_{i+3}\le5F_i<q$ gives $s\ge i+4$.
If $L\ne4$, the largest shifted spacing times $L+1$ is at most
$$
  1.90+\frac{2D}{q}\le1.908
  < H-5/3000\le C .
$$
Thus no empty spacing can contain the arc.

If $L=4$, then $w>DC/5\ge\lfloor D\alpha\rfloor$, so $x>\alpha$.
The unshifted indices have cyclic order $0,3,1,2$, with spacings
$$
  3u-1,\quad 1-2u,\quad u,\quad 1-2u.
$$
Shifts in $[0,1/q)$, with $q\ge500$, preserve the order and
keep the three smaller spacings below $\alpha$. The spacing
from 1 to 2 stays $u$ unless sample 2 starts a block. Then its
unshifted position is zero. Giving it the previous block's shift
keeps it in $[0,1/q)$, inside cell zero, and restores the spacing
$u<\alpha$ without changing the word.

**Window counts and access.** Fixing the first $a$ bits in the
chosen order gives one residue class modulo $2^a$ in $[0,D)$.
Let $B$ be its size. Scale the circle by $q$. In each unit
interval these blocks place the same $B$ offsets $r/D$, of which
$yD/2^a+O(1)=yB+O(1)$ lie in any subinterval of length $y$.
Only two partial units matter on a lifted arc, so the class has
bounded error. A prefix of blocks splits into $O(\log(2D))$
classes by taking the included siblings along one path in the
binary tree. Differences of prefixes give the same error bound
for consecutive blocks, even across periods by exactness.

Remove complete periods from a $t$-day window. Whole blocks require
$t\ge q$. The two possible end pieces have length at most
$\min(t,q)$, so Lemma 3 and $q<750D$ give (3). Integer division
gives each child's size. We can therefore locate a block by rank,
compute $p,q$ by addition and evaluate (8) in polynomial time in
$\log(2D)$. Proposition 2 proves part 1 of Theorem 1.

**Small denominators in part 2.** For $k=9,11,13,15$, consider a return gap
$b\ge3$. Part 1 gives $L=b-1<2D<F_{k+3}$.
If $L=4$, the four-day argument gives
$wb\le5\lfloor D\alpha\rfloor$. For $L=3$, (6) gives
$wb/D\le8/5+4/q<1.61$. Otherwise choose $F_i\le L<F_{i+1}$.
The shift span is strictly below $1/q$, so a missed arc satisfies
$w<D(F_{s-i+2}+1)/q$. Hence
$$
 wb\le\max_{\substack{3\le i\le k+2\\ i\ne4}}
 F_{i+1}\left\lfloor\frac{D(F_{s-i+2}+1)-1}{q}\right\rfloor .
$$
Setting $s=k+13$ gives these bounds on $wb$. The companion script checks all four rows.
$$
\begin{array}{rrrrrr}
k & D & q & L\notin\{3,4\} & L=4 & DC_k^* \\ \hline
9  & 68   & 17711  & 128  & 125  & 128\\
11 & 178  & 46368  & 336  & 335  & 336\\
13 & 466  & 121393 & 882  & 885  & 885\\
15 & 1220 & 317811 & 2310 & 2325 & 2325
\end{array}
$$
Taking the larger bound gives $wb\le DC_k^*$. For $k\ge17$
part 1 already gives $C_D$.

## 4. Why the period must grow

Let $D=2F_k$ for odd $k\ge9$. Take any word satisfying (2) at
$C=H$. We show that after a possible reflection, the word advances
$R=2F_{k-2}$ cells clockwise at each step, with at most one
exception in any $F_{k-6}$ consecutive steps. A step of $R$
preserves parity. Changing parity forces the long period.

Chung and Graham [4, Section 2.1] force Fibonacci order through a
lower bound on the product of spatial and temporal separation.
That product vanishes one period apart. Here we bound the largest
empty arc from above.

### 4.1. Short windows fix the direction

In any $L$ consecutive days, $L\ge2$, every spacing $\ell$ of the
distinct visited cells satisfies
$$
  \ell\le 1+\frac{DH}{L+1}.              \tag{9}
$$
The $\ell-1$ interior cells, if any, form a missed interval of
return gap at least $L+1>2$. Thus (2) bounds $(L+1)(\ell-1)$
by $DH$. A single distinct cell has spacing $D$.

Since $D\ge68$, (9) for two days puts each step in
$(D/3,2D/3)$. Three days give spacings below $D/2$.
Two successive steps summing to less than $D$ are spacings of
that triple, so both are below $D/2$. If the sum exceeds $D$,
reflection gives the reverse conclusion. Equality would leave only
two distinct points. Hence one global reflection puts all steps in
$(D/3,D/2)$.

In four days any two successive steps sum to less than $D$
and all three sum to more than $D$. The cyclic order is again
$0,3,1,2$. Every step occurs as the middle spacing of such a
window. By (9) it is at most $1+D\alpha$, hence at most $R$
by integrality and $D\alpha=R-2\phi^{-k}$ from (7).
Write the step on day $d$ as $R-a_d$. The deficits $a_d$
are nonnegative integers.

### 4.2. A bound on accumulated deficits

**Lemma 4.** For odd $3\le j\le k-6$, put $m=k-j$. The sum $A$
of the deficits on any $F_j$ consecutive steps satisfies
$$
  A\le 1+\frac{DH}{F_{j+3}}-2F_m
  <1+\frac{F_m}{25}.                    \tag{10}
$$

**Proof.** First check the numerical inequality. Set
$z=F_j/F_{j+1}\le2/3$ and $v=F_{m-1}/F_m\le5/8$, the latter
by $5F_m-8F_{m-1}=F_{m-6}$. Fibonacci addition gives
$$
  \frac{F_k}{F_{j+3}F_m}
      =\frac{1+zv}{2+z}\le\frac{17}{32},
       \qquad 2H\cdot\frac{17}{32}<2+\frac1{25}.
$$

We induct on $j$ in steps of two. Take $F_{j+3}$ consecutive days,
indexed from zero. Traverse their indices by adding $F_{j+1}$
modulo $F_{j+3}$. This is the cycle in Lemma 3 for even index
$j+3$. For a fixed Fibonacci step the long spacing after deleting
the last point is known [3, Lemma 8 of the preprint] [7, proof of Proposition 9
in the preprint]. We show that the order persists under the deficits
and compute the change in that spacing.

For each move let $B$ be the sum of deficits between its indices
in increasing time order. By (5), $F_hR\equiv(-1)^h2F_{k-h}\pmod D$,
giving these displacements modulo $D$.
$$
\begin{array}{ccc}
  \text{Time difference}&\text{Displacement}&\text{Number of moves}\\ \hline
   F_{j+1}  &2F_{m-1}-B&F_{j+2}\\
  -F_{j+2}  &2F_{m-2}+B&F_{j+1}
\end{array}
$$

Only the forward displacement needs a positivity check. For $j=3$
it is the sum of three steps minus $D$, positive by Section 4.1.
For $j\ge5$, cover $F_{j+1}$ steps by five possibly overlapping
blocks of $F_{j-2}$ steps, using $F_{h+3}\le5F_h$ for $h\ge2$.
By nonnegativity and the induction hypothesis,
$$
 B < 5+F_{m+2}/5\le 5+F_{m-1}\le 2F_{m-1},
$$
since $m\ge6$. The signed deficit terms telescope around the cycle,
being differences of prefix sums. The positive displacements sum to
$$
  2(F_{j+2}F_{m-1}+F_{j+1}F_{m-2})=2F_k=D .
$$
Thus every proper nonempty segment advances strictly between zero
and $D$. The points are distinct and the traversal gives their
circle order.

Delete the last day. Its predecessor and successor in circle order
are $F_{j+2}-1$ and $F_{j+1}-1$. The two spacings merge, with
constant terms summing to $2F_m$. The backward move adds the
deficit from $F_{j+1}-1$ to the last day. The forward move subtracts
the deficit from $F_{j+2}-1$ to that day. This leaves precisely
the deficit $A$ on the $F_j$ steps between the two neighbours.
Apply (9) to the remaining $F_{j+3}-1$ days. Translating the window
places these $F_j$ steps anywhere in the word, proving (10). $\square$

### 4.3. Closing the walk

At $m=6$, (10) gives $A<1+8/25<2$. Thus every $F_{k-6}$
steps lose at most one cell. Write $A_{\mathrm{tot}}$ for the total
deficit. Closure gives $D\mid PR-A_{\mathrm{tot}}$ and exactness
gives $D\mid P$, so $D\mid A_{\mathrm{tot}}$. Steps of $R$ alone
miss one parity, hence $A_{\mathrm{tot}}\ge D$. Summing over
the $P$ cyclic starts gives
$$
  D F_{k-6}\le F_{k-6}A_{\mathrm{tot}}\le P.
$$

The argument applies to every feasible $C\le H$. Since $F_{k-6}\ge2$,
some step equals $R$. As the middle spacing in four days it leaves
$R-1=\lfloor D\alpha\rfloor$ cells unvisited, forcing $DC\ge5(R-1)$.

Choose a step with positive deficit. Include it in the $F_{k-6}$
steps measured in Lemma 4 at $j=k-6$. The merged spacing is at
least $2F_6+1=17$, so 16 consecutive cells are missed for
$F_{k-3}-1$ days. Hence $DC\ge16F_{k-3}$. The difference
$5(R-1)-16F_{k-3}=2F_{k-8}-5$ is positive exactly for $k\ge13$
among these indices. This completes Theorem 1. $\square$

## 5. Counting error and individual rates

From any start in any word, replace each letter $a$ by $(a+1/2)/D$.
For an integer $T\ge1$ put $N=\min(T,D)$. By Schmidt [10, Theorem 1], for some $1\le t\le N$ and $[0,z)$
the count among the first $t$ points differs from $tz$ by at least
$c\log N$ for an absolute $c>0$. Rounding $z$ to the nearest multiple of $1/D$ with
ties down preserves membership and costs at most $t/(2D)\le1/2$.
On $U_{1,D}$ at rates $1/D$ this gives a prefix of labels, nonempty
and proper for large $N$, with error at least $c\log N-1/2$ for some
$t\le T$. Hence (3) has sharp order on this input when maximised over intervals
and lengths up to $T$ at any fixed start.

In the examples of Section 4, repeating any permutation gives each label a visit gap
of $D$ and a maximum omission gap of two. Does every feasible rational
rate vector on any matroid admit an exact schedule of period $O(D)$
satisfying (2) at $C=5/\phi^2$ for visits to individual labels of
fractional rate, with no constraints on omissions or groups?

**Availability.** The article, source files and script are at
<https://doi.org/10.5281/zenodo.25366188>.

**Use of AI tools.** ChatGPT and Codex were used to develop and review the mathematical
arguments, check the references, and prepare the manuscript and
the accompanying script.

**License.** © 2026 Fabian Fetik. This article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## References

1. Pascal Alessandri and Valérie Berthé.
   [Three distance theorems and combinatorics on words](https://doi.org/10.5169/seals-63900).
   *L’Enseignement Mathématique* **44** (1998), 103–132.
   [Section 4](https://www.theoremoftheday.org/Docs/3dAlessandriBerthe.pdf#page=13).
2. Stephen Arndt, Benjamin Moseley and Kirk Pruhs.
   [An efficient algorithm for matroid cups](https://arxiv.org/abs/2611.26602v1).
   arXiv:2611.26602v1 (2026).
3. Simon Breneis and Aicke Hinrichs.
   [Fibonacci lattices have minimal dispersion on the two-dimensional torus](https://doi.org/10.1515/9783110652581-006).
   In *Discrepancy Theory*, De Gruyter (2020), 117–132.
   [Preprint](https://arxiv.org/abs/1905.03856v1).
4. Fan Chung and Ron Graham.
   [On the discrepancy of circular sequences of reals](https://doi.org/10.1016/j.jnt.2015.12.009).
   *Journal of Number Theory* **164** (2016), 52–65.
   [Authors' copy](https://mathweb.ucsd.edu/~ronspubs/16_01_discrepancy.pdf).
5. Jan van den Heuvel and Stéphan Thomassé.
   [Cyclic orderings and cyclic arboricity of matroids](https://doi.org/10.1016/j.jctb.2011.08.004).
   *Journal of Combinatorial Theory, Series B* **102** (2012), 638–646.
   [Preprint](https://arxiv.org/html/0912.2929v3#S2).
6. Alon Itai and Zvi Rosberg.
   [A golden ratio control policy for a multiple-access channel](https://doi.org/10.1109/TAC.1984.1103619).
   *IEEE Transactions on Automatic Control* **29** (1984), 712–718.
7. Ralph Kritzinger and Jaspar Wiart.
   [Improved dispersion bounds for modified Fibonacci lattices](https://doi.org/10.1016/j.jco.2020.101522).
   *Journal of Complexity* **63** (2021), 101522.
   [Preprint](https://arxiv.org/abs/2007.02297v3).
8. Mirabel Mendoza-Cadena, Arturo Merino, Mads Anker Nielsen and Kevin Schewior.
   [Combinatorial perpetual scheduling: Existence and computation of low-height schedules](https://doi.org/10.4230/LIPIcs.ICALP.2026.142).
   *ICALP 2026*, LIPIcs **374** (2026), 142:1–142:23.
   [Expanded version](https://arxiv.org/html/2602.11826v2#S3).
9. Shivendra S. Panwar, Thomas K. Philips and Mon-Song Chen.
   [Golden ratio scheduling for flow control with low buffer requirements](https://doi.org/10.1109/26.141432).
   *IEEE Transactions on Communications* **40** (1992), 765–772.
   [Appendix](https://catt.nyu.edu/wp-content/themes/catt/publications/Golden%20Ratio%20Scheduling%20for%20Flow%20Control%20with%20Low%20Buffer%20Requirements.pdf#page=6).
10. Wolfgang M. Schmidt.
    [Irregularities of distribution, VII](https://doi.org/10.4064/aa-21-1-45-50).
    *Acta Arithmetica* **21** (1972), 45–50.
11. Yuanhongde Wang.
    [Linear-period schedules for matroid bamboo trimming](https://doi.org/10.5281/zenodo.25135860).
    Zenodo, version 1.0.0 (2026).
    [Author's text](https://raw.githubusercontent.com/zianyan233/matroid-bamboo-linear-period/v1.0.0/paper/main.tex).
12. Shan-Hung Wu and Chung-Min Chen.
    [Minimizing broadcast delay in location-based channel access protocols](https://www.cs.nthu.edu.tw/~shwu/pubs/shwu-icccn-11.pdf).
    *ICCCN 2011*, 1–6.
