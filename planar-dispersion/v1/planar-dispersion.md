# Planar dispersion and sections of the golden lattice

Fabian Fetik

1 January 2027

**Abstract.** The dispersion of a finite point set in the unit square
is the area of its largest empty axis-parallel rectangle. Let
\(D_n\) be the minimum dispersion of \(n\) points.
Huang proved that \(nD_n\) tends to
\(C=1+2/\sqrt5\). We show that \(C-nD_n\) has order \((\log n)/n\).
More precisely, if \(\phi\) is the golden ratio, then
\((C/D_n-n)/\log_\phi n\) has limit superior \(1/5\).
For every \(n\), a suitably chosen rectangular section of the golden
lattice, rescaled to the unit square, comes within \(O(n^{-2})\)
of the minimum dispersion. We count horizontal intervals by sweeping
up and down from the points. For near-optimal sets we compare the
point count in every subrectangle with that of a single affine
golden lattice. We use this comparison to estimate how many
permutations of vertical ranks can occur when the points are
read from left to right.

## 1. Introduction

Draw vertical lines through \(n\) points of the unit square. One of
the strips between consecutive lines, including the sides of the
square, has area at least \(1/(n+1)\). How much more empty area can
we guarantee if the rectangle is allowed to stop short of the top
and bottom?

For a finite set \(P\subset[0,1]^2\) let its *dispersion* \(D(P)\)
be the largest area of an axis-parallel rectangle in the square whose open interior
misses \(P\). Put \(D_n=\min_{|P|=n}D(P)\). Throughout the paper
rectangles are axis-parallel. Points on the sides of an empty
rectangle are allowed. The minimum exists. Moving the points by
at most \(\eta\) in each coordinate changes dispersion by at most
\(4\eta\), by shrinking rectangles on each side. Minimize over the
compact space of labelled tuples and replace repeated points by new
ones if necessary.

Write
\[
  \phi=(1+\sqrt5)/2,\qquad r=\phi^{-1},\qquad
  C=\phi^3/\sqrt5=1+2/\sqrt5 .
\]
Kritzinger and Wiart [KW, Theorem 4] constructed modified Fibonacci
lattices with dispersion \(\phi^{3-m}\) at \(n=F_m\), \(m\ge5\).
Here \(F_0=0,F_1=1,F_{m+1}=F_m+F_{m-1}\). Shrinking the rectangles
slightly gives the same supremum with their side convention.
Since \(F_m\phi^{3-m}\to C\), this gives \(\liminf nD_n\le C\).
They conjectured equality [KW, §5]. As Bukh and Chao [BC, §1]
observed, the slab argument of Dumitrescu and Jiang [DJ, Lemma 1]
gives the existence of the limit. Bukh and Chao obtained the
lower bound \(1.50476\) for it [BC, Theorem 3].

Huang [H, Theorem 1.1] proved the conjecture. He also showed that
for every \(n\) one can cut exactly \(n\) points out of the golden
lattice with an open square. Any sequence of such squares gives
the same limit after rescaling. For \(n\ge2\) his bounds are
\[
             \frac{C}{n+1}\le C-nD_n\le\frac{14}{\log n}.
\]
The left inequality was already known [H, Corollary 1.4 and the
discussion following it]. Huang left the order of the difference
open [H, p. 4].

To measure the difference, enlarge an optimal square until its largest
empty rectangle has area \(C\). The square now has area \(C/D_n\).
The limit suggests one unit of area per point. How much extra
area do we gain at the boundary?

**Theorem 1.** Put \(h_n=C/D_n-n\) and \(T_n=\log_\phi n\). Then
\[
 \lim_{n\to\infty} nD_n=C,\qquad
 \frac{T_n}{10}-O(1)\le h_n\le \frac{T_n}{5}+O(1),\qquad
 \limsup_{n\to\infty}\frac{h_n}{T_n}=\frac15 .
\]
In particular \(C/n-D_n=\Theta(\log n/n^2)\).

Since \(C-nD_n=Ch_n/(n+h_n)\), the difference in Huang's question
has order \((\log n)/n\). Along a sequence of sizes we can make
two boundary contributions reinforce each other. This gives
the coefficient \(1/5\). At a prescribed size, averaging gives
half this coefficient. We do not know the exact limit inferior
of \(h_n/T_n\).

How much of the extra area \(h_n\) can we obtain just by choosing
where and how to cut the lattice? We allow the cutting rectangle
to have any aspect ratio.

In raw coordinates take
\[
       \Gamma=\{(i+\phi j,i-rj): i,j\in\mathbb Z\}.
\]
An *affine golden lattice* is a translate of a diagonal image of
\(\Gamma\) of covolume one, allowing axis reflections. A *section*
consists of the sites belonging to a specified rectangle, with
its indicated side convention. Let \(A_n\) be the supremum
of the areas of **open** rectangles with at most \(n\) sites. A
diagonal rescaling takes each rectangle to a square and preserves the
ratio of empty area to total area. The choice of affine golden
lattice therefore has no effect on \(A_n\).

**Theorem 2.** Uniformly in \(n\ge1\),
\[
                       0\le C/D_n-A_n=O(1).
\]
In particular the best sections give dispersion within \(O(n^{-2})\)
of \(D_n\).

Even at Fibonacci sizes the choice of section matters. For the
modified Fibonacci lattice of [KW] the gain in our units is
\(C/\phi^{3-m}-F_m=(-r)^m/\sqrt5\). Theorem 1 gives a logarithmic
gain at these same sizes. Theorem 2 locates it within the family of
sections, with bounded error.

### 1.1. From values to point sets

Call a closed rectangle of area \(A\) a *board*. Impose the condition
that every empty rectangle on it has area at most \(C\). We call
this the area bound. The proof of Theorem 2 identifies one lattice
throughout this board. Once the lattice has been chosen we may cut out any
smaller rectangle and compare the two counts there. The estimate
is asymmetric. Suppose the board has a large excess of points over lattice sites.
The excess in one window can be larger still, by an amount
logarithmic in the total excess. A shortfall can be at most
logarithmic. Section 9.2 shows that the same point set can
require both logarithmic terms.

**Theorem 3.** Fix \(H\ge0\). Suppose the board contains
\(n\le A+H\log A\) points satisfying the area bound, with \(A\)
sufficiently large. There is an affine golden lattice \(G\) whose
**closed** count \(N\) on the board satisfies \(N\le n+O_H(1)\).
Put \(E=1+(n-N)_+\). For every subrectangle \(B\), with any choice
of open or closed sides,
\[
 -O_H(\log(2+E))\le \#(P\cap B)-\#(G\cap B)
                   \le n-N+O_H(\log(2+E)).
\]
For \(A\ge A_n-b\) with \(b\ge0\) fixed, both errors and \(E\)
are bounded in terms of \(b\).

Counting points forgets their names. A different test is to sort
them by their first coordinates and read the ranks of their second
coordinates, allowing all choices at ties. This gives a permutation.
For a family \(\mathcal C\), let \(\Pi(\mathcal C)\) be the union
of the permutations so obtained from its members. We compare two
families of \(n\)-point sets in the square,
\[
 \mathcal C_n=\{P: |P|=n,\ C/D(P)\ge n\},\qquad
 \mathcal C_{n,b}=\{P\in\mathcal C_n:C/D(P)\ge A_n-b\}.
\]
The first allows all sets that cover an area of at least \(n\) after
rescaling to the area bound. In the second,
at most \(b\) units of area may be lost relative to the best section.

**Theorem 4.** For every fixed \(b>0\), as \(n\to\infty\),
\[
 \log|\Pi(\mathcal C_n)|=\Theta(\sqrt{n\log n}),\qquad
 \log|\Pi(\mathcal C_{n,b})|=\Theta_b(\sqrt n).
\]

The same proof describes the transition between the two regimes.
For \(1\le b\le c\log n\), with \(c>0\) sufficiently small,
\(\log|\Pi(\mathcal C_{n,b})|\asymp\sqrt{nb}\) uniformly.
The appendix examines how much the distances can vary within a
single order.

### 1.2. How the results fit together

The constant comes from a balance attached to a gap. As we sweep
up from a point the gap containing its horizontal coordinate shrinks.
Sweep down from each arriving point as well. A single rectangle
now accounts for two decreases of the balance. In Sections 2 and 3
we find the balance by requiring equality on the golden lattice.
Summing the decreases gives another proof of Huang's limit.
We need the individual decreases to estimate the error near the sides.

Discarding a strip of fixed width along each side costs an area
of order \(\sqrt n\) in the enlarged square. In Sections 4 and 5
we count on rectangles whose widths and heights adapt to the distances
from the sides. The loss drops to \(O(\log n)\). A count on the
lattice gives a saving of this order at every size. This answers
Huang's question by the end of Section 5.4.

For a bounded error we must account for the last point in each
of logarithmically many thin strips. Sections 6 and 7 identify a
single lattice from local data. Section 8 uses the area bound once
more, now to force a partner at the edge from three known contacts
farther in. The resulting comparison in Theorem 2 transfers the
sharp upper coefficient \(1/5\) from lattice sections to arbitrary
point sets, completing Theorem 1.

Section 9 transports the lattice into any smaller rectangle.
The regions exchanged in this comparison have equal area, so
only their lattice discrepancies enter Theorem 3.

How much freedom do these counts leave? A point close to the
bottom can pass a neighbor in horizontal order at very little
cost in empty area. Section 10 makes the choices independent.
In the other direction, a horizontal displacement shared by
nearby points has little effect on their order. Section 11
subtracts this common motion and bounds the remaining errors,
giving each point a weight equal to its distance from the nearer
horizontal side. The same thin strips that give the most choices
in the example have the smallest weights in the bound.

We use \(\ll\) for an inequality up to a constant and \(\asymp\)
for two such inequalities in opposite directions. We use the
supremum norm for distances unless stated otherwise. The positive
and negative parts of \(u\) are \(u_+=\max(u,0)\) and
\(u_-=\max(-u,0)\).

## 2. Why the golden ratio appears

Put \(a=r^2\) and \(d=r^3\). A *full box* is an empty rectangle with a point
in the relative interior of each of its four sides. We call these
points its supports. In a lattice with distinct projections on both
axes, moving from one full rectangle to the next has a particularly
simple description. We use the basis and the neighboring rectangles
of Lachmann and Wiart [LW, Lemma 2.5 and equations (1) to (4)].
Their Theorem 5.1 concerns the dispersion of the entire lattice.
We will need the shape of the equality case.

### 2.1. Three rectangles with a common bottom support

Consider a translated plane lattice of covolume \(m\) with distinct
coordinates on both axes. Fix a full box. Among the full boxes with its bottom support
take its predecessor and successor in order of increasing height. For
every such triple, with the middle box scaled to a unit square and
reflected horizontally to put its top site right of its bottom site,
\[
 \frac{\max(A_-,A_0,A_+)}m
 \ \ge\ C+c(|x-a|+|q-r|),                                      \tag{1}
\]
where \(x\) is the abscissa of its bottom site, \(q\) the ordinate of its left
site, \(c\) an absolute positive constant, and \(r=1/\phi,\ a=r^2,\ d=r^3,\ C=1+2/\sqrt5\).
The three areas are measured before scaling.

In coordinates relative to the bottom, let \(b\) and \(v\) be the left and
right sites. Reflection about the midpoint of the bottom and top sites
preserves the lattice and the box. Indeed it preserves the two opposite
sites as a pair, and the strip between their heights has just one
maximal empty horizontal gap containing their abscissae. Thus the top
is \(b+v\). The only lattice site in the half-open parallelogram
spanned by \(b\) and \(v\) is its origin. Indeed, relative to the
bottom site, the open box is \((-x,1-x)\times(0,1)\). Every
\(\alpha b+\beta v\) with \(0\le\alpha,\beta<1\) and
\(\alpha+\beta>0\) lies strictly inside these bounds. Thus the
two vectors form a basis. In these coordinates,
\[
 b=(-x,q),\qquad v=(1-x,1-q),\qquad
 0<x<1/2,\qquad D=m/A_0=x+(1-2x)q.
\]
To go up, bring the right side to the top site and extend upwards until
the next hit. This replaces \(v\) by \(b+v\). The opposite move when
\(q>1/2\) brings the top to \(b\) and extends to the left, replacing \(b\) by
\(b-v\). Each step skips no box since the horizontal gap can only
change at a hit. Hits exist in both directions in every open strip,
by density of the irrational projection and discreteness (take arbitrarily
small projected differences and choose the sign on the other axis).
Thus
\[
 f=A_+/A_0=(1-x)(1+q),\qquad
 g=A_-/A_0=q(2-x)\quad(q>1/2).
\]

*How to guess the optimizer.* Suppose first that every full box has area below \(2m\). Then \(D>1/2\) forces \(q>1/2\).
In the successor before reflection, the bottom abscissa and left
height fractions are \(x/(1-x)\) and \(q/(1+q)<1/2\). The formula
\(D-1/2=(1-2x)(q-1/2)\), valid also before orientation, now forces
the bottom fraction to exceed \(1/2\). The direction must alternate
at every step. After reflection, the new fractions \(x',q'\) satisfy
\[
 x=\frac{1-x'}{2-x'},\qquad q'=\frac1{1+q}.
\]
The two maps contract on \([0,1/2]\) and \([1/2,1]\), respectively,
with Lipschitz constant \(4/9\). Their fixed points are \(a\) and \(r\).
Thus \(N\) steps available above and below a box, all below \(2m\),
already give \(|x-a|+|q-r|\le(4/9)^N\). A doubly infinite chain forces
the golden shape.

*Proof of (1).* Return to just three boxes. For fixed \(x\)
we maximize the reciprocal of the largest normalized area by
varying \(q\).

If \(q\le1/2\) then \(1/D\ge2\). If \(x\le1/3\), \(f/D\) decreases
weakly in \(q\) to 2. In the remaining range both \(f/D\) and \(g/D\)
increase in \(q\) while \(1/D\) decreases. Their maximum together with
\(1/D\) is least at the first contact with \(1/D\), namely
\[
 q_*(x)=\min\left(\frac{x}{1-x},\frac1{2-x}\right).
\]
There the reciprocal of the maximum is
\[
 D_*(x)=
 \begin{cases}
 x(2-3x)/(1-x)&x\le a,\\
 (1-x^2)/(2-x)&x\ge a .
 \end{cases}
\]
The crossing equation is \(x^2-3x+1=0\). The signs of the derivatives
are those of \(2-6x+3x^2>0\) on the first piece and
\(1-4x+x^2<0\) on the second. Thus the unique peak has
\(x=a,\ q_*=r,\ D_*=a^2+r^2=1/C\). Both one-sided derivatives
are bounded away from zero. Near \(a\) the \(q\) derivatives of \(1/D\)
and of both increasing ratios are also bounded away from zero,
uniformly for \(1/2\le q\le1\). This gives a linear loss in
\(|x-a|+|q-q_*(x)|\) there. Away from \(a\) there is a fixed loss,
which proves (1) by Lipschitz continuity of \(q_*\). \(\square\)

In particular three areas at most \((C+\epsilon)m\) force
\(b=(-a,r)+O(\epsilon)\), \(v=(r,a)+O(\epsilon)\) in middle-box
units. The three areas all equal \(Cm\) at the optimum. The local
hypothesis makes sense without a global dispersion bound. A version
using just three **equal** areas needs no numerical \(C\). At the first
box in increasing order write \(x,\,q\) as above. Then \(f=1\) gives
\(q=x/(1-x)>x\). In the next box the bottom fraction before reflection
is \(q\) and the left height fraction is \(q/(1+q)=x\). If \(q<1/2\)
the top remains on the right, contradicting the same strict inequality
in that box. Equality \(q=1/2\) would give tied ordinates. After reflection
the fractions are \(1-q,1-x\), so \(1-x=(1-q)/q\). This again gives
\(x=a,\ q=r\). For stability (1) uses covolume normalization. Nearly
equal ratios alone can approach 1 for \(x=q\downarrow0\) and the next
step, with the normalized areas unbounded. For irrational \(x\) in this
example take the displayed \(b\) and \(v\) as generators. The unit box is
full since an interior site \(ib+jv\) would have coordinate sum
\(2j(1-x)\in(-x,2-x)\), allowing only \(j=0,1\). For \(j=0\) the
bottom and left inequalities require \(0<i<1\), and for \(j=1\)
the right and top inequalities do the same.

### 2.2. The lattice and its sections

Returning to the optimum, the basis with \(x=a, q=r\) generates
\(\Lambda=\operatorname{diag}(1,-d)\Gamma\), where
\(\Gamma=\{(i+\phi j,i-rj):i,j\in\mathbb Z\}\). Indeed use the
unimodular index pair \((-2,1),(-1,1)\). The successor reflected and
rescaled has exactly the same shape. In raw coordinates the automorphism
\((u,v)\mapsto(\phi u,-rv)\) sends \((i,j)\) to \((j,i+j)\).
A suitable power puts any open vertical strip width in \((\phi,\phi^2]\).
The strip contains an integral diagonal site. From each site in the strip
either \((1,1)\) or \((-r,\phi)\) stays inside as a step, and the
negatives work downwards, because \(1+r=\phi\). So every empty box
has area at most \(\phi^3\) in these coordinates, or \(C\) times covolume.
Every full box has exactly the optimal shape by (1).

Translate a board of area \(n\) uniformly over a fundamental cell
of the normalized lattice. Its mean count is \(n\). Some position
therefore has at most \(n\) sites. Conversely, rescale any open
section with at most \(n\) sites to the unit square, adding points
if needed. The empty-area bound gives
\[
                         n\le A_n\le C/D_n .
\]
![On the left, the four supports in unit box coordinates, labelled relative to the bottom site. On the right, translating a fixed window loses two sites and gains one. The dashed window contains 17 sites and the shaded window contains 16.](figures/section.svg)

For example, in the coordinates of the unit box before moving
the origin to the bottom site, the two windows in Figure 1 have
common vertical interval \((-.75,1.97)\). The horizontal interval
moves from \((-.86,2.46)\) to \((-.54,2.78)\).

A rectangle touching the edge of the section has its open interior
inside the section, which explains our choice of side convention.

For arbitrary point sets we can still use the golden lattice as a
model, but the symmetry and covolume calculation in (1) are no longer
available. Even three consecutive full boxes of equal area need
not have the golden shape. Take three nested horizontal intervals
\((-1,1),(-1,1/2),(-1,1/4)\) at the same bottom height zero.
Use bottom site \((0,0)\), left site \((-1,1/4)\), right site
\((1,1/3)\), and successive tops \((1/2,1/2),(1/4,2/3),(1/8,4/5)\).
All three are consecutive full boxes of area one. This finite example
tests only the equal-area implication, without any further bound on
the enclosing board.

## 3. Counting intervals between two sweeps

Huang [H, §§2–4] counts pairs of horizontal neighbors in a moving
strip and integrates over strip heights. Here we start a sweep at
each point in both vertical directions. A pair that meets in one
sweep meets again in the reverse sweep. Give each point the
same initial balance. Each pair pays for the intervals that meet
these two points first when translated up and down. Section 4
uses the balance left at each point.

### 3.1. How a pair is counted

First suppose all points are interior and have distinct coordinates
on each axis. Sweep up from a point \(p\), initially across the
full width of the board. Whenever the sweep reaches a point inside the current
horizontal gap, split the gap there and keep the part containing
the abscissa of \(p\). Pair \(p\) with the point that caused the
split. The same intervening points determine the gap on sweeping
down from the other point, so we count the pair just once.

Orient the horizontal axis from the lower to the upper point, with
sign \(\varepsilon\). In this order their abscissae divide the common
gap of width \(w\) into lengths \(X=wx,Z=wz,Y=wy\), where \(z=1-x-y\).
The two sweeps in Figure 2 leave widths \(U=w-Y,\ V=w-X\). With \(t\) the vertical
distance, the open gap rectangle is empty. Put
\[
 \beta=wt/C\le1,\quad \delta=1-\beta,\quad
 s=x+y,\quad e=(s-2a)^2+(x-y)^2.
\]
We call \(x=y=a,\ \beta=1\) ideal. Its two successor fractions are
\(a/r=r=1-a\).

Call the pair \(Q\). To decide how much of the balance to spend
on it, count all intervals that meet the two points first when
translated down and up, respectively.

Consider a horizontal interval on a cut at any height. Take the nearest
point below and above the cut with abscissa in the interval. Up to null
sets, if both exist, this gives a sweep pair. Conversely the cut may
be anywhere between the pair heights and the interval anywhere inside
the gap covering both abscissae. Write \(p_-\) for the lower point and \(p_+\) for
the upper point and \(p_*=(p_-+p_+)/2\). Write \(w\alpha\) and \(w\gamma\) for the
parts of the interval beyond the two points and let \(\lambda t\)
be the height of the cut relative to their midpoint. For length \(l\) and
cut midpoint \(v\) this gives
\[
 l=w(z+\alpha+\gamma),\qquad
 v=p_*+(\varepsilon w(\gamma-\alpha)/2,\lambda t),
 \qquad 0\le\alpha\le x,\quad 0\le\gamma\le y,\quad |\lambda|\le1/2.
\]
The Jacobian for length and midpoint is \(w^2t\). Hence for convex \(F\),
writing \(\Delta F=F(w)-F(U)-F(V)+F(Z)\), the measure
\[
 d\mu=wF''(l)\,d\alpha\,d\gamma\,d\lambda
 \quad\text{has mass}\quad \pi_Q=\Delta F/w
\]
by integration twice for the functions used below, which have locally
absolutely continuous derivatives. The pair contributes \(wt\,d\mu\) to the integral
with density \(F''(l)\) over intervals and heights.

![Two sweeps across one gap. The lower point retains the width \(U\) after meeting the upper point. Reversing the sweep leaves width \(V\). The cut may extend independently to the left and right of the two projections.](figures/sweeps.svg)

### 3.2. The balance forced by a golden split

For a nonnegative length density \(F''\) of mass \(M\), multiply
the integral by \(2/C\). The weight of the pair becomes
\(2\beta\pi_Q\), at most \(2\pi_Q\). Seek a symmetric function
\(\mathcal B\) of the two lengths beside a starting point, called
the anchor. The decreases in the two sweeps are
\[
 B_1=\mathcal B(X,Y+Z)-\mathcal B(X,Z),\quad
 B_2=\mathcal B(Y,X+Z)-\mathcal B(Y,Z).
\]
Each sweep telescopes. Since the integral per unit area away from
the sides is \(2M/C\), a range of \(M/C\) for the balance will
suffice for a count of one point per unit area. We require
\(B_1,B_2\ge0\) and \(B_1+B_2\ge2\pi_Q\).

The comparison we seek is therefore
\[
  \underbrace{\frac{2M}{C}}_{\text{per unit area}}
        \ \times\ \text{interior area}
  \ \le\ \sum_Q2\beta\pi_Q
  \ \le\ \sum_Q(B_1+B_2)
  \ \le\ \underbrace{\frac{2M}{C}}_{\text{per point}}\ n .
\]
The first inequality will follow by integrating over cuts far
enough from the sides. We now construct the balance for the last
two inequalities.

At the golden box \(X=Y=aw,\ U=V=rw,\ Z=dw\). Each successor has
the same two fractions in reverse order. Thus for
\(q_0(t)=\mathcal B(at,rt),\ Su(t)=u(rt),\ J(t)=F(t)/t\),
\[
 (1-S)q_0\ge(1-2rS+dS^3)J=(1-S)(1-dS-dS^2)J.
\]
Normalize \(F\) and the balance to vanish for small widths, and take \(F\)
affine for large widths. Summing along the entire geometric chain
through any \(t\) forces range at least \((1-2d)M=M/C\), since the right
side telescopes from zero to this value. At the target each inequality
is exact. This explains the coefficient even independently of the
determinant calculation.

One choice simplifies the off-diagonal comparison. Require the
**difference** of the two payments to depend only on the two remaining
widths \(U,V\). At \(Z=0\) it must be \(p(V)-p(U)\), where
\(p(i)=\mathcal B(i,0)\). Subtract \(p(i+j)\) from \(\mathcal B(i,j)\),
leaving a function \(R\) with identical payments,
\[
 R(X,Y+Z)-R(X,Z)=R(Y,X+Z)-R(Y,Z).
\]
For continuously differentiable data, differentiation at \(Y=0\)
gives \(\partial_2R(X,Z)=h'(X+Z)-h'(Z)\) with
\(h'(t)=\partial_1R(0,t)\). Taking \(h(0)=0\), we have exactly
\[
 \mathcal B(i,j)=p(i+j)+h(i+j)-h(i)-h(j),\qquad
 B_1=p(w)-p(U)+\Delta h,\quad B_2=p(w)-p(V)+\Delta h .
\]
Conversely these formulas have the required difference. For the
function constructed below, \(h'\) is locally absolutely continuous,
so \(\Delta h\) is the integral of \(h''\) over the same rectangle
used for \(\Delta F\).
This restriction on the difference is a choice in the construction.

Put \(T=B_1+B_2-2\pi_Q\). Equality and the zero first variation of \(T\) at
the interior golden split give respectively
\[
 p(t)+h(t)-h(rt)-h(at)=(1-dS-dS^2)J(t),\qquad
 h'(t)+p'(t)/2=h'(at)+r[F'(t)-F'(at)]/t.                         \tag{2}
\]
For the latter vary \(U\) at fixed \(w,V\) and set \(t=rw\).
Requiring the two payments to be identical everywhere would force
\(p=0\). If \(F\) first starts at 1, (2) would then give \(h=J\) and
\(h'=rF'/t\) up to \(\phi\), hence \(atF'=F\) with zero initial
value. This precludes any start at 1.

### 3.3. Finding the kernel

There is freedom left in (2). We can fix it by asking to see as
short a range of interval lengths as possible. We spell out the
assumptions on the balance because the minimizing range depends
on them. Only the construction is needed for the limit. To check
it directly, start with the formula for \(k\) under *Recovering
the three functions* below and use the derivative table.

Assume \(F,p,h\) continuously differentiable and zero through 1,
\(F\) convex with curvature starting at 1 and ending at \(L\),
and \(h'\) eventually constant.
A linear tail for \(h\) makes the
\(h\) contribution constant once both gap lengths are large. We want
the shortest interval of active cut lengths in this class.

Set \(A=(1-S)(1+\phi S)\). Define \(k\) recursively from smaller widths by
\(Ak=F/t^2,\ k=0\) through 1. Differentiating the first equation of
(2) and eliminating \(p'\) gives
\[
 Ah'=2r(1-aS^2)(F'/t)-(1-drS-daS^2)J',
 \qquad h'=dJ'+2r(1-aS^2)k .                                  \tag{3}
\]
Indeed \(F'/t=J'+Ak\) and the coefficient of \(J'\) on the right
is \(dA\). All steps reverse by the zero initial data.

*Finding the end of the active range.* Both \(Ak\) and \((1-aS^2)k\) are eventually polynomials of degree at
most two in \(1/t\), by affinity of \(F\) and (3). The operator polynomials
are coprime, having roots \(1,-r\) and \(\pm\phi\) respectively.
Bézout's identity therefore makes \(k\) itself such a polynomial on
the tail. This polynomial solves \(Ak=F/t^2\) everywhere above \(L\)
as a polynomial identity there. Subtract it from \(k\). The difference
vanishes on a tail and satisfies
\(u(t)+r u(rt)-\phi u(at)=0\) for \(t>L\). Hence if it is zero above
\(H\) it is zero above \(\max(rH,aL)\), by solving for \(u(at)\).
It follows that \(k\) agrees with the polynomial above \(aL\).

The polynomial is nonzero since \(F'(\infty)>0\). Thus \(L\ge\phi^2\).

*Recovering the three functions.* At equality the value and derivative at 1 force, up to scale,
\[
 k(t)=\tfrac12(1-1/t)_+^2 .
\]
The sign follows from \(k=F/t^2\) on the first row. Conversely use
this \(k\), then \(F=t^2Ak\), then (3) and the second equation of (2)
to define \(h\) and \(p\). The first equation follows by reversing the
calculation. In particular
\[
 F''={\bf1}_{t>1}+r{\bf1}_{t>\phi}-\phi{\bf1}_{t>\phi^2}.
\]
For the sign proof we record the resulting derivatives, with \(b=1/t\).
They follow by substitution using \(t^2J'=\int_0^t z F''(z)\,dz\).
\[
\begin{array}{c|ccc}
 t&F'&h'&p'\\ \hline
 {[1,\phi]}&t-1&2r-1/2-2rb+b^2/2&(1-b)(b-d)\\
 {[\phi,\phi^2]}&\phi t-2&\phi/2-2rb+rb^2/2&a-rb^2\\
 {[\phi^2,\phi^3]}&\sqrt5&a&d-4rb+\phi^4b^2\\
 {[\phi^3,\phi^4]}&\sqrt5&a&\phi^3(b-a^2)^2\\
 {[\phi^4,\infty)}&\sqrt5&a&0
\end{array}
\]
Here \(M=\sqrt5\). The nonnegative \(p'\) decreases weakly from \(\phi^2\) onwards,
and \(h\) is convex. Thus both payments are nonnegative and the balance
is nondecreasing in each length. Its maximum follows by letting both
lengths increase along the golden ray in (2). We have reached the
budget \(M/C\), subject only to checking \(T\ge0\).

### 3.4. The inequality for arbitrary gaps

**Lemma 5.** The balance in Section 3.3 satisfies \(T\ge0\)
whenever \(x,y\ge0,\ x+y\le1\). At \(x=y=a\) the two decreases
both equal \(\pi_Q\). At \(w=\phi^3\), equality in \(T\ge0\)
requires either \(x=y=0\) or \(x=y=a\).

**Proof.** Subtract the first equation of (2) at \(w\) and \(rw\)
to get equality on the golden ray. For the inequality we first show
that a counterexample would give one with \(U=V\). Then, instead
of varying both successor widths, we keep their common value fixed.
This makes the terms at that width affine after multiplication by
the parent width.

*Reduction to equal widths.* Fix \(w\). With \(H(t)=F(t)/w-h(t)\), \(G=H-p/2\),
\[
 T/2=p(w)-H(w)+G(U)+G(V)-H(Z),\qquad Z=U+V-w .
\]
The feasible region is \(0\le U,V\le w,\ U+V\ge w\).
In particular \(0\le Z\le\min(U,V)\).
Through \(\phi^2\), (2) gives \(G'=F'(t)(1/w-r/t)\).
Afterwards \(G'=\sqrt5/w-a-p'/2\) is nondecreasing. For \(w\le\phi^3\)
the minimum of \(G\) is at \(rw\) and \(G\) is convex nondecreasing to its right.

For \(Z\le dw\) compare with \(U=V=rw\), since
\(H(Z)=H(dw)=0\) in this range. Otherwise let
\(m=(U+V)/2>rw\). Put \(U'=\max(U,rw)\) and similarly \(V'\).
Then
\[
 G(U)+G(V)\ge G(U')+G(V')\ge2G((U'+V')/2)\ge2G(m).
\]
This compares just the two \(G\) terms. The final pair \(m,m\)
has the original \(Z\).

For \(w\ge\phi^3\), \(G'\) decreases weakly up to some
\(t_0\le\phi^2\) and increases weakly thereafter. Indeed on the
first two active rows \(G''\) is \(1/w-r/t^2,\phi/w-2r/t^2\)
respectively. Both expressions increase on their rows and
are nonpositive at \(\phi\).

Here we allow \(Z\) to change. Raise \(U<t_0\) to \(t_0\)
at fixed \(V\). Along this segment \(Z\le U\le t_0\), so
\[
 \partial_U(T/2)=G'(U)-H'(Z)
      \le G'(Z)-H'(Z)=-p'(Z)/2\le0 .
\]
Do the same for \(V\). Averaging the resulting arguments
preserves their new \(Z\) and decreases the sum of the \(G\)
terms weakly by convexity. Thus a diagonal proof suffices.

*The diagonal inequality.* On the diagonal fix \(u=U=V\), put \(v=Z,\ w=2u-v\), and take
\(D(v)=wT/2\) on \([0,u]\). This choice makes the successor terms
affine in \(v\). We have
\[
 D(u)=D(au)=D'(au)=0,\qquad
 D''=W(w)+wh''(v)-2h'(v)-F''(v),\quad W=(t(p+h))''-F'' .
\]
The derivative vanishes because \(T\) is zero along the golden ray and
stationary at fixed \(w\) there. For \(E=t\partial_t\), the first equality
in (2) now gives
\[
 \begin{aligned}
 W&=(rS+aS^2)(E+2)(h'-dJ')\\
  &=2r(rS+aS^2)(1-aS^2)(1-1/t)_+ \\
  &=2r\big[(r-b)_+-(d-b)_++(a-b)_+-(a^2-b)_+\big].
 \end{aligned}
\]
Indeed \((E+2)k=(1-1/t)_+\). Each paired difference rises to a
constant, so \(W\) increases weakly from zero to \(2a\).

On the first active row \(h''=2r/t^2-1/t^3\) rises to its peak at
\(\theta=3/(4r)\) and then falls, with \(d\le h''\le32d/27\).
On the next row \(th''/F''=a(2/t-1/t^2)\ge d\).
Thus for \(v\le au\), \(w\ge v/d\) gives \(wh''(v)\ge F''(v)\).
Also \(W(w)\ge2h'(v)\), using \(W(\phi^3)>2h'(\phi)\)
and \(W(\phi^4)=2a\) when \(v\) enters the two active rows. Hence
\(D''\ge0\) up to \(au\).

Past \(au\), the sign of \(D'\) can change only from positive to
negative, ignoring zeros. Indeed \(D''\ge0\) below 1 and \(D''\le0\)
above \(\phi^2\). From \(\theta\) to \(\phi^2\), \(D''\) decreases
on each row, and its jump at \(\phi\) is \(wda-r\le0\), since
\(dw\le v\). To see why the rising part of \(h''\) does no harm,
take \(1\le v\le\theta\), set \(x=v-1,\ y=(au-1)_+,\ \Delta=v-au\).
Integrate from \(au\), using \(d\le h''\le1/2\) on the first row,
\(W(2u-t)\ge W(w)\) for \(t\le v\), and \(dw=v-2r\Delta\).
Then
\[
 D'\ge\Delta W(w)+(dw-1)(x-y)-(x^2-y^2)/2
     \ge\Delta[W(w)-2rx].
\]
Here we used \(2h'(t)\le t-1\) on that row.
Thus \(D'\ge0\) while \(W(w)\ge2r(\theta-1)=W(4r)\).
Once \(w\le4r\) on this row, \(D''\le W(4r)+128rd/27-1<0\).
Since \(w\) decreases, this proves the assertion. With both endpoint
zeros on \([au,u]\) we get \(D\ge0\).

*Equality cases.* At \(w=\phi^3\) the corresponding \(u\) satisfies
\(\phi^3/2\le u\le\phi^3\), hence \(1/2<au\le\phi\).
When \(au<\phi\), \(D''\) is strictly positive on both sides
near \(au\) by the strict \(W\) bound on the first row and
\(W(\phi u)>0\) below it. Also \(D'(u)=-up'(u)<0\).
Thus only \(v=au,u\) give zero on this slice, including the case
\(au=\phi\) which already has \(v=u\). At \(w=\phi^3\),
\(G\) has a unique minimum at \(rw\) and is strictly convex on
\([rw,w]\). The off-diagonal reduction gives only the golden split and
\(X=Y=0\) as zeros. \(\square\)

### 3.5. The limit

Put the board in the form of a square of side \(L\) by a diagonal
change of determinant one. At distance at least a fixed \(K\)
from every side, all intervals in the support of \(F''\) fit and
both anchors exist. Indeed the lengths are in \([1,\phi^2]\), so
an absent anchor would leave an empty rectangle of area greater
than \(C\) for \(K>C+\phi^2\). For \(L>2K\), integration over
these midpoints and summation of the decreases give
\[
 \frac{2M}{C}(L-2K)^2
 \le\sum_Q2\beta\pi_Q\le\sum_Q(B_1+B_2)\le\frac{2M}{C}n. \tag{4}
\]
Move the points into generic position and contract by a factor
tending to one to restore the area bound. The continuity argument
in Section 1 shows that (4) gives the same bound on \(L\)
in the limit. On an optimal board \(L^2=C/D_n=n+h_n\), so
\(\sqrt n\le L\le\sqrt n+2K\). This proves \(nD_n\to C\) with
\(C-nD_n=O(n^{-1/2})\).

The discarded margin alone has area of order \(\sqrt n\).
To detect a saving of order \(\log n\) we need to count much
closer to the sides. We will also need to know where the
inequalities in (4) are strict.

## 4. A weighted count that records the local geometry

Suppose a smooth weight \(f\) changes on length scale \(b\) in
a square of side comparable to \(b\). An error of order \(b^{-2}\)
per unit area would leave an error of constant size on this square.
Section 5.1 uses about \((\log n)^2\) such squares after
rescaling, so this estimate would lose a factor of \(\log n\).
Reflection in the midpoint of two lattice sites reduces the
error on each square to \(O(b^{-2})\).

### 4.1. Local matches and the weighted inequality

A *chart* is a choice of units on the two axes made by multiplying
one coordinate by a positive factor and dividing the other by the
same factor. Area and the family of golden lattices are preserved.
Distances in a chart are measured after this change. Recall the
basis from Section 2, writing its first vector in bold to
distinguish it from the smoothness scale \(b\).

\[
 \mathbf b=(-a,r),\quad v=(r,a),\quad \Lambda=\mathbb Z\mathbf b+\mathbb Zv,\qquad
 M=\operatorname{diag}(\pm C/\sigma,\sigma),\quad \sigma>0 .
\]
A centered golden lattice is \(M\Lambda\). Indeed
\(\Lambda=\operatorname{diag}(1,-d)\Gamma\) by the index pairs
\((-2,1),(-1,1)\) of the construction.
Its basis is orthogonal of squared length \(1/C\). The symmetry
\(\operatorname{diag}(-r,\phi)\) permits \(1\le\sigma\le\phi\).
Thus the physical lattices have covolume one, bounded bases and
inverses in this choice, and product separation
\(|\Delta x\Delta y|\ge1/\sqrt5\) by the nonzero integer
\(i^2+ij-j^2\) in raw coordinates.

For any fixed \(R\ge100\), a successful local match at \(p\) is an
injection from the centered golden lattice sites of radius \(R+3\)
into the points relative to \(p\), fixing zero, covering every point of
radius \(R+2\), with displacements at most \(E_p\le1/20\). Failure
costs \(E_p=1\). We allow either a successful match or failure at each point. Points close to a side may simply be assigned failure.

Fix a sufficiently large working radius \(R_*\). By
*near-minimal* we mean that we choose the cost at each
anchor within twice the infimum at radius \(R_*+1\). If the
infimum vanishes, use the limiting exact match at \(R_*\).
The spare radius lets us pass to limits in Section 4.6.

**Proposition 6.** Take a rectangle of area \(V\) with empty-area bound \(C\) and a
nonnegative \(f=g^4\), supported a sufficiently large fixed distance
inside, with \(0\le g\le1\) and derivatives through four bounded
by \(O(b^{-j})\) in order \(j\). For sufficiently large \(b\),
\[
           D(f):=\sum_P f-\int f\ge c\sum_p E_pf(p)-O(V/b^4).     \tag{5}
\]
Use the near-minimal costs above. On a fixed inner
fraction of a rectangle, total cost is \(O(M)\) in any chart
if it is \(M\) on the full rectangle in one chart. Both side lengths must be sufficiently large in both charts.

Here and below the notation \(D(f)\) for the weighted difference
is distinguished from the dispersion \(D(P)\) by its argument.
All constants may depend on the fixed radius, relative margins
and the derivative bounds. Near-minimal costs can be chosen
separately at each anchor. The assertion about changing charts
concerns the sum on any given interior rectangle in one target
chart at a time.

The proof has three parts. We distribute the slack in (4)
among the anchors. Small slack near an anchor forces a local
match, first to square-root accuracy and then to linear accuracy.
Finally, at each cut midpoint we compare two ways to interpolate
a weight from nearby points.

### 4.2. Assigning the unused balance

Write \(B(w,x)=\mathcal B(wx,w-wx)\). As in Section 3, \(w\)
is a width and \(x\) is the fraction to one side of the anchor. We may change the unit
of length used for the sweep and average the resulting balances.

Average \(u F(l/u),h(l/u),p(l/u)\) against a smooth probability
density of positive scale factors \(u\). We use
the same symbols for the averages. Nonnegativity and equality at the golden split survive
by linearity. With \(G_\infty=F'(\infty)\), after mixing
\[
 0\le B(w,x)\le G_\infty/C .
\]
Indeed \(B\) is nondecreasing in the two gap lengths separately, so we may
let both grow along the golden split and use (2) with \(1-2d=1/C\).

Use distinct interior coordinates first, sweeping in both axis orders.
For a pair \(Q\), at each of its anchors \(p\) assign its share
\(\omega=B_{Qp}/(B_1+B_2)\), where \(B_{Qp}\) is its own decrease.
Take \(\omega=0\) if the denominator is zero. The slack of the
pair is \(B_1+B_2-2\beta\pi_Q=T+2\delta\pi_Q\).
Accumulate at \(p\) the defect \(D_p\) and a measure on offsets \(u\) by
\[
 D_p=\sum_{Q\ni p}\omega(T+2\delta \pi_Q),\qquad
 d\nu_p=\sum_{Q\ni p}2\omega\beta\,d\mu\quad(u=v-p).
\]
Here \(v\) denotes the cut midpoint. By telescoping,
\(D_p+\|\nu_p\|\le4G_\infty/C\). Use a smooth positive mixture
on a sufficiently large bounded open interval with compact closure
in positive scales. Then \(F''\) is supported on some
\([l_0,l_1]\subset(0,\infty)\), hence offsets are bounded by
\(l_1+C/l_0\) since the cut spans both projections and has an empty
strip between anchors. Thus for \(\kappa=4G_\infty/C\),
the translated measures \(\nu_p\) on cut midpoints have densities
\[
             \kappa w_p,\qquad \sum w_p=1                         \tag{6}
\]
sufficiently far inside by the cut partition. Indeed each axis
order integrates \(2F''(l)/C\), with no missing anchors or
intervals there.

On any prescribed compact band of positive widths we can ensure
\(B_1\gg y,\ B_2\gg x,\ T\gg se\).
Include scales giving every rescaled width in \([3/2,5]\).
For the drops integrate the mixed positive \(p'\) over a short
fixed fraction of each decrease. For \(T\) use strictness at \(\phi^3\)
and compactness, except near the zeros. Near \(s=0\) use
\(\pi_Q=O(s^2)\), near the ideal split use widths near two, where
\(H(Z)=0\) and \(G''(rw)>0\) in the scalar proof. As \(B_1+B_2\ll s\),
each anchor therefore receives defect
\(\gg B_{Qp}(e+\delta)\), using \(T+2\delta \pi_Q\ge\delta(B_1+B_2)\).

Include \([1,4]\) in the band. A point \(p\) far enough inside with
small \(D_p\) starts an upward pair of width in \([1,4]\)
with \(e+\delta\ll D_p\). Indeed the sweep crosses \([1,2]\)
since it starts above two and ends below one by the last empty strip.

To choose the band without assuming an upper bound on the
crossing widths, start with a positive density on all scales
of finite mass and first moment. Truncate it smoothly, retaining
an interval about scale one, and normalize. As we enlarge the
truncation, \(p(4)-p(2)\) stays bounded below and
\(\int lF''(l)\,dl\) stays bounded above by scaling. A jump
from \(w\ge4\) to \(U\le2\) has
\[
  B_1\ge p(4)-p(2),\qquad
  \pi_Q\le w^{-1}\int lF''(l)\,dl
\]
by slicing at length \(l\). Its share of the defect at the
starting anchor is at least \(B_1-2\pi_Q\). Thus small \(D_p\)
excludes all such jumps beyond a fixed width.

Include the resulting compact band in the preceding estimates
by taking the truncation large enough. A crossing drop covers
length \(|[U,w]\cap[1,2]|\le wy\), so its contribution to
\(D_p\) is at least a constant times that length times
\(e+\delta\). The lengths sum to one. Hence some drop has
\(e+\delta\ll D_p\), and then \(w\le4\) since \(U\le2\)
and \(U/w\) is near \(r\).

### 4.3. Recovering a patch of sites

The two terms in \(e+\delta\) have different strengths. The split
fractions enter quadratically, whereas the area shortfall enters
linearly. To use the second fact we first have to give the sites
consistent lattice labels.

Call a point \(p\) satisfying the last small-defect and interior
conditions of Section 4.2 a *root*. At each root choose one
upward pair given there.
Roots have bounded multiplicity in every
fixed square since their disjoint cut sets each have
\(wt\pi_Q\gg1\) mass there after bounded enlargement, choosing the
mixture to cover also the ideal cut lengths. For fixed sufficiently
large \(L\) put
\[
                 S_p=\sum_{|q-p|\le L}D_q .
\]
*Local stability.* For each fixed matching radius, \(L\) and
the required distance to the sides can be chosen so that a
root with sufficiently small \(S_p\) admits a local match of
cost \(O(S_p)\). We first construct the labels with error
\(O(\sqrt{S_p})\). Section 4.4 improves the error on these
same labels.

Continue the chosen upward sweep one step. Thereafter continue
from any support through its opposite. In unit box coordinates
with bottom left of top, every resulting box has supports near
\[
 (a,0),\quad(0,r),\quad(1,a),\quad(r,1)
\]
to \(O(\sqrt{S_p})\), a pattern invariant under quarter turns.
Indeed, orient the previous upward pair so that the bottom
and top abscissae in its units are near \(a,r\). The retained
width ratio is near \(r\), so the new bottom fraction is near
\(a/r=r\). The next hit occurs at bounded height by the area
bound. The bottom is separated from both ends of the retained
gap in its units, giving \(s\gg1\) for the new pair.
The two anchor defects thus force \(e+\delta\ll S_p\).
The height grows by a factor near \(\phi\), so the old
top becomes a side at fraction near \(r\). Hence the transverse
pair likewise has \(s\gg1\), forcing the remaining side.

Take the first resulting box as initial, using its units and
origin at the ideal bottom. Write \(t_0=\mathbf b+v\). Starting with
\(0,\mathbf b,v,t_0\), go from zero through \(t_0\), then from \(t_0\)
through \(\mathbf b\). The ideal supports are successively
\[
 \{0,t_0,\mathbf b,t_0+\mathbf b\},\qquad \mathbf b+\{0,\mathbf b,v,t_0\}.
\]
This follows by the same ratios. Quarter turns thus give all
four neighboring cells. At any translate, repeated upward steps
from the bottom give level \(j\) with relative supports
\(0,v_{j-1},v_{j-2},v_j\), by
\(v_j=(d(-r)^j,\phi^j)=v_{j-1}+v_{j-2}\).

Use levels \(-1\) through 3, obtaining \(-1\) by going from
\(v\) through \(\mathbf b\), which gives \(0,v,(-1,d),\mathbf b\).
Reaching more cells repeats the same two moves up to quarter
turns in the initial units. Thus the list of ideal extents for a
given root is independent of the number of cells. Fix the band
and mixture of Section 4.2 to cover these extents for all root
widths in \([1,4]\), with factors four to spare. We may now
choose \(R\), then take \(L\) and the edge room large enough
for the finite paths needed below. For sufficiently small
\(S_p\) all positions follow by finite induction to
\(O(\sqrt{S_p})\).

*Why all nearby points are labelled.* For every actual point
\(q\) in the required window with a fixed buffer we have
\(D_q\le S_p\) and room for the crossing argument. Applying it
upward and downward gives empty boxes of uniformly positive
height with \(q\) uniformly inside their horizontal projections.
Distinct ordinates therefore isolate \(q\) by a fixed distance.
Two paths to the same ideal vertex must give the same point.

The ideal level-zero cells tile the plane and, except for
their vertices, lie inside the corresponding open boxes.
Away from small vertex disks this finite cover of the window
persists by compactness, excluding all further points there.
In each disk the constructed point is the only one by isolation.

### 4.4. Why the error is linear

In the patch just obtained all first-order equations come from areas.
At a given shape the equation relates a height difference to a width
difference. Comparing two paths to the same site gives equations for
second differences. We give the elimination explicitly, since a
square-root error here would change the later estimates.

For each lattice label \(z\) let \(X(z),Y(z)\) be the two
components of the actual position minus \(z\) in the initial box
coordinates. In particular the left and right sides fix
\(X(\mathbf b)=X(v)=0\), and the bottom fixes \(Y(0)=0\). Put
\((T_j f)(z)=f(z+v_j)\), \(\Delta_j=T_j-1\) and \(t=-\phi^2\).

*One equation per box.* At level \(j\) the bottom and top
are labelled \(z,z+v_j\). The sides are labelled
\(z+v_{j-2},z+v_{j-1}\), in alternating order. Their difference
vector \(v_{j-3}\) has first coordinate \(-(-1)^jr^j\).
Consequently the perturbed height and width are
\[
          \phi^j+\Delta_jY,\qquad
          r^j-(-1)^j T_{j-2}\Delta_{j-3}X .
\]
Their product is \(1+O(S_p)\). The product of the two error
terms is already \(O(S_p)\), so multiplying the linear part
by \(\phi^j\) gives
\[
             R_j=\Delta_jY-t^jT_{j-2}\Delta_{j-3}X=O(S_p).
\]

In this calculation an equality modulo residuals means that the
difference is a fixed finite linear combination of translates of
the \(R_j\). Such a difference is \(O(S_p)\). The translations
commute and \(T_{j+1}=T_jT_{j-1}\). We use only the five
residuals with \(-1\le j\le3\), at finitely many translates.

*Two paths to the same label.* For \(i=-1,0\) expand
\(\Delta_{i+3}Y=(\Delta_{i+2}+T_{i+2}\Delta_{i+1})Y\).
Substitute from \(R_{i+3},R_{i+2},R_{i+1}\) and divide by
\(t^{i+1}T_{i+1}\) to obtain the first equation below.
Expanding
\(\Delta_{i-1}X=(\Delta_{i-3}+T_{i-3}\Delta_{i-2})X\)
uses \(R_{i+2},R_i,R_{i+1}\) in that order, now solving
for the \(X\) differences. Multiplication by
\(t^{i+2}T_{i-2}\) gives the second equation.
\[
 \begin{aligned}
 t^2\Delta_i X&=t(1-T_{i-1}^{-1})X+
                       (T_i^2-T_{i+1})X,\\
 t^2\Delta_i Y&=(T_i^2-T_{i-1}^{-1})Y-t\Delta_{i+1}Y .
 \end{aligned}
\]
Thus, with \(B=t^2\Delta_i-T_i^2-t\),
\[
 (B+tT_{i-1}^{-1}+T_{i+1})X=(B+T_{i-1}^{-1}+tT_{i+1})Y=0 .
\]

Call the two operators \(P_i,Q_i\), respectively. We spell out
why they also act on the other field. For \(j=0,1\) we have
\[
 P_i\Delta_j Y=P_iR_j+t^jT_{j-2}\Delta_{j-3}P_iX,\qquad
 Q_i\Delta_{j-3}X=t^{-j}T_{j-2}^{-1}
            (\Delta_jQ_iY-Q_iR_j).
\]
Both expressions vanish modulo residuals. Since each of the pairs
\(v_0,v_1\) and \(v_{-3},v_{-2}\) is
a basis, any given first difference is a finite sum of translates
of these two basis differences. Thus on first differences of
either field
\[
 0=P_i-Q_i=(t-1)(T_{i-1}^{-1}-T_{i+1}) .
\]
For \(i=-1,0\) this gives \(T_{j+2}=T_j^{-1}\) at \(j=-2,-1\),
and the recurrence gives it at every needed index.

*Eliminating the second differences.* Apply a basis
difference to \(R_j\) and \(R_{j+2}\) for \(j=0,1\). On first
differences both operators in \(R_{j+2}\) acquire the same
factor relative to those in \(R_j\). Indeed
\[
 \Delta_{j+2}=-T_j^{-1}\Delta_j,\qquad
 T_j\Delta_{j-1}=-T_j^{-1}T_{j-2}\Delta_{j-3},
\]
using \(T_j=T_{j-2}^2T_{j-3}\) for the second identity.
Cancelling \(-T_j^{-1}\) gives the same equation with
coefficients \(t^j\) and \(t^{j+2}\). Subtracting eliminates
the \(Y\) term and \(t^2\ne1\) forces the \(X\) term to vanish.
Substituting back gives the same conclusion for \(Y\).
This controls both basis differences of \(\Delta_jY\) and
\(\Delta_{j-3}X\) for \(j=0,1\). The consecutive directions
\(v_{-3},v_{-2}\) also form a basis, so all second differences
vanish modulo residuals.

Sum along basis paths from zero to the required labels. Each
first difference along a path differs from its value at zero
by a sum of the second differences just estimated. This makes
the two fields affine up to \(O(S_p)\) on the list. Write
\(X_x,X_y,Y_x,Y_y\) for the four entries of their linear parts.

The relative area error at level \(j\), up to \(O(S_p)\), is
\(X_x+Y_y+d(t^{-j}Y_x-t^jX_y)\).
Multiply by \(t^j\). This is a quadratic in \(t^j\), with
values \(O(S_p)\) at the three distinct arguments \(1,t,t^2\).
Its coefficients are therefore \(O(S_p)\). In particular
\(X_y,Y_x,X_x+Y_y=O(S_p)\). Subtract the conditions
\(X(\mathbf b)=X(v)=0\). Since \(v_x-b_x=1\), this bounds \(X_x\)
and then \(Y_y\), and \(Y(0)=0\) fixes the last translation.
All displacements on the required list are \(O(S_p)\).

The initial box has area \(C(1+O(S_p))\). Undo normalization,
adjust one extent by a factor \(1+O(S_p)\) to restore area \(C\)
and translate to place the bottom site at the root. Both changes
move sites by \(O(S_p)\) in the fixed window, with room to spare
at its boundary. This proves the claimed stability. All the operations with shifts
above use just finitely many residuals for each required site.
Thus the initial list can be enlarged before fixing the
neighborhood radius \(L\).

At points without a local match take the failure cost. With \(h=b^{-4}\), using the fourth root bound,
bounded root multiplicity and the cut packing in (6) give
\[
                  \sum E_pf(p)\ll\sum D_pf(p)+Vh .                \tag{7}
\]
Indeed at roots with room \(E_p\ll\min(1,S_p)\), and
\(f(p)\ll\min_{|q-p|\le L} f(q)+h\).
There are \(O(V)\) roots. Nonroots in the support have
\(D_p\gg1\).

### 4.5. Comparing weights at a common midpoint

There are now two useful ways to replace the weights of the cut
partition. Interpolation by polynomials gives the fourth-order
remainder in (5). A second cut partition, computed after changing
the units on the axes, allows us to change the shape of the
observation window. Both comparisons use the same cancellation.

Put \(d_p=1-\|\nu_p\|/\kappa\ge D_p/\kappa\). Thus
\[
 S_w(f)=\sum d_p f(p)=\sum_P f-\int\sum_p w_p(z) f(p)\,dz .
\]
Compare \(w\) to weights \(h\) from a chart within a factor two,
in the same coordinates, or to the following interpolation.
At \(z+K\{\pm1,\pm3\}^2\), \(K\) large fixed, take a nearest point
to each node, within two by the area bound. Interpolate at \(z\) in
bidegree at most three on these sixteen points. The resulting
weights \(h\) sum to one with bounded absolute sum by invertibility
on the rescaled grid and continuity.

With \(S_h\) defined by the same right side, subtraction gives
\[
 S_w(f)-S_h(f)=\sum_{p,q}(f(q)-f(p))\int w_p h_q
       \ll\sum_i e_i\sup_{A_i}|\nabla f|                          \tag{8}
\]
in absolute value. Here \(i\) ranges over unit cells near the support,
\(A_i\) fixed enlargements and \(e_i\) a sufficiently large radius
cost at a nearest anchor to the cell center in the first chart.
Antisymmetrize in \(p,q\) and group the terms by the cell
containing \(p\). Each integral still runs over the full common
support of its two weights. All distances are bounded. At large
cost use the absolute sums. At small cost replace both weights
by those of the fit. Reflection in the midpoint of the two fitted
sites then exchanges the integrals for \((p,q)\) and \((q,p)\).

This replacement costs \(O(e_i)\) in local \(L^1\) per weight, with
bounded lists by separation. For interpolation the chosen points
persist off \(O(e_i)\)-strips around bisectors, using Euclidean
nearest points, and inversion is Lipschitz. For a cut contributing in either
configuration, both anchors lie in a fixed neighborhood by the
offset bound in Section 4.2. Product separation on the fit then
bounds both coordinate gaps away from zero, also after a small
perturbation. The area bound puts the sides of the empty box
in a fixed larger neighborhood. Take the matching radius large
enough to cover it. Coordinate orders there persist by the same
separation, so two-sided coverage identifies the gap ends.

At fixed length the admissible midpoints form a rectangle. Its
horizontal range requires the interval to contain both abscissae
and stay inside the gap. Its vertical range lies between the two
heights. The endpoints move by \(O(e_i)\), costing \(O(e_i)\)
in area even when a range appears or disappears. Use equal
shares at integrated cost
\[
             |2\omega-1|\pi_Q\le |B_1-B_2|/2\ll e_i
\]
by reflection on the fit. This also gives \(d_p\ll E_p\) inside
for sufficiently large radius, since ideal weights have mass one
by periodization.

*The weighted count.* For interpolation \(S_h(f)=D(f)+O(V/b^4)\) by Taylor. In (8)
the gradient costs \(\epsilon\inf_{A_i} f+O_\epsilon(b^{-4})\)
by the fourth-root bound. Use \(e_i\ll\sum_{q\in A_i}d_q\) from the
local proof, enlarging once. Bounded overlap gives absorption
for small \(\epsilon\), proving (5) by (7).

*Changing charts.* We now use (8) with two cut partitions.
A direct comparison of very different units would enlarge the
neighborhoods in the error term. Instead compare consecutive
charts along a sequence, keeping the sum of the relative losses
small.

From target to source take dyadic chart changes with a final
fractional step. For each step let \(b\) be the shorter scale across
its two charts and \(B\) the minimum over the path. Enlarge from the
inner fraction by relative margins \(\lambda=c\sqrt{B/b}\) per
step, staying inside since \(\sum\lambda\ll c\) by two geometric
sums. Use (8) with \(w\) in the next chart, \(h\) in the current one and
a cutoff from one to zero across half the new margin. Its gradient
costs \(O(1/(b\lambda))\). Pay \(e_i\) by nearby \(d\) in the next
chart, since fixed neighborhoods fit. Thus total \(d\) increases by
at most a factor \(1+O(1/(b\lambda))\) going back to the current
inner rectangle. The product is \(1+O(1/B)\). At the source use
\(d_p\ll E_p\), at the target the local argument for (7) on a spare buffer.

### 4.6. Removing generic position

For clarity, we specify how to choose the radius in Proposition 6
when local points or sites lie exactly on a boundary.

Use the spare radius of Section 4.1. Perturb labelled points generically
into the interior by at most \(\epsilon\). Erosion bounds the
increase in empty area by twice the sum of side lengths times
\(\epsilon\). Contract board and points to restore \(C\) and carry
\(f\) along. Source assignments remain valid at \(R_*-2\) with
costs \(O(E_p)+o(1)\) by the spare margins, using failure for
\(E_p\ge1/40\).
Use radius \(R_*+3\) for outputs. Pass to subsequences with
convergent costs and compact frames, fixing assignments on
bounded index lists. At radius \(R_*+1\) every required site
and point was eventually covered, so restricting to the required
sites works. This also handles zero infima with one spare radius. \(\square\)

## 5. The size of the saving

### 5.1. Counting from the sides inwards

On a board of area \(A\), resolve each of the two distances to
the nearer sides into powers of two. Use a smooth partition on
each coordinate interval, with the two ends treated symmetrically.
Here is one choice. Take a smooth decreasing cutoff \(\chi\)
equal to one through 1 and zero from 2 onwards, with both \(\chi\)
and \(1-\chi\) smooth fourth powers. For example, normalize two
overlapping fourth powers of flat bumps by their sum. For an
interval of length \(W\) take the differences
\(\chi(x/u)-\chi(2x/u)\) at each end for \(u=2^{-j}W,\ j\ge4\).
The remaining middle term is a smooth fourth power too, since the
two end cutoffs have disjoint support. The weights sum to one on
the open interval. Endpoints carry no area.

![Distances from a corner. The shaded boxes have the same area. Each step to the right doubles the width and halves the height. At the smallest retained scale the total cost near the sides is of order \(\log A\).](figures/corner.svg)

A product at combined depth \(k\) has supporting area
\(V\asymp A2^{-k}\), allowing fixed relative buffers. There are
\(O(k+1)\) ways to split this depth between the two axes,
as in Figure 3. Rescale each buffered support to a square,
a choice of chart we call *balancing*. In this chart the fourth
root of the product weight has derivatives of order \(j\le4\)
bounded by \(O(V^{-j/2})\). Thus (5) bounds
its shortfall by \(O(1/V)\) for \(V\) large. For the other products
we can give up the entire integral.

With \(m=\lfloor\log_2 A\rfloor\)
and a sufficiently large fixed \(c\), the total loss is
\[
  A-n\ll\sum_{0\le k\le m-c}(k+1)2^k/A+
             \sum_{k>m-c}(k+1)A2^{-k}\ll\log(2+A).
\]
Here we used only the sign of the local match term in (5).
Applied to an optimal board this proves \(h_n=O(\log n)\).

### 5.2. Four sides of a lattice section

Can a choice of section actually save this many points? We count
the sites of \(\Gamma\) row by row. In the raw coordinates
\((i+\phi j,i-rj)\) a rectangle of width \(W\) and height \(H\)
has normalized area \(A=WH/\sqrt5\).

The product of two coordinate differences between distinct sites
is a nonzero integer. Thus heights in a strip of raw width \(W\)
differ by at least \(1/W\). Shrink an open rectangle slightly so
that its side lines avoid all sites. By Section 2.2 the strip
contains sites arbitrarily high up. We can therefore raise the
top, admitting one site at a time. Consequently \(A_n\)
is unchanged if we require exactly \(n\) sites and none on the
boundary. Stopping just short of the second new site after the
count reaches \(n\) gives \(A_{n+1}-A_n\ge1/\sqrt5\).

Conversely, if an open rectangle contains a site, lower the
top to the highest one. This removes one site and a strip of area at most
\(C\), since its interior contains no sites. Thus for \(k\ge0\)
\[
      k/\sqrt5\le A_{n+k}-A_n\le Ck .                       \tag{9}
\]

Put \(b(t)=\{t\}-1/2,\ S(k)=\sum_{j=1}^k b(jr)\) and
\(f_M(x)=\sum_{j=0}^{M-1}b(jr-x)\). For nonnegative integers
\(M=H/\sqrt5+O(1),\ N=W/\sqrt5+O(1)\), the deficit of a rectangle \(B\) is
\[
 A-\#(B\cap\Gamma)=f_M(x)-f_M(x+W-Nr)+f_N(y+Mr-H)-f_N(y)+O(1),              \tag{10}
\]
where the two differences come from opposite sides. For fixed
dimensions we can prescribe \(x,y\) independently modulo one
by translating the rectangle.

Indeed, take the lower left corner \((a_0,v)\) bounded and put
\(x=a_0+Mr,\ y=-v\). A lattice translation gives such a bounded
corner for any given rectangle. Conversely, varying \(a_0,v\)
over a unit square gives all the phases. On row \(j\) the
possible indices \(i\) lie between
\[
 L_j=\max(a_0-\phi j,v+rj),\qquad U_j=\min(a_0+W-\phi j,v+H+rj).
\]
The length \((U_j-L_j)_+\) integrates to \(A\) in the real
variable \(j\). Sampling at integers is exact on centered unit
cells except at boundedly many corners of bounded slope. On each
active row the deficit from the length is \(b(U_j)-b(L_j)\),
up to at most four boundary hits over the whole rectangle.

Since \(j=(x_{\rm raw}-y_{\rm raw})/\sqrt5\), the left, right,
bottom and top sides contribute on
\([-M,0),[N-M,N),[0,N),[-M,N-M)\) respectively, up to bounded
changes at the ends. For instance on the left put \(j=k-M\).
Then \(-b(a_0-\phi j)=b(kr-x)\) except at an integer argument.
The right side starts \(N\) rows later with the opposite sign.
The bottom and top use \(j=k\) and \(j=k-M\), giving (10).

### 5.3. Which digits maximize a side contribution?

For \(M>0\) the function \(f_M\) decreases between jumps. At
\(ir\) modulo one, \(0\le i<M\), its value is
\[
                   f_M(ir)=S(M-1-i)-S(i)-1/2
\]
and its right limit is one larger. Thus the minimum occurs at
a jump. Exchanging \(i\) and \(M-1-i\) reverses the difference
of sums, so for nonnegative indices we have
\[
 \sup f_M-\inf f_M=1+2\max_{i+j=M-1}\big(S(i)-S(j)\big).
\]
For the corresponding calculation with a freely chosen interval
and the classical discrepancy constant for the golden rotation,
see Baxa and Schoißengeier [BS, pp. 283–284, Corollary 2.5 and
the following remark]. We need indices giving large contributions
at a scale compatible with the prescribed area.

*The Fibonacci digits.* For \(K\ge3\) write
\(0\le l<F_{K+1}\) greedily as \(\sum_{k=2}^K e_kF_k\).
Subtracting \(F_k\) leaves a remainder below \(F_{k-1}\), so
the digits are binary with no adjacent ones. The recursion of
Brown and Shiue [BrS, Lemma 5 and Theorem 1(\(c\))] here reads
\[
 S(F_k+j)-S(j)=(-1)^k\big((1-(F_k+1)r^k)/2-jr^k\big)
             \qquad(0\le j<F_{k-1}).
\]
To see this, put \(\delta=F_kr-F_{k-1}=(-1)^{k-1}r^k\).
For \(1\le i\le F_k\) the point \(ir\) differs from the grid
point \(iF_{k-1}/F_k\) by \(i\delta/F_k\). Only the last grid
point is an integer. Summing the displacements and treating
that point according to the sign of \(\delta\) gives
\(2S(F_k)=(F_k+1)\delta-\operatorname{sgn}\delta\).
The next \(j\) points are the first \(j\) shifted by \(\delta\)
modulo one. Even the combined displacement from the grid is
at most \(2r^k<1/F_k\), so the shift adds exactly \(j\delta\)
to \(S(j)\). Iterating the recursion and substituting
\(\sqrt5F_k=\phi^k-(-r)^k\) gives
\[
 \sqrt5 S(l)=\sum_k(-1)^k e_k\left(r-\sum_{j<k}e_jr^{k-j}\right)+O(1)
\]
by summing errors \(O(r^k+\sum_{j<k}r^{k+j})\).

When \(e_k=1\), nonadjacency bounds the inner sum by
\(\sum_{j\ge1}r^{2j}=r\).
To bound \(+S\) keep only the even positions, and for \(-S\)
only the odd ones. Setting the other digits to zero removes
nonpositive terms from the signed sum and can only increase
the remaining terms. Every binary list on the selected parity
is legal when the other parity is zero.

*Runs of equal digits.* Read the \(p=K/2+O(1)\) selected bits
in increasing order, including all zeros. Start at \(X=1\).
Each bit \(v_i\) moves \(X\) to \(r^2X+r(1-v_i)\) in \([0,1]\).
Just before bit \(i\), induction gives
\(rX=r-\sum_{h<i}v_h r^{2(i-h)}\), the bracket above with the
other parity set to zero. A one contributes \(rX\), exactly the
drop in \(X\). A zero can only raise \(X\) and contributes nothing.

A run of \(m\) identical bits moving \(X\) to \(Y\) therefore
contributes \((X-Y)_+\). Put \(c_m=(1-r^{2m})/(1+r^{2m})\).
On ones \(X-Y=c_m(X+Y)\), and on zeros \(Y-X=c_m(2-X-Y)\).
In either case
\[
           2(X-Y)_+=X^2-Y^2+c_m\big(1-(X+Y-1)^2\big).
\]
The first two squares telescope. If \(D\) counts equal adjacent
pairs in the selected list, then
\[
 \pm S(l)\le\sum_{\rm runs}\frac{c_m}{2\sqrt5}+O(1)
      \le \frac K{20}-\frac D{30}+O(1).
\]
Indeed \(c_m=\tanh(m\log\phi)\) is concave. At \(m=1,2\)
the summands are \(1/10,1/6\). The secant through these points gives \(c_m/(2\sqrt5)\le m/10-(m-1)/30\) for integral
\(m\ge1\), and \(\sum(m-1)=D\).

For prescribed \(0\le D<p\), concavity makes the first sum
largest when the \(p-D\) run lengths differ by at most one.
This value is attained up to \(O(1)\). Set the other parity
to zero and use the shorter runs first. On consecutive runs
of equal length \(m\), the quantity \(X+Y-1\) is multiplied
by \(r^{2m}\), so the squared losses sum to \(O(1)\) in each
of the two groups. In particular alternating bits attain
\(K/20+O(1)\), and runs of length two attain the stated cost
per repetition up to bounded end effects.

### 5.4. Peak sections and prescribed areas

For any given rectangle the symmetry of Section 2.2 lets us take
\(1<W\le\phi\), hence \(N=0\) in (10). At large area \(M\asymp A\)
and \(K=\log_\phi A+O(1)\) suffices for all indices below \(M\).
Each \(|S(i)|\) is at most \(K/20+O(1)\), so the range of
\(f_M\) has length at most \(K/5+O(1)\).
Thus every rectangle of count \(n\) satisfies
\[
 |A-n|\le\tfrac15\log_\phi(2+A)+O(1)
        =\tfrac15\log_\phi(2+n)+O(1).
\]
Bounded area gives bounded count in this chart. Applying the same
estimate to the strip added or removed in changing the count
from \(n\) to \(j\), then taking suprema in both directions, gives
\(|s_j-s_n|\le\tfrac15\log_\phi(2+|j-n|)+O(1)\) for \(s_n=A_n-n\).

*Choosing both ends.* Take \(P=F_2+F_6+\cdots\) and
\(Q=F_3+F_7+\cdots\), using all indices through \(K\) in each
progression. Both selected lists start \(1,0,1,0,\ldots\),
on the even positions for \(P\) and the odd ones for \(Q\).
With \(M=P+Q+1\asymp\phi^K\) the complementary indices in
the jump formula exchange places, giving
\[
 f_M(Qr)-f_M(Pr)=2(S(P)-S(Q))=K/5+O(1).
\]
Take \(x=Qr,\ W=1+\{(P-Q)r\},\ H=\sqrt5 M\).
The width is bounded, so again \(N=0\), and \(x+W\equiv Pr\bmod1\).
By (10) these sections have areas and counts \(\asymp\phi^K\),
hence bounded successive ratios. Along these unbounded counts
\(s_n\ge(\log_\phi n)/5-O(1)\).

*Fixing the area.* Now \(WH=\sqrt5 A\). Starting at \(W=A/M\)
we can put \(x+W-Nr\) at the desired jump by increasing \(W\)
by less than one. This changes \(H\) by at most \(\sqrt5 M^2/A\).
Thus \(M\asymp\sqrt A\) keeps the change bounded at the cost of
halving the logarithmic scale.

Take \(K=\lfloor\log_\phi\sqrt A\rfloor\) and the same
\(P,Q,M,x\). Fix \(N\) nearest to \(A/(M\sqrt5)\) and choose
\(W\in[A/M,A/M+1)\) with \(W-Nr\equiv(P-Q)r\bmod1\).
Then \(W=\sqrt5 N+O(1)\) and \(H=\sqrt5 A/W=\sqrt5 M+O(1)\).
The first difference in (10) still gives \(K/5+O(1)\).
The second has mean zero in \(y\), so we can make it
nonnegative. For an explicit choice, take \(y=ir\) with
\(0\le i<N\) minimizing \(S(N-1-i)-S(i)\). By Section 5.3
this minimizes \(f_N(y)\), so \(f_N(y+Mr-H)\ge f_N(y)\).
The resulting deficit is at least
\(K/5-O(1)=(\log_\phi A)/10-O(1)\).

Taking \(A=n+(\log_\phi n)/10-B\) with \(B\) sufficiently
large gives a section of count at most \(n\), hence \(A_n\ge A\).
Together with Section 5.1 this gives \(T_n/10-O(1)\le h_n\ll T_n\),
so \(C-nD_n=Ch_n/(n+h_n)\) has order \((\log n)/n\).

For \(s_n\) the upper coefficient \(1/5\) is sharp along a subsequence.
To obtain it for \(h_n\) we must compare arbitrary sets with
sections at the *same* size.

### 5.5. What remains to prove

Suppose we can find a lattice with at most \(n+O(1)\) sites on
the closed optimal board. Its area \(C/D_n\) is at most \(A_N\),
where \(N\) is the closed count, since passing to the open board
can only remove sites. By (9),
\[
         0\le C/D_n-A_n\le C(N-n)_+ .
\]
This would prove Theorem 2 and complete Theorem 1. We now construct
such a lattice on the more general boards of Theorem 3.

## 6. How local descriptions agree

There are three difficulties in comparing a configuration with a
section. We first have to fit a lattice on a rectangle much larger
than the neighborhoods in Section 4. In Section 7 we must reconcile
the fits made in different units. Even then the sites close to a
side may have no known partners. Section 8 resolves this last
difficulty using the area bound again.

A small local shift can accumulate along a long row. We measure
the drift in a chart where the row has bounded length. Doing this
for rows and columns gives two predictions at each crossing.
Since translations are defined only modulo the lattice, we take
differences at two spacings.

Assume \(n\le A+H\log A\), \(H\) fixed and nonnegative, on a closed
board of ordinary area \(A\to\infty\), with empty area at most \(C\).
All coordinates now refer to lattices of covolume one unless a
normalization is specified. We allow translations, axis reflections
and diagonal changes of scale. Interchanging axes preserves the
family, since the basis of \(\Lambda\) is orthogonal with equal
lengths.

In each chart take the near-minimal costs \(e_p=E_p\) of
Section 4.1. By (5), for fixed \(\beta>0\),
\[
 D(f)\ge c_\beta\sum_{p:\,f(p)\ge\beta}e_p-O_\beta(V/b^4).       \tag{11}
\]
On bounded shapes of scale \(L\) use fixed relative margins and
\(b=L\), with error \(O(L^{-2})\). The count alone holds down
to \(L=1\) by positivity. For a golden lattice this bounds
absolute discrepancy even for signed tests with normalized
\(C^4\) norm one. Indeed (8) vanishes there with \(d_p=0\),
leaving just interpolation error.

Product separation bounds the number of
sites in any closed rectangle of area \(V\) by \(1+\sqrt5 V\).

### 6.1. A fit on a single rectangle

Write \(U_c\) for the part of a rectangle \(U\) at distance at
least \(c\) from its sides in the chart in use. A matching at
tolerance \(\delta\) is a collection of disjoint point-site pairs
at distance at most \(\delta\). It is maximal if no such pair
can be added. A *full pairing* on a region covers every point
and every lattice site in it. Its partner may be just outside,
so we work with a surrounding margin whenever we compare pairings.
In the next result choose \(\delta>0\) sufficiently
small and fixed.

**Proposition 7.** Let \(U\) be a rectangle of bounded aspect ratio
and large side scale \(L\) in a board satisfying the area bound \(C\).
Let \(\mu=\sum e_p\delta_p\) have mass \(Z\) on \(U\). Choose any affine golden lattice \(G=g+\Lambda\) minimizing
\(\sum_p\operatorname{dist}(p,G)^2\) on the part \(U_{30}\),
possible by compactness. At small fixed tolerance any maximal
matching satisfies
\[
 \#\text{unpaired}+\sum |u|^2\ll Z^2,\qquad
                   \sum |u|\ll LZ .                       \tag{12}
\]
Count unmatched points and unmatched sites in \(U_{40}\). Sum over
pairs with at least one endpoint in \(U_{40}\), writing
\(u\) for the displacement from site to point. The components
\(\delta x,\delta y\) of any such displacement are always actual
minus ideal in the chart in use.

**Proof.** We first reduce (12) to the objective and give
an overlap estimate. Sections 6.2 to 6.4 construct a lattice
on an inner square, using just the *first* moment of the
distances. In Section 6.5 we take two routes to the boundary
to obtain the square sum.

*From distances to pairs.* It suffices to attain objective
\(O(Z^2)\). Any minimizer does at least as well. A successful
point has no other point within twice the tolerance by local
coverage and separation. If it is within tolerance of a site,
separation of the lattice sites and maximality force that pair. Each failure costs
one, and every point outside tolerance costs at least
\(\delta^2\) in the objective.

Translate an unmatched site of \(G\) in \(U_{40}\) to the
origin. With \(\sigma\) as in Section 4.1, the diagonal map
\(\operatorname{diag}(\sigma/\sqrt C,\sqrt C/\sigma)\)
preserves area and makes the lattice basis orthonormal.
Every other site now has Euclidean norm at least one, hence
maximum norm at least \(1/\sqrt2\). The open axis-parallel
square of radius \(.70\) has area \(1.96>C\). Its inverse image
is axis-parallel with both half-lengths less than one since
\(1\le\sigma\le\phi\). It therefore lies in \(U_{30}\) and
contains an actual point by the area bound.

This point stays a fixed distance from every site. If it were
within tolerance of the missing site, separation would prevent
a match to any other site and maximality would force the missing
pair. By packing, each witness serves only boundedly many sites.
This gives the square bound. There are \(O(L^2)\) pairs, so
Cauchy-Schwarz gives the first
moment. The same argument works after moving the lattice
by \(O(J/L)\) on the rectangle, with \(J\ge Z\) replacing
\(Z\). Indeed the added squared cost on successful points
is \(O(J^2)\) by packing, and failures cost \(O(Z^2)\) by
bounded covering radius. In particular we may take
\(Z\ll D(f)+K/L^2\) by (5) inside a plateau of scale \(L\)
with fixed relative margins.

*Identifying two local lattices.* At an interior position
\(v\) take a nearest anchor \(p\), within one in the maximum
norm by the area bound. The local lattice is the translate
through \(p\) of its centered fit. If another anchor \(q\)
is within twelve of \(p\) and both costs are small, there is
a unique affine identification \(T_{pq}\) close to the identity
from the first lattice to the second. It satisfies
\[
 |T_{pq}v-v|+\|DT_{pq}-I\|\ll e_p+e_q,\qquad
                   DT_{pq}=\operatorname{diag}(a,1/a),\quad a>0.  \tag{13}
\]
To see this, take a site and its two translates by a bounded
basis near \(v\). Match this triple through its actual partners
to the second lattice. The new determinant is integral and
close to the old one, so the new triple also gives a basis.
In the compact frames of Section 4.1 only finitely many integer
basis changes occur. A nonzero off-diagonal entry would stay
bounded away from zero under the bounded diagonal scalings.
Thus the derivative is diagonal. Separation forces agreement
on the triple and on every common nearby partner. The same
argument compares charts of ratio at most two, measuring the
twelve in either one, within the windows of radius 100.

*Comparison on overlaps.* Let \(G_1,G_2\) be affine golden
lattices. In a common chart take a square of side comparable
to \(L\) with a fixed relative buffer. Suppose the sum of
\(\operatorname{dist}(p,G_1)+\operatorname{dist}(p,G_2)\)
over all actual points in the square and its buffer is
\(O(JL)\), with \(J/L\) sufficiently small. The same bound on
the first moments of two matchings in comparable charts, counting
each omission at unit cost, also suffices. Then an affine map
\(T\) from \(G_1\) onto \(G_2\) with positive diagonal derivative
of determinant one satisfies
\[
             \|DT-I\|\ll J/L^2,\qquad |Tz-z|\ll J/L                \tag{14}
\]
on fixed enlargements.

For each site \(g\) of \(G_1\) in the square, use the square
of radius \(.70\) above to find an actual point \(p_g\) in
the buffer or the square itself. Then
\[
 \operatorname{dist}(g,G_2)\ll
 \operatorname{dist}(p_g,G_1)+\operatorname{dist}(p_g,G_2).
\]
Indeed if \(g\) is nearest to \(p_g\) use the triangle inequality.
Otherwise the first distance on the right is bounded below
by the gap to all other sites, while the left side is bounded.
The witnesses have bounded reuse. Hence the left sides sum
to \(O(JL)\).

Given the two matchings, this last bound follows even without
the area hypothesis. Follow each \(g\) through its partner to
\(G_2\) and charge the two displacements. If either partner is
missing, charge the omission by bounded covering radius.

Discard sites with \(\operatorname{dist}(g,G_2)>KJ/L\).
This loses \(O(L^2/K)\) sites, none if \(J=0\). Take \(K\)
large, then \(J/L\) small. For a bounded basis vector \(b\)
of the first lattice and each integer \(1\le k\le cL\),
two surviving sites differ by \(kb\). Indeed translating the
square by \(kb\) leaves an overlap with \(\gg L^2\) sites,
more than the sizes of the two discarded lists combined. The corresponding
difference \(w_k\) in \(G_2\) is within \(2KJ/L\) of \(kb\),
hence unique. For \(i+j\le cL\) the vectors \(w_i+w_j\)
and \(w_{i+j}\) differ by at most \(6KJ/L\), so separation
makes them equal. With \(b'=w_1\) we get
\(k|b'-b|\le2KJ/L\). Taking the largest
\(k\) gives \(|b'-b|\ll J/L^2\).

Use these two basis images and the test in (13) to fix the
derivative. Match one surviving site to its counterpart to
fix the translation. This is the branch of the identification
in (14). The derivative bound extends the displacement estimate
from that site to the stated enlargements.

### 6.2. Rows and columns modulo a lattice

Here is the analytic observation that will be used at the crossings.
For this lemma only, \(P,Q\) denote two families of lines and
\(a,b\) denote fitted slopes.

**Lemma 8.** Write \(\mathbb T=\mathbb R^2/\Lambda\) for the torus of a golden
difference lattice in a bounded frame of covolume one. In unit
coordinates \(x,y\in[0,1]\) let
\[
 P(x,y)=p(y)+(x\alpha(y),0),\qquad Q(x,y)=q(x)+(0,y\beta(x))
\]
with \(p,\,q\) torus-valued and \(\alpha,\beta\) real, measurable and bounded by an
arbitrary finite constant. If
\(\int \operatorname{dist}_{\mathbb T}(P,Q)\le e\),
there are real \(a,b\) and \(c\in\mathbb T\) such that
\[
 \int \min(1,|\alpha-a|)+\int\min(1,|\beta-b|)
 +\int \operatorname{dist}_{\mathbb T}(P,c+(ax,by))\ll e.           \tag{15}
\]
The implied constant is independent of the slope bounds. The same holds
with \(Q\) as the last test.

**Proof.** The conclusion is immediate if \(e\) is bounded below, so we may assume \(e\) sufficiently small.

For a golden lattice the operation is particularly simple. Take a
vertical difference of height \(s\), apply the lattice automorphism
\(T=\operatorname{diag}(-\phi,r)\), and subtract a vertical difference
of height \(rs\) starting elsewhere on the same column. The \(Q\) side is
zero on the torus. The \(P\) side runs on a horizontal line as \(x\) varies.
It is convenient to project onto two dual directions.

Take a bounded dual basis vector \(\eta\) and
\(\xi=(-\phi\eta_1,r\eta_2)\), \(r=1/\phi\), also dual by golden
symmetry. Both coordinates are bounded away from zero by compactness.
For fixed \(0<s\le1/2\), subtract along each column at \(y\) and \(y+s\)
and project onto \(\xi\) modulo one. Writing \(\|\cdot\|\) for
distance to an integer gives
\[
 \int_0^{1-s}\int_0^1
 \left\|h_s(y)+x\xi_1\Delta_s \alpha(y)-s\xi_2 \beta(x)\right\|\,dx\,dy\ll e,
                                                               \tag{16}
\]
where \(\Delta_s \alpha(y)=\alpha(y+s)-\alpha(y)\) and \(h_s=\xi\cdot\Delta_s p\).
The estimate is uniform in \(s\) because both heights are integrated.

Subtract the analogue using \(\eta\), step \(rs\) and an independent
starting height \(t\). The column terms cancel exactly. Since
\(\int_0^1\|h+mx\|\,dx\gg\min(1,|m|)\) by integration along a segment,
\[
      \mathbb E_{y,t}\min(1,|\phi\Delta_s \alpha(y)+\Delta_{rs} \alpha(t)|)
       \ll e .
\]
Here \(y,t\) are independent and uniform on \([0,1-s]\)
and \([0,1-rs]\). Both intervals have length at least \(1/2\).
Let \(j(s)\) be any median of \(\Delta_s \alpha(y)\). If
\(\phi j(s)+j(rs)\ge0\), both increments lie above or at
their medians with probability at least \(1/4\). For the other
sign use the two lower halves. Since \(e\) is small, this gives
\(|\phi j(s)+j(rs)|\ll e\). Consequently
\[
 |j(s)|\le r^k|j(r^ks)|+O(e)\sum_{i=1}^k r^i .
\]
Letting \(k\) tend to infinity removes the field-dependent bound
on the medians. Thus \(|j(s)|\ll e\). For each fixed \(y\),
use the half of the \(t\) distribution on the same side of
\(j(rs)\) as the sign of \(\Delta_s \alpha(y)\). On it the absolute
sum is at least \(\phi|\Delta_s \alpha(y)|-O(e)\). Integration gives
\(\mathbb E_y\min(1,|\Delta_s \alpha(y)|)\ll e\).

Integrate over \(s\), splitting longer steps into two halves. Averaging over
one endpoint gives the first term of (15). Interchange coordinates for
the second. Subtract \((ax,by)\) from both fields. Up to mean error
\(O(e)\), one remainder depends only on \(y\), the other only on \(x\).
The mean distance between them is \(O(e)\). Fix a value of
\(y\) at which the first remainder has mean distance \(O(e)\)
from the second. Its value serves as \(c\) for both by the
triangle inequality. \(\square\)

Using two directions is important. For a single frequency \(\xi\) with
both coordinates nonzero, \(\alpha(y)=\xi_2 y,\ \beta(x)=\xi_1 x,\ p=q=0\)
give exact agreement after projection onto \(\xi\), although both
slopes vary.

### 6.3. A common frame

The next two subsections give the first moment on an inner
fraction of the rectangle. This suffices to compare two fits on
an overlap by (14). Section 6.5 uses these comparisons to reach
a fixed margin and to pass to the square sum in (12).

For \(Z\gtrsim L\) the assertion follows
from the bounded covering radius, packing of successful points and
the charge of one for each failure. For bounded \(L\) and small
\(Z\) it follows by chaining (13) over a bounded mesh. For bounded
\(L\) and \(Z\) bounded below the packing argument suffices. We may
therefore assume \(L\) large and \(Z/L\) small.

*Transport between frames.* The goal on this inner square is
(17). We want one description of the local translation along
each row and another along each column, with total mean error
\(O(Z/L)\).

The *difference lattice* of a translate is the underlying lattice
through the origin. A frame records this lattice together with
the translation modulo its periods. We first choose a common
difference lattice. Then the translations live on a single torus
and Lemma 8 applies.

Take an interior square \(Q\) of side \(L\) with a fixed relative
buffer. Let \(Z\) be the total local cost on the enlargement in
the balanced chart at the radius required for chart transfer.
Write \(z=Z/L\). On \(Q\) and a slightly smaller buffer use all
dyadic stretches \(s\) up to \(S\asymp cL\) in either direction.
Choose \(c\) sufficiently small to leave room for the radii in
(13). Each stretched chart has cost \(O(Z)\) by Proposition 6.
The argument also works for rectangles of bounded aspect ratio.

In each chart use a mesh of unit squares. A cell takes
the local lattice and cost of a nearest anchor to its center,
within one by the area bound. At failure take any golden lattice.
Each anchor is used boundedly often and the changes of chart
preserve area. Thus the integral of the cell costs in each
chart is \(O(Z)\).

We will compare two straight lines through a crossing. Write
\(v=L(x,y)\) in \(Q\), with origin at its lower left. In the
chart \(\operatorname{diag}(1/S,S)\) the entire row has bounded
length. Use its first cell's lattice as the row frame, written
\(p_y+\Lambda_y\) in original coordinates. In the opposite
chart take the first cell of the column, with frame
\(q_x+\Lambda'_x\).

At \(v\) go along the row to its cell at the crossing. Stay
at the crossing while undoing the row stretch by factors of
two, then apply the column stretch in the same way. Finish
along the column to its first cell. By (13) each step changes
the log multiplier by at most a constant times the two cell
costs. It moves the crossing by the same order *in that chart*,
since the row and column steps occur on segments of bounded
length. At high cost we use the bounded distance between
difference lattices and estimate translations separately below.

Let \(R(y),C(x)\) be the sums of costs of cells met on these segments. Each has mean \(O(Z/L^2)\). Indeed every cell covers a transverse interval of parameter length at most \(1/(SL)\). Let \(e_s(x,y)\) sum both cell costs at the crossing for stretch \(s\).
Each cell there has area \(1/L^2\) in unit coordinates. So
\(\mathbb E e_s\ll Z/L^2\). There are \(O(\log(2L))\) dyadic
stretches, with sum \(O(L)\). For independent uniform \(x,\,y\),
\[
 \mathbb E(R+C+\sum e_s)\ll Z\log(2L)/L^2,\qquad
 \mathbb E J\ll z,\qquad J=L(R+C)+\sum s e_s.
\]
*Choosing the difference lattice.* The two estimates have
different roles. A diagonal stretch commutes with the derivative
in (13). Thus we can compare the difference lattices using
the unweighted sum. Their parameter is log scale modulo the
positive diagonal stabilizer, a circle by the symmetry in
Section 4.1. Fixing an orientation loses nothing since the
same symmetry absorbs a reflection.

The row and column lattices have mean circle distance
\(O(Z\log(2L)/L^2)\). By averaging, one column lattice
\(\Lambda\) has this same mean bound to the rows. The
triangle inequality gives the bound also to the columns and
to the balanced cell at the crossing.

*Choosing the translation.* For each local lattice
\(p+\Lambda_p\) let \(M_p=\operatorname{diag}(a_p,1/a_p)\)
take \(\Lambda_p\) to \(\Lambda\) with minimum absolute log
multiplier, breaking ties measurably. On a small arc about
\(\Lambda\) this is a single smooth branch. Its phase at \(v\) is
\[
             \omega_p(v)=v-M_p(v-p)\pmod\Lambda .
\]
In other words, the lattice \(\omega_p(v)+\Lambda\) is obtained
by applying \(M_p\) about the crossing \(v\). The formula is
independent of which site \(p\) represents the local lattice.
In particular the sites \(p_y,q_x\) need not stay near \(v\).

For translation errors we use the weighted bound on \(J\),
because undoing a stretch by \(s\) can enlarge a displacement
by \(s\). Write \(u(x,y)\) for the phase of the balanced cell
at \(v\). Comparing it with the phases of the row and column
gives
\[
 \begin{split}
 u(x,y)&=(X(y)+\alpha(y)x,Y(y))+O_{L^1}(z)\\
       &=(U(x),V(x)+\beta(x)y)+O_{L^1}(z)\pmod\Lambda,\\
 \|\alpha\|_1+\|\beta\|_1&\ll z\log(2L).
 \end{split}                                                    \tag{17}
\]
Indeed discard crossings where the row frame is outside a small arc or the unweighted total path cost exceeds a small constant. By Markov's inequality and the mean circle bound the discarded
measure is \(O(Z\log(2L)/L^2)=O(z)\). Distances on the torus
are bounded, so the discarded crossings cost \(O(z)\) in (17). At every remaining crossing the identifications stay on one branch.

If \(T\) takes one local lattice to the next, then
\(M_{\rm next}DT=M_{\rm old}\) by uniqueness on the branch.
Using \(Tp\) to represent the next lattice gives
\[
 \omega_{\rm next}(v)-\omega_{\rm old}(v)
         =M_{\rm next}(Tv-v)\pmod\Lambda.
\]
At a chart change this costs \(O(s(e_s+e_{s/2}))\) in
original units. A row or column step costs at most \(O_c(L)\)
times the adjacent costs. Summing gives \(O(J)\).

Along the row the phase of its first cell has horizontal
slope \(L(1-a_{p_y})\) in \(x\). The column slope in \(y\)
is \(L(1-1/a_{q_x})\). Their mean absolute values satisfy
the last bound in (17) by the circle estimate.

Apply Lemma 8 to the last two descriptions of \(u\). In mean
distance on the torus,
\[
                 u=h+O_{L^1}(z),\qquad h=c_0+(\alpha_0 x,\beta_0 y).        \tag{18}
\]
On the set where \(|\alpha-\alpha_0|<1\), of measure
\(1-O(z)\) by (15), the integral of this difference in
absolute value is \(O(z)\). Integrating
\(|\alpha_0|\le|\alpha|+|\alpha-\alpha_0|\) there and doing
the same for \(\beta_0\) gives
\(|\alpha_0|+|\beta_0|\ll z\log(2L)\) by (17).

So far the two slopes are independent. An affine lattice
of the right covolume requires a relation between them.

### 6.4. Recovering the area

The phase \(h\) in (18) proposes the map \(v\mapsto v-h(v/L)\).
Its two multipliers are \(1-\alpha_0/L\) and \(1-\beta_0/L\). The error in their
product is
\[
           -\frac{\alpha_0+(1-\alpha_0/L)\beta_0}{L}.
\]
It will suffice to bound the numerator by \(O(z)\). To detect
this combination we use a vector field on each cell. Its direction
is chosen so that the local multipliers, which are exactly
reciprocal, cancel in the divergence.

Choose a smooth cutoff \(\chi(a_p)\) in the balanced chart branch equal to one near identity, supported inside the branch. Its mean loss is \(O(Z\log(2L)/L^2)\). A bounded dual vector \(\xi\) of \(\Lambda\) with both coordinates bounded away from zero exists uniformly by compactness and product separation. On each cell in unit coordinates take
\[
   \chi(a_p)(1,a_p\xi_1/\xi_2)\sin(2\pi\xi\cdot(u-h)).
\]
Its mean absolute value is \(O(z)\). Across an edge the phase
itself can jump when the minimizing multiplier changes branch.
We estimate the jump of the displayed field. If both cutoffs
vanish the jump is zero. Otherwise, for small adjacent costs,
both multipliers lie on one smooth branch since the support of
\(\chi\) stays away from its ends. By (13) and the phase
identity in Section 6.3 the jump is bounded by a constant times
the sum of the two costs. For larger costs boundedness gives
the same estimate. Each cell has perimeter \(O(1/L)\) in unit
coordinates, so the jumps have total mass \(O(Z/L)=O(z)\).

Inside cells its divergence is
\[
       -2\pi \xi_1\chi(a_p)(\alpha_0+a_p \beta_0)\cos(2\pi\xi\cdot(u-h)).
\]
Indeed \(D_{x,y}u=L(I-M_p)\) on that cell, and
\((1-a_p)+a_p(1-1/a_p)=0\).

Test against a fixed nonnegative interior bump of integral one.
Integration by parts costs \(O(z)\) by the mean bound on the
field and the jump estimate. We may replace \(a_p\) in
\(\alpha_0+a_p \beta_0\) by \(1-\alpha_0/L\) at the same cost. In fact (17),
(18) and the circle estimate give
\[
 |\beta_0|\int\chi(a_p)|1-\alpha_0/L-a_p|
     \ll z\log(2L)\cdot z\log(2L)/L\ll z .
\]
The remaining coefficient is constant. The integral of the
bump times the cutoff and cosine is \(1+O(z)\) by (18) and
the mean cutoff loss. Hence \(\alpha_0+(1-\alpha_0/L)\beta_0=O(z)\). Replacing
the second multiplier by the reciprocal of the first gives
an affine map \(H\) of determinant one with
\(H(v)=v-h(v/L)+O(z)\) on the square, using any fixed lift
of the constant in \(h\).

*From phases to distances.* The candidate lattice is
\(H^{-1}\Lambda\). Consider a successful actual point \(q\)
in a full balanced cell with anchor \(p\). If the anchor cost \(e_p\)
is small, the local match puts \(q\) within \(e_p\) of a site
\(q'\in p+\Lambda_p\). For any \(v\) in this cell,
\[
 H(q)-M_p(q'-p)
    =\omega_p(v)-h(v/L)+(DH-M_p)(q-v)+O(e_p+z)
       \pmod\Lambda .
\]
The subtracted vector on the left belongs to \(\Lambda\) and
\(|q-v|\) is bounded. Thus we can estimate the distance of
\(q\) to \(H^{-1}\Lambda\) by averaging the right side over
this cell, taking torus distance for the phase term. At large
\(e_p\) the covering radius suffices.

There are boundedly many successful points per cell. The
mean phase error is \(O(z)\) by (18), and
\(\int\|DH-M_p\|\ll z\log(2L)/L\) in unit coordinates by the
circle estimate. Cell costs and failed points contribute
\(O(Z)\). Thus the first moment on a slightly smaller square
is \(O(L^2z+Z)=O(LZ)\).

This is the sum of point distances needed in (14). We can
therefore compare fits on overlapping squares before constructing
a matching.

### 6.5. Two paths from each point

We have a first moment on an inner fraction of every rectangle of
bounded shape. We need a square sum all the way to \(U_{30}\).
A single chain of increasing rectangles would charge nearby errors
over and over after squaring. We compare along the two chains
with separated directions in Figure 4. The distance between two charged points
then determines the larger scale up to a constant factor.

![Two chains from the same point. Successive rectangles in each chain overlap. The angular gap separates the chains, so points taken in different chains are separated on the larger of their two scales.](figures/paths.svg)

Fix a first-moment fit \(G\) on a central square of side
comparable to \(L\). On smaller squares restrict \(\mu\),
keeping the original points and their local costs.
Start at each actual point \(p\) in
\(U_{30}\) with a successful local match in the sense of
Section 4.1. Direct the axes into the longer halves of \(U\).
For dyadic \(r_0\le r\le cL\)
use rectangles relative to \(p\) of the two shapes
\[
             r[3/4,9/4]\times r[1/8,5/8],\qquad
             r[1/8,5/8]\times r[3/4,9/4].
\]
Here \(r_0\) is a large fixed constant and \(c\) is small.

In the first family put \(b_r=r(15/8,7/16)\). The segment from
\(b_{r/2}\) to \(b_r\) stays at least \(3r/32\) from the sides
of the rectangle at scale \(r\). Cover it by a bounded chain
of squares of side \(r/8\) centered on the segment.
Thirty equal steps suffice since the centers then move by
\(r/32\) and the inner halves have side \(r/16\). Consecutive
scales meet at \(b_r\). Use the first-moment
estimate on the inner halves, and interchange axes for the
second family.
Write \(m_{jr}\) for the mass in each original rectangle in family \(j\).
For either \(j\),
\[
 \min(1,\operatorname{dist}(p,G))\ll
     Z/L+\mu(B_\infty(p,8r_0))+\sum_r m_{jr}/r .                  \tag{19}
\]
Only a small right side needs proof. Start at \(p\)'s local lattice.
Bounded chaining by (13) from \(p\) to the first square
moves this fit by \(O_{r_0}(\mu(B_\infty(p,8r_0)))\).
All intermediate anchors can be chosen within one, inside the
cost region, since the path points inward. At the first square
take a nearby basis triple of the last local lattice. Its actual partners are in the inner
half for large \(r_0\), and their distances to the first fit
are bounded by the first moment there. Thus the basis test
identifies this lattice with the fit at the same cost. Compare
successive fits by (14), extrapolating to \(p\) a distance \(O(r)\).
At the last scale \(b_r\) has depth comparable to \(L\).
The segment to the center retains this depth, so boundedly
many steps at this scale reach the central fit at cost \(O(Z/L)\). Derivative errors have
an extra inverse scale, so derivative products stay bounded. Composing
gives (19). All intermediate fits may be chosen separately.

Successful anchors pack. Hence the first two terms have
squared sum \(O(Z^2)\), since each charge belongs to boundedly
many of the fixed balls. For the two remaining sums bound the square of their
minimum by their product. A pair of charges at \(u,\,v\) used at scales
\(r\le s\) in opposite families must have \(s\asymp|u-v|\) by
angular separation. Indeed the coordinate along the longer
side at scale \(s\) separates them by at least
\(3s/4-5r/8\ge s/8\). Thus there are boundedly many \(s\).
For each \(r\) the start must lie within \(O(r)\) of the
first charge, giving \(O(r^2)\) possible starts by packing.
Each has weight \(1/(rs)\). Their total weight is
\(O(\sum_{r\le s} r/s)=O(1)\). Exchange the families for the other
order and sum against the two masses. This proves
\[
             \sum_{p\in P\cap U_{30}}\operatorname{dist}(p,G)^2
                  \ll Z^2 ,
\]
using bounded covering radius and charging failures by \(\sum e_p^2\).

The missing-site argument at the start of this section now applies
with squares. Since every minimizer does at least as well as this
central fit on \(U_{30}\), we have proved (12). \(\square\)

## 7. A single lattice for the board

We return to the products used in Section 5. Their supports have
very different aspect ratios. Each supports a lattice fit after
balancing. To compare all of them to the *same* lattice, move
inwards by doubling both distances until one reaches its cap.
Then double the other until we reach the center. Measured from the
starting tile, the weight of each step halves up to the first cap
and stays constant thereafter.

### 7.1. The array of distances

Keep \(m=\lfloor\log_2 A\rfloor\). For the rest of the proof we
use both a disjoint array of rectangles and overlapping smooth
weights on the same scales. A tile \(q\) specifies a corner and
two indices \(i,j\).

Rescale to board sides \(W=2^m,s=A/W\), \(1\le s<2\).
Use inward coordinates at each corner and the tiles
\[
 X=2^i,\quad Y=s2^j,\quad t=i+j\ge0,\quad i\le m-1,\quad j\le-1,
 \qquad R=XY=L^2 .
\]
The associated rectangle is \(I_q=[X/2,X]\times[Y/2,Y]\) in
the inward coordinates, with ties assigned to one rectangle.
The lines \(i=m-1\) and \(j=-1\) are called caps. A tile
reaches the middle in one coordinate on a cap and in both
at their intersection. We use \(R\) for the
product of the scales, \(L=\sqrt R\) for its balanced length and
\(t\) for the level. In *normalized coordinates* divide the two
coordinates by \(X,Y\). In the balanced chart multiply those
normalized coordinates by \(L\). For example a horizontal
displacement \(\delta x\) becomes \(\delta x/X\) in normalized
units and \(Y\delta x/L\) in balanced units. Thus a bound on
\(L\) times the balanced error bounds the area swept out
over height \(Y\).

The rectangles \(I_q\) assign each point at these levels to
one tile. To fit lattices we need overlap. For \(u\ge2\) put
\[
 Q(u)=[X/u,\min(uX,W-X/u)]\times[Y/u,\min(uY,s-Y/u)].
\]

Choose a cutoff \(f_q\), a product of four transitions, equal to one on \(Q(12)\), supported
inside \(Q(16)\), symmetric at caps, of fixed smooth shape with
smooth fourth roots. By (5) on \(Q(24)\) in balanced units
and chart transfer, local costs on \(Q(8)\) are bounded by
\[
      Z_q=K_*\big(D(f_q)_++1/R\big)                                  \tag{20}
\]
in every chart with shorter scale at least a sufficiently
large constant. Here \(K_*\) is a large fixed constant. The
truncations in \(Q(u)=Q_q(u)\) leave fixed relative margins
even at caps. Write \(\mathcal E_q\) for the supremum of the
total local cost at working radius \(R_*\) on \(Q_q(8)\)
over these charts, zero for an empty family. We have
\(\mathcal E_q\le Z_q\). The distinction will matter when we
sum over many tiles, since even a perfect lattice pays
\(K_*/R\) in (20).

The cutoff \(f_q\) measures the quality of a fit. The following
partition weights give an exact sum when we count points. They
are different functions on the same scales.

Use the decreasing smooth cutoff \(\chi\), one through 1 and zero
from 2, strictly decreasing between, with both it and its complement
smooth fourth powers by normalizing flat bumps. At each end use
\(p(2^{-i}x)\), \(p(u)=\chi(u)-\chi(2u)=\chi(u)(1-\chi(2u))\)
through \(i=m-4\). Split the remainder on the open axis equally
between the two caps, using \(i=m-1\). These too are smooth fourth
powers, supported at distances at least \(W/16\). Give endpoints
their indicators at index \(-\infty\). Use the same partition
at scales \(s2^j\) vertically.

For any golden reference \(G\) of closed count \(N\) put
\(\Delta=\sum_P-\sum_{G\cap\mathrm{board}}\). Write \(b_q\)
for \(\Delta\) of each product, zero at the unused indices of the partition. In this sum we
include the levels \(t<0\) and endpoint indicators too. We write
\(b_q^\pm\) for the two nonnegative parts. For
large fixed \(l\) let \(S=\sum_{t\ge l} b_q^+\). Then
\[
 b_q^-\ll 1/R\quad(t\ge l),\qquad
 D(f_q)_++\mathcal E_q+\sup_g|\Delta(g)|
       \ll 1/R+\sum_{q'\sim q} b_{q'}^+\quad(t\ge l+C_0).         \tag{21}
\]

Here \(g\) ranges over tests supported on \(Q_q(8)\) with
\(C^4\) norm at most one in normalized coordinates. Neighbors
are products meeting \(Q_q(16)\), hence at bounded index
distances, including across caps.

For the first inequality compare the weighted lower count with the lattice integral. For the second use
(20), (11) and quadrature for each product, also after multiplication by
\(1-f_q/2\), then for \((f_q\pm g/2)/2\). The neighbors sum
to one on the support of \(f_q\). All root bounds hold and \(C_0\) covers
the index changes.

Below \(l\) the union costs \(O(m)\) in area and lattice count,
by one bounded-area box per first index from 0 up, and one per
corner for smaller indices. Thus (11) and quadrature on the remaining products give
\(N=A+O(m)\) and
\[
 A-n\ll m,\qquad S+\sum_q Z_q\ll_H m.                         \tag{22}
\]
Indeed the actual mass below \(l\) is then also \(O_H(m)\).
At bounded \(t\) the tile tests charge boundedly many products at
comparable distances with bounded multiplicity. Applying the lower
count on subboards gives logarithmic loss there too, and for
\(n\le A\) also the upper count by decomposing the complement.

### 7.2. A sum over nested windows

We will later have to identify the lattice seen in a small window
with the lattice on the board. The following observation avoids
charging the mass in the first window at every enlargement. Starting
at a center \(z\), double one radius at a time and charge just the
new annulus.

Let \(d_x,d_y\) be the distances from \(z\) to the nearer
sides. At horizontal scale \(a\le d_x\) use an even cutoff
about \(z\), one through radius \(11a/12\) and zero from
\(15a/16\). Keep the transition fixed under dilation, with
smooth fourth roots for it and its complement. Double from
\(a_x\) to the last scale allowed by \(d_x\). Write the final
cutoff as the initial one plus the successive differences.
Do the same vertically starting at \(a_y\), with \(a_xa_y\)
sufficiently large.

Choose the tile \(q\) in the nearer corner with
\(X\in[d_x/4,d_x/2]\), \(Y\in[d_y/4,d_y/2]\). For all products
\(g\) of the terms in the two expansions we have
\[
             \sum_g D(g)_+\ll D(f_q)_++1/(a_xa_y).              \tag{23}
\]
Indeed each difference has disjoint transitions and hence
a smooth fourth root. In each product's balanced chart (11)
bounds its negative part by the reciprocal of its area scale.
These reciprocals sum to \(O(1/(a_xa_y))\). The sum of the
products is the final cutoff \(f_{\rm end}\), supported in
\(Q_q(12)\) since the horizontal distances there are at
least \(d_x/16\) from both sides and at most \(2d_x\) from the
nearer chosen side, and similarly in \(y\). Apply (11) also
to \(f_q-f_{\rm end}/2\) to conclude.

There is an overlapping chain of rectangles behind this sum.
Toward the nearer side, mark the radii where the successive
cutoffs equal \(1/2\). The interval from the center to the
first mark belongs to the initial cutoff, and each subsequent
interval to the difference of the two corresponding cutoffs.
Each assigned function is at least \(1/2\) there and bounded
below on a small relative enlargement. Taking products along
a path that advances one mark at a time gives buffered patches
of comparable successive scales. Each uses a different term
of (23).

### 7.3. Identifying the central lattice

At each tile of sufficiently large level choose the minimizer in
Proposition 7 on \(Q(8)\), after balancing. Its cost input is at
most \(Z_q\). The estimate covers \(Q(5)\), and a sufficiently small
\(Z_q\) forces every point and site there to be paired.

The quantity \(Z_q\) controls the fit made on one tile. We
now need the accumulated error \(V_q\) in replacing that fit
by the one chosen at the center. Increase both indices to the
first cap and then the remaining index.
Adjacent \(Q(5)\)'s overlap on a buffered square of comparable
scale in either chart, including at the caps.

At the intersection of the caps the central rectangles coincide
for the four choices of corner. Use one minimizer \(G\) there,
in both axis orders. Indeed the balanced charts agree up to
reflections and interchange of axes, and \(Z=O_H(m)\) by (22)
while the balanced side is of order \(\sqrt A\). Keep this
\(G\) in all signed counts from now on. Write \(q_\ell\) for the diagonal
path from a tile \(q\) through its first cap at step
\(k_q=\min(m-1-i,-1-j)\). Put
\[
 V_q=\sum_{0\le\ell<k_q} 2^{-\ell}Z_{q_\ell}
                 +2^{-k_q}\sum_{\rm caps}Z.
\]
For example, in fractions of the board sides the path
\((X/W,Y/s)\) might be
\[
 (1/16,1/32)\ \to\ (1/8,1/16)\ \to\ (1/4,1/8)\
      \to\ (1/2,1/4)\ \to\ (1/2,1/2).
\]
Here \(k_q=3\). The first three costs have weights
\(1,1/2,1/4\). At the fourth tile only one scale can still
grow, so we allow weight \(1/8\) for the entire cap sum.

The cap sum may omit levels below the starting \(t\), since
levels only increase. Continue the indexing \(q_\ell\) along
the caps to the center, writing \(X_\ell,Y_\ell,L_\ell,Z_\ell\)
for the scales and costs on this path. Put
\[
  w_\ell=\max(X/X_\ell,Y/Y_\ell)=2^{-\min(\ell,k_q)} .
\]
Then \(\sum_\ell w_\ell Z_\ell\le V_q\) and
\(Z_\ell/L_\ell\le V_q/L\). Assume \(V_q/L\) sufficiently
small. Omissions in (12) then cost \(O(Z_\ell^2)\ll L_\ell Z_\ell\).
Thus the first moments including omissions allow us to compare
each successive pair by (14).

At step \(\ell\) put \(J_\ell=Z_\ell+Z_{\ell+1}\).
In board coordinates (14) bounds the two components of motion
on the starting tile and its buffer by
\(O(J_\ell/Y_\ell)\) and \(O(J_\ell/X_\ell)\). Indeed the
starting region lies within a fixed enlargement of the overlap
in the chart of that step. In the starting balanced chart this
costs \(O(w_\ell J_\ell/L)\). The derivative is diagonal, so
changing charts leaves its error \(O(J_\ell/L_\ell^2)\)
unchanged. Since \(w_\ell\le2w_{\ell+1}\), we have
\(\sum_\ell w_\ell J_\ell\le3V_q\). The derivative errors sum
to \(O(V_q/L^2)\) by \(L^2/L_\ell^2\le w_\ell\), so the
derivative products stay bounded.
Composing in either direction therefore moves the starting
region by \(O(V_q/L)\) in its balanced chart.

When \(V_q\) is small, the starting fit is full on \(Q(5)\).
Transfer its sites to \(G\). The margin gives full coverage
on \(Q(4)\) in both directions. The added displacement has
square sum \(O(V_q^2)\) over \(O(L^2)\) sites, so (12) gives
the same square sum bound for the transferred pairs and
first moment \(O(LV_q)\).

For comparison up to the edge write \(H_0=\sum_{\rm caps}Z\)
and \(g=g_0+\lceil\log_2(2+H_0)\rceil\).
Call \(q\) clear for \(k_q\ge g\) and \(V_q\le\tau\), with \(\tau\)
small and \(g_0\) large so the cap term is at most \(\tau/2\).
A clear tile therefore has a full pairing with the central lattice,
and the contribution from its final steps along the caps is small
even before testing the costs on the diagonal.

### 7.4. Opposite supports of an empty rectangle

A small square sum still allows a few sites to move farther than
all the others. We shall improve the maximum by following a
sequence of empty rectangles. The step uses just the three known
supports of such a rectangle. We give it also in the form needed
when the fourth support lies close to a side of the board.

Write \(\theta=\phi^{-1},\ \alpha=\theta^2\). In the unit model
\[
  (\alpha,0)+p'(-\alpha,\theta)+q'(\theta,\alpha)
\]
the closed rectangle \([0,1]\times[-\theta,1+\theta]\) contains
just \(q'=0,1,\ p'=q'-1,q',q'+1\), by inversion. Thus the unit
square with a small buffer has just its four supports. In its
open horizontal projection the bottom and top are consecutive,
flanked by gaps \(\theta\) on both sides. By translation, scaling
and golden symmetry we have such boxes of area \(C\) at any prescribed
support, with heights in ratio \(\phi\) and alternating transverse
offsets \(\pm\phi^{-3}\) in side units.

Let \(u\) be the coordinate in which we wish to estimate the
error, and \(z\) the transverse coordinate. Use a golden rectangle
of extent \(h\) along \(u\) and width \(w=C/h\) along \(z\).
Assume we know actual partners of the upper and two lateral
supports, with the upper partner strictly between the two lateral
projections. From the
actual upper support use the first strictly lower actual
ordinate in the open \(z\) projection between the actual lateral
supports, stopping at the board edge if necessary. Reverse
for the lower start. For the \(u\) errors \(e\) and \(e_*\) of start
and stop relative to their ideal supports, both signed
outwards from the starting side, one has
\[
 e-e_*\le -h\,\Delta w/(w+\Delta w)
\]
by the area bound for positive perturbed width, with \(\Delta w=\delta z_{\rm right}-\delta z_{\rm left}\).
Under full pairing with small relative errors on a buffered
box the stop is the opposite partner by reverse coverage.
Thus \(e\le e_{\rm opp}+O(w^{-2})|\Delta w|\).

### 7.5. From a square sum to a maximum

Walk from support to opposite support keeping the initial error sign
and role. In area coordinates the loss is bounded by the sum of
the lateral \(z\) errors times \(O(w^{-2})\). The \(u\) coordinate moves
strictly monotonically and \(z\) by \(\pm\phi^{-3}w\), with sign
chosen by parity.

On a full fit at scale \(L\) with physical displacements \(v\) satisfying
\(L\max |v|\le B\), we get on fixed inner fractions
\[
                  L\max|v|\ll_B L^{-1}\sum |v|.
\]
For large \(L\) use two successive widths in \([cL,\phi^2cL]\)
and step toward the initial \(z\) for \(n_0=\lfloor(cL)^2\rfloor\)
steps. For \(c\) small depending on \(B\) and the margins,
the boxes stay within \(O(cL)\) of the start. Even on the short
side the relative error is at most \(B\phi^2c/C\). For each width
the two lateral sites are fixed translates of the starting site
of a step. Monotonicity therefore bounds their reuse by four.
Write \(e_i\) for the signed component at the \(i\)-th site.
Averaging the step inequality
of Section 7.4 over stopping times gives
\[
 |e_0|\le n_0^{-1}\sum_{i=1}^{n_0} |e_i|+
            O((cL)^{-2})\sum_{\rm lateral}|v|
        \ll_B L^{-2}\sum |v|.
\]
Here the initial role makes \(e_0\ge0\). Exchange axes for the
other component. Bounded \(L\) is immediate.

For \(\epsilon=(\sum|v|^2)^{1/2}\) small we obtain
\(L\max|v|\ll\epsilon\) on fixed inner fractions without
assuming a bound \(B\) in advance. Maximize
\(M=d|v|\) over ideal endpoints at distance \(d\) from the
boundary. For bounded \(d\) we already have \(M\ll\epsilon\).
Otherwise take a square of side \(\ell=d/(1+M)\) centered at
the maximizing site. For every pair meeting it by either endpoint,
the ideal endpoint has depth at least \(d/2-\epsilon\ge d/3\).
Thus \(\ell\max|v|\le3\) there. Since
\(1/\ell\le1/d+\epsilon\), packing gives \(O(\ell^2)\) pairs.
The preceding estimate and Cauchy-Schwarz give
\[
          M/(1+M)\ll \ell^{-1}\sum_{\rm square}|v|\ll\epsilon .
\]
Hence \(M\ll\epsilon\). On a fixed inner fraction either
endpoint gives ideal depth comparable to \(L\).

Apply this to the transferred pairing on \(Q(4)\) in
Section 7.3, where \(\epsilon\ll V_q\) for a clear tile.
Thus with displacement \(u\) in normalized coordinates,
\[
                 R\max|u|\ll V_q                                  \tag{24}
\]
on \(Q(5/2)\). For any fit of Proposition 7 with small cost
\(Z\), (12) gives the same estimate with \(Z\) on fixed
inner fractions in the corresponding units. More generally
take any full fit through \(Q(4)\) at small fixed physical tolerance.
If \(\eta=\sum|u|+1/R\) is small in normalized coordinates, the
right side can be replaced by \(O(\eta)\). A smooth fourth power
supported inside \(Q(4)\), one on \(Q(7/2)\), has discrepancy
\(O(\eta)\) by pairing, Lipschitz continuity and lattice quadrature.
Thus (11) gives a fit of small cost through \(Q(3)\) with combined physical
error sum \(O(L\eta)\). By (14) its reference moves by \(O(\eta/L)\).
Apply (12) and the maximum estimate, identifying partners by separation.

## 8. Counting the points next to the sides

The remaining uncertainty has a sign. A site of \(G\) just outside
the board is harmless for an upper bound on \(N\). A site just
inside needs an actual point to account for it. Even an excellent
fit at a fixed positive distance from the edge will not decide this.

We use the comparison of opposite supports twice. First, for each
site near a side, go down from a high support whose partner is
known. The stopping point need only be high enough to be inside
the board. It might still be much too high. The second use controls
this upward error by passing any excessive delay to an earlier
site. We shall keep track of the actual points left over after the
first assignment, since such a point can interrupt the second one.

We want \(n-N\ge-O(1)\). A bounded loss on each of order
\(m\) strips would give only the estimate we already have.
To see what must be summed, we first write \(n-N\) exactly
and keep the absolute values of its terms as well.

### 8.1. A height at which to start

*One strip and its weight.* Fix a large integer \(l\) as in
(21). In the inward coordinates at a corner use \(x\) along
the side and \(y\) perpendicular to it. For the other side
use \((Wy/s,sx/W)\), so the board still has sides \(W,s\).
A product has tangential indices \(k=i,\ k'=m+j\) in the two
orientations, hence \(t=k+k'-m\). An endpoint indicator
has index \(-\infty\).

Choose an integer \(m/3\le h\le2m/3\). Call a strip active
when \(k\ge h+l\) in the first orientation or \(k'\ge m-h+l\)
in the second. In either orientation use \(k\) for its own
tangential index. Multiply the tangential coordinate by
\(2^{-k}\) and the perpendicular one by \(2^k\). In these
*strip units*, again denoted by \(x,y\), a tile of level \(t\)
has scales \(1,s2^t\).

For an active strip, summing the products through level \(\nu\),
including the side, telescopes to the test
\[
        F_{k,\nu}=p(x)\chi(y/T),\qquad T=s2^\nu ,
        \qquad l-1\le\nu\le m/100 .
\]
Use the cap factor or zero at missing tangential indices.
The perpendicular index is still below the cap range since
\(k\ge m/3\). Each \(\Delta(F_{k,\nu})\) is bounded below by
a negative constant by packing below \(l\) and (21) thereafter.

*The two counts.* Below \(l\) the two orientations cannot
both be active, since that would give \(t\ge2l\). Products
with neither index active fit in four boxes of bounded area
with sides \(O_l(2^h),O_l(2^{-h})\). Thus the partition gives
\[
       n-N=\sum_{t\ge l} b_q+
             \sum_{\rm active}\Delta(F_{k,l-1})+b_0 ,
\]
where \(b_0\) combines the remaining products below \(l\).
Write \(V\) for the sum of absolute values, one per test and
one for the residual group. It depends on the split \(h\) but
always dominates \(S=\sum_{t\ge l} b_q^+\).

We shall temporarily raise the strip cutoff to \(T\). If
\(D\) strips are discarded and the first assignment leaves
weight \(U\) unused, (29) will bound \(U\) by \(n-N\) plus
the cost of the discards and overlaps. The second comparison
will bound the negative parts in the exact identity by
\(O(1+D+U)\). This will control \(V\), since \(V-(n-N)\)
is twice their sum.

*Choosing the split and height together.* A useful height must satisfy two requirements. Few products should
be counted twice, and the band where the walk starts should consist
of clear tiles. We can select for both at once by making the
trials disjoint in the tangential index for the first test
and in the level for the second.

For these high starts, keep only cap levels \(t\ge l+C_0\) in both
\(H_0\) and the cap term of \(V_q\), as allowed in Section 7.3.
Then \(H_0\ll1+S\) by (21).
Try \(J\) disjoint integer intervals \([h,h+\nu]\subset[m/3,2m/3]\)
of lengths \(\nu=\lfloor m16^{-j-1}\rfloor,\ 1\le j\le J\).
For each trial we charge two kinds of loss. Charge positive
products counted twice through \(\nu\) and active
strips outside the last \(g+10\) positions failing
\[
                i=k,\qquad \nu/2\le t\le6\nu
                 \quad\Longrightarrow\quad\text{clear}.          \tag{25}
\]
Duplicates have \(t\ge2l,\ h\le k\le h+\nu\). Use the first
orientation for \(k\) in this duplicate count. The intervals
fit for large \(m\) since \(\sum\nu\le m/240\) and \(J\)
is fixed. The bands
in (25) are disjoint across trials and stay far from the
perpendicular cap. Each failure uses at least
\(\tau/2\) of off-cap terms in \(V_q\), whose sum over all trials
is \(O(1+S)\) by (21), geometric weights and injectivity at each
shift. All these levels exceed \(c_Jm\). Choose the cheapest
trial. Levels above \(\nu\) cost \(O(m2^{-\nu})\) in negative parts, hence
\[
 n-N\ge\sum_{\rm active}\Delta(F_{k,\nu})-O(1+S/J).                  \tag{26}
\]

A second exclusion concerns the position of the ideal lattice
relative to the side itself. We need some room below a low site
to absorb the error of the stopping test. The allowed error
decreases with the number of strips still available for the walk.

Remove the last \(g+10\) positions in each list and those
failing (25). Split remaining runs
into blocks of \(\lfloor \nu/10\rfloor\) strips with a possible shorter last block. For a block
ending at \(b\) put \(a=b-k\). This is the number of further
strips available for a walk from position \(k\). Drop the last \(B_0\) strips and any
strip with a site of the infinite lattice \(G\) in
\[
      1/4\le x\le4,\qquad |y|\le\sigma=K2^{-a}
\]
in strip units, with \(K\) large fixed and then \(B_0\) large so
\(\sigma\le1\) on the rest. In board coordinates this entire
block tests inside \([0,4\cdot2^b]\times[-K2^{-b},K2^{-b}]\).
Packing costs boundedly many sites, each tested at most five times.
The number of blocks before these drops is
\(O_J(1)+O(g+S/J)\), since the trials left \(O(m)\)
positions, \(\nu\gg_J m\), and every interruption creates at
most one new run. Each nonempty block contributes at least
one drop and has \(\sum 2^{-a}\le2\).
Thus for the total \(D\) removed or dropped
\[
  D+\sum_{\rm kept}2^{-a}\le O(\log(2+S)+S/J)+O_J(1).             \tag{27}
\]
Only the additive constant depends on \(J\).

### 8.2. Finding distinct partners

In the chosen strip units the tangential coordinate is of order
one. The inward coordinate ranges up to the height \(T=s2^\nu\)
and beyond. In the following walk a displacement in one coordinate
will be bounded in terms of relative errors in the other.

*Walking from one scale to another.* Let \(u\) denote the
coordinate whose error we wish to estimate and \(z>0\) the
coordinate in which we advance. Suppose a full pairing satisfies
\(z|\delta u|\le K_1\) and \(|\delta z|\le\rho z\) on a region
containing the boxes below with fixed relative buffers. Fix
\(c>0\) small in terms of \(K_1\), then take \(\rho\) small
in terms of \(c\). From \(z=z_0\) to \(z\ge Z>z_0\) this gives
\[
           |\delta u_0|\ll Z^{-1}+\rho/z_0 .
\]
Indeed use the sign of the initial \(u\) error and choose the
parity that increases \(z\). At each step a width
\(w\in[cz,\phi^2cz]\) of that parity is available. The height is
\(C/w\), so the relative errors on the box are \(O(cK_1)\)
in \(u\) and \(O(\rho/c)\) in \(z\). Section 7.4 bounds the
loss by \(O(\rho/z)\). The increase in \(z\) is
\(\phi^{-3}w\). Each doubling thus takes a bounded number
of steps, with total \(u\) travel \(O(1/z_0)\) over the whole
walk. The loss is \(O(\rho/z_0)\) and the final error is at
most \(K_1/Z\).

*Two walks in a kept strip.* For sites of \(G\) write
\(\delta x,\delta y\) for the actual coordinates minus the
ideal ones in strip units. We claim
\[
 |\delta y|\ll2^{-a},\qquad |\delta x|\ll2^{-a}/y^2
 \qquad(.47\le x\le2.2,\ T/20\le y\le4T^2).
\]
To see the range available for the walks, use columns \(k\)
through \(b\), including the subsequent drops, and heights from
\(T/100\) to \(4T^4 2^a\). The part of column \(i\) at level \(t\)
has scales \(2^{i-k},s2^{t+k-i}\) in these units. Thus at
height \(y\) we use \(t=\log_2(y/s)+i-k+O(1)\). In the
original strip units \(\log_2(y/s)\le4\nu+a+O(1)\), while
\(i-k\le a\) accounts for the change of column. Thus
\(\nu-O(1)\le t\le4\nu+2a+O(1)\), strictly inside (25)
since \(a\le\nu/10\). The enlargements \(Q_q(5/2)\) in (24)
include the required buffers, with
\(y|\delta x|+x|\delta y|\ll1\). Adjacent fits agree by
separation.

First advance in \(x\) to \(2^a\). Starting at height \(y\)
the vertical drift is bounded, so the relative horizontal
error along the walk is \(O(1/y)\). This gives
\[
           |\delta y|\ll2^{-a}+1/y\ll2^{-a}.
\]
This horizontal walk is available at *every* height from
\(T/40\) to \(2T^4 2^a\) and on a slightly wider \(x\) interval.

Now advance in \(y\) from the original point to \(T^4 2^a\).
The horizontal drift is \(O(1/T)\). Thus we may use the first
estimate throughout, including on the lateral supports.
The relative vertical error is \(O(2^{-a}/y)\) with \(y\)
the starting height. The walk bound gives
\[
           |\delta x|\ll2^{-a}(T^{-4}+y^{-2}),
\]
as claimed.

The two walks give a much smaller horizontal error than a
single local fit. We need this precision when we descend by
a distance of order \(T^2\) in a box of width of order \(T^{-2}\).

*Descending to the side.* Keep these partners for all
positive-weight sites above \(T/10\).

At each lower site use a golden box with bottom there and
common height in \([T^2,\phi T^2]\). Start at the actual top
between the actual sides. These three supports have height
\(\asymp T^2\), so their vertical and horizontal errors are
\(O(2^{-a})\) and \(O(2^{-a}/T^4)\). The width is
\(\asymp T^{-2}\). Thus Section 7.4 places the stop at least
at the ideal bottom minus \(O(2^{-a})\), a loss at most
\(\sigma/100\) for large \(K\). The exclusion in Section 8.1
puts this stop strictly above the side.

If the stop lies at or above \(T/20\), reverse coverage gives its
label. The preceding estimates hold with room down to \(T/40\)
by the same walks. In particular the horizontal error of such
a label is \(O(2^{-a}/T^2)\), small compared with the width
for large \(B_0\). Its vertical error is small compared with
the height. Thus the label lies in a small enlargement of
the box, containing just the four supports by Section 7.4.
The open lateral interval and the strict descent exclude the
three known partners. This leaves the bottom partner.

Below \(T/20\) no point already assigned from above \(T/10\)
can occur. Choose any witness at the stop in this case. The low labels have heights in \([0,T/10]\),
so their horizontal separation is \(\gg 1/T\). Their projections
of length \(O(T^{-2})\) are disjoint.
Thus for every pair with either height at most \(T/5\) we have
\[
             |\delta x|\ll T^{-2},\qquad \delta y\ge-\sigma/100.    \tag{28}
\]
Write \(U\) for the sum of the strip weights of actual points
not used by this assignment, summed over the retained strips.
The assignment is made separately in each strip, including
actual points on the side in the unused weight. It need only be
injective within that strip, because (26) sums weights. On its
\(O(T)\) positive-weight sites the horizontal factor changes by
\(O(T^{-2})\) per site. The vertical factor is one below \(T\),
and its derivative is \(O(1/T)\). Only high partners enter its
transition, with vertical error \(O(2^{-a})\). Thus
\(\Delta(F_{k,\nu})\) is at least the unused weight there minus
\(O(T^{-1}+2^{-a})\). Each discarded strip costs at most a
constant in negative part. Each block has at least one drop,
so \(\sum_{\rm kept}2^{-a}\le2D\). Sum using (26) and
\(m/T=O_J(1)\) to obtain
\[
                 n-N\ge U-O(1+D+S/J).                              \tag{29}
\]

The bound (29) measures how many interruptions we must allow in
the next step. It has so far required only the lower bound on
the vertical displacement in (28).

### 8.3. Why a partner cannot stay too high

Take \(Q=2^{\nu/10}\). Cut blocks at drops and at any strip with
an unused actual point below \(5Q^4\) at \(.60\le x\le1.75\). This costs \(O(B)\) strips, \(B=1+D+U\),
since \(p\) is bounded below there. In remaining strips all such
points come from (28) with labels below \(6Q^4\).

*Return to the side.* In each of these strips we have an
injection from the low labels, the one-sided bounds (28)
and a label for every low actual point, including side points.
We claim that \(|\delta y|\ll1\) for \(0<y\le Q^4\) and
\(.65\le x\le1.60\). This is the
first upper bound we need on how high a low partner can be.

Write \(y\) for the label height and \(y'\) for the height of
its partner. The *delay* is \(y'/(1+1/T)-y\). The compression
ensures a strict area inequality. In a golden projection of height
\(h\le2Q^4\) trim twice the horizontal bound in (28) at both ends.
Every test of length \(h\) in the compressed coordinates below
\(4Q^4\) contains a witness, since its area in the original
coordinates is at least \((C-O(h/T^2))(1+1/T)>C\).

Such a witness has actual height below \(5Q^4\), so it has a label
by the exclusion of unused points. Trimming puts this label strictly
between the ideal sides by (28). Compression changes the height of
the witness by \(O(Q^4/T)=o(\sigma)\). We need no such estimate
for the partner whose delay we are testing. Section 7.4 gives
the heights of the immediate neighbors of either support in this
projection.

In each strip choose a large \(H_1\) in the golden progression
of Section 7.4, within a fixed interval of ratio \(\phi\).
Recall \(\theta=1/\phi\). Suppose a delay exceeds \(H_1\). We show that this is impossible
low down, and that higher up such a delay forces another one at
a geometrically smaller label height.

* If \(y<\phi^2 H_1\), use the smallest golden \(h\ge H_1\)
  strictly above \(y\). The three choices \(H_1,\phi H_1,
  \phi^2 H_1\) have gaps at most \(H_1\), so \(h-y\le H_1\). Put the label at
  the bottom of the box for \(y<\theta h\), and at the top
  otherwise. Its predecessor in the projection has height
  \(y-\theta h\) or \(y-h\), respectively, both negative.
  Its successor has height \(y+h\) or \(y+\theta h\), at least
  \(\min(h+\sigma,2\theta h)\) since drops excluded \(y\le\sigma\).
  The delayed partner is above \(h\) and (28) keeps every later
  partner above \(h\) too. There is no witness in \((0,h)\).
* Otherwise put the label at the top of the largest golden
  \(h\le y\). Here \(\phi^2 H_1\) itself is available,
  so \(h\ge\phi^2 H_1\). Test \((y-h+H_1,y+H_1)\). The delayed partner is
  too high and later labels cannot enter since
  \(\theta h\ge\phi H_1\). A witness therefore has a label at
  height at most \(y-h<\theta^2y\). Its compressed height
  exceeds the lower end \(y-h+H_1\) of the test, so its
  delay also exceeds \(H_1\).

The descent terminates because the labels form a locally finite
set. The projections travel \(O(1/H_1)\) by geometric summation,
so taking \(H_1\) large keeps them in \([.60,1.75]\).

We now have both directions of coverage for
\(.7\le x\le1.5\) below \(Q^3\), with room for buffers. Every such label has its assigned partner
within \(O(1)\) vertically. Every such actual point was used,
with label height bounded above by its own height plus
\(\sigma/100\), so the delay bound applies to that label too.
In two neighboring strips the units differ by a factor two.
If the same point had two labels, their differences in one chart
would be \(O(T^{-2})\) horizontally and \(O(1)\) vertically,
contrary to product separation. Conversely both partners proposed
for a label on a buffered overlap are covered on either side.
Uniqueness of the label and injectivity give the same partner.

*Reducing the remaining error.* Write \(b'\) for the last
index of a run after the cuts, possibly earlier than the
original block end \(b\). Omit twenty strips at each end
for use as buffers. With \(\epsilon=2^{k-b'}\) we have
\(\sum\sqrt\epsilon\ll B\) and
\[
 |\delta x|\ll T^{-2},\qquad |\delta y|\ll\epsilon
 \quad(1/32\le x\le32,\ Y_0\le y\le Q)                             \tag{30}
\]
with both endpoints covered on inner buffers, for large fixed
\(Y_0\). Walk right to \(2^{b'-k-10}\) using
\(|\delta x|\ll x/T^2,\ |\delta y|\ll1/x\) throughout.
Indeed the dyadic dilates of \([.7,1.5]\) overlap.
Passing to strip \(k+j\) divides \(x\) by \(2^j\) and multiplies
\(y\) by \(2^j\). The intervening heights are \(O(Q^2)\)
in their strips since \(2^{b'-k}\le Q\) and the vertical
drift is bounded. The twenty omitted positions on each end
supply the lateral margins. Apply the walk estimate of Section 8.2
with \(z=x,\ \rho=O(T^{-2})\). Its final error is \(O(2^{k-b'})\)
and its loss \(O(T^{-2})\). Choosing \(Y_0\) larger than the drift
keeps all the boxes above the side.

### 8.4. Combining the two counts

Return to the exact identity in Section 8.1 at the fixed
cutoff \(l-1\). Choose \(s2^{l-1}\) well above \(Y_0\) and
the bounded delay near the side. These constants came from
the walks and can be fixed independently of \(l\) and \(J\).
Recall that \(B=1+D+U\) bounds the number of interrupted
strips up to a constant. For large fixed \(l\) and \(t_*=l+C_0\),
\[
 V\le n-N+O(B),\qquad
 \sum_{t\ge t_*}(\mathcal E_q+\sup_g|\Delta(g)|)\ll S+B.                    \tag{31}
\]
For the first inequality it suffices to sum negative parts, since
\(V-(n-N)\) is twice their sum. For the second we need only
sum the costs once per tile. Assign a tile to the first active
index if available, otherwise to the second. There are boundedly
many exceptions with neither, since both indices are below their
activation thresholds and \(t\ge l\). At each level a given strip
receives at most one tile per corner and orientation.

*Interrupted strips.* On each, the reciprocal areas for
\(t\ge l\) sum to \(O(1)\). This bounds the negative parts by
(21), and the costs in (31) up to positive neighbor terms.
Packing gives the lower bound for each bottom test and the
residual group. Including the exceptional tiles gives \(O(B)\)
apart from the neighbor terms.

*Uninterrupted strips.* Below \(Y_0\) use the bounded delay
and the coverage in both directions from Section 8.3. In strip
\(k\) the intervals \(2^j[.7,1.5]\) for \(j=-1,0,1\) cover
the support \([1/2,2]\) of \(p\) with room to spare. The
assignments from strips \(k+j\) agree on the overlaps. If
either partner lies below \(Y_0\), both stay below the transition
of \(F_{k,l-1}\), so only the horizontal factor changes.
At the transition (30) applies. Thus
\(|\Delta(F_{k,l-1})|\ll\epsilon\) by differentiation and the
bounded number of pairs meeting the support of \(F_{k,l-1}\).

For \(l\le t\le\log_2 Q-6\), (30)
on buffered \(Q_q(16)\) gives balanced errors
\(O(\epsilon/\sqrt R)\), since the scales in strip units are
\(1,R\) and \(R/T^2\ll\epsilon\). In normalized units this
is \(O(\epsilon/R)\) per pair. Summing over \(O(R)\) pairs
gives \(|b_q|+\sup_g|\Delta(g)|\ll\epsilon\).

All allowed horizontal
stretches lie between 1 and \(R\). Thus the errors in every such
chart are \(O(R/T^2+\epsilon)=O(\epsilon)\). Centering at partners
within the buffer costs \(O(\epsilon)\) per site, using failure
if needed. Hence \(\mathcal E_q\ll R\epsilon\). Taking the better bound
here or in (21), beyond neighbor charges the sum per strip is at most
\[
 O\left(Q^{-1}+\sum_{t\ge l}\min(2^{-t},2^t\epsilon)\right)
                   \ll\sqrt\epsilon .
\]
Indeed split at \(2^t=\epsilon^{-1/2}\) and use
\(Q^{-1}\le\epsilon\) since \(2^{b'-k}\le Q\).
Each positive neighbor term in (21) occurs boundedly often and
so contributes \(O(S)\) in total to the second inequality.
The negative parts themselves require no neighbor term by the
first inequality of (21). On each uninterrupted run
\(\sum_k 2^{(k-b')/2}=O(1)\). There are \(O(B)\) runs, which
proves (31).

*Absorbing the losses.* Write \(d_*=n-N\). By (27)
and \(S\le V\), for any fixed \(\eta>0\) we can take \(J\)
large so that \(D+S/J\le\eta V+O_\eta(1)\). Decrease \(\eta\)
by fixed factors as needed. The first assignment (29) and the
return estimate (31) now give
\[
 U\le d_*+\eta V+O_\eta(1),\qquad
 V\le d_*+K U+\eta V+O_\eta(1),
\]
with \(K\) independent of the number of trials. Substitution
gives
\[
           (1-(K+1)\eta)V\le (K+1)d_*+O_\eta(1).
\]
Choose \((K+1)\eta<1/2\). This controls \(V\), hence \(U,D\)
and \(S\). Using (31) again gives, with \(E=1+(n-N)_+\),
\[
 n-N\ge c\left(V+U+D+
           \sum_{t\ge t_*}(\mathcal E_q+\sup_g|\Delta(g)|)\right)-O(1).     \tag{32}
\]
Choose one admissible chart per tile at \(t\ge t_*\) and use
near-minimal matches. For \(A\ge A_n-b\) with \(b\) fixed, only
\(O_b(1)\) occurrences \((q,p)\) with \(p\in Q_q(8)\) can fail.
Indeed \(A\le A_N\) and (9) give \(n-N\le\sqrt5 b\), and each
failure costs one. The bound is uniform in the choice of charts.
The exceptional anchors may depend on that choice.

With \(K_0\) large,
\[
 M=\sum_q(D(f_q)-K_0/R_q)_+\ll V,\qquad
 \sum_{\mathcal F}D(f_q)_+\le M+K_0\sum_{\mathcal F}1/R_q           \tag{33}
\]
for every family. Use (21) above \(t_*\). At bounded levels
cover each test by the products or groups in the identity meeting
its support. Their lattice masses are bounded, absorbed by
\(K_0/R_q\), and each group meets boundedly many such tests by
comparability of distances.

### 8.5. The comparison at the same size

Dropping the nonnegative terms in (32) proves \(N\le n+O_H(1)\).
Apply this on an optimal board of area \(C/D_n\), where \(H=0\)
is admissible since \(A_n\ge n\). Section 5.5 proves Theorem 2.
In particular \(h_n=s_n+O(1)\). The upper bound and the peak
sections in Section 5.4 give the missing upper bound and limsup
in Theorem 1. \(\square\)

## 9. Counting in a smaller rectangle

We have chosen \(G\) on the entire board. One could repeat the
proof in each smaller window, but that would allow the lattice to
change with the question. We instead transport the window's central
fit to \(G\) through the nested cutoffs of Section 7.2. The motion
can cost area of order \(E\). Since the identifying map preserves
area, only the discrepancy in the exchanged rectangles remains.

### 9.1. A uniform estimate for every window

Assume \(n\le A+H\log A\) as in Theorem 3. Keep \(G\) and \(E\) from (32).
Balance any subrectangle \(B\) to a square of side \(L\ge C_1 E\).
Its central fit costs \(O(E)\) and identifies with \(G\) by a
diagonal affine map of determinant one moving \(B\) by \(O(E/L)\).

Start (23) at the center of \(B\) with \(a_x=a_y=L/2\).
Follow its chain of patches to the tile \(q\). By (11), (23)
and (33) their balanced costs sum to \(O(E)\). The first patch
overlaps the prescribed central one on a fixed fraction. So does
the last with \(Q_q(5)\). Indeed three quarters of the last
horizontal marked radius lies well within the last interval
and leaves distance between \(.29d_x\) and \(.66d_x\) to the
chosen side. The same holds vertically.

From \(q\) follow the usual path to \(G\). Its costs sum to
\(O(E)\) by (33) since the areas at least double at every step.
By (14) a step at scales \(u,\,v\) of cost \(J\) moves \(B\) by
\(O(J/v,J/u)\) with derivative error \(O(J/(uv))\). Composition
suffices since \(\sum J\ll E\) by (32),(33).

Use \(B\)'s own array and assignments but the same \(G\). With
\(\mathcal C_G(B)\) denoting the excess \(M\) of (33) plus the sum of local
costs and test errors in (32), all computed inside \(B\), for arbitrary side conventions and sizes
\[
          \mathcal C_G(B)\le c_1\Delta(B)+c_2\log(2+E).           \tag{34}
\]
Indeed (21) and the partition proof of (22) give this with
\(\log(2+|B|)\) instead, sufficient for \(L<C_1 E\) or
\(\Delta(B)\ge\log(2+|B|)\). Otherwise the section estimate
allows (32),(33) on \(B\). Removing side points preserves the area bound.
Pull \(B\) back by the identification above. Areas cancel and
the difference consists of boundedly many rectangles of area
\(O(E)\), costing \(O(\log(2+E))\) by the section estimate.
Replacing \(B\)'s reference by \(G\) costs per smooth test
\[
                 O\left(\min(2^{-t},E2^{-d})\right)
\]
by quadrature or summing movements on \(O(R)\) sites with
derivatives \(O(1/X+1/Y)\), since \(\max(X,Y)=L2^{-d-1}\)
at distance \(d\) from the nearer cap. Boundedly many tiles per
\(d,t\) give \(O(\log(2+E))\) by summing first in \(t\).

Apply positivity also to complementary rectangles to obtain
\[
 -O_H(\log(2+E))\le\Delta(B)\le n-N+O_H(\log(2+E)).            \tag{35}
\]

Here the complement is a disjoint union of at most four rectangles
with suitable side conventions. Degenerate boundary lines contain at
most one lattice site each. Their lower bounds follow by positivity.
If \(A\ge A_n-b\), then \(A\le A_N\) and (9) give
\(N\ge n-\sqrt5 b\), so \(E\le1+\sqrt5 b\). This completes
Theorem 3. \(\square\)

*Pairs in a fixed chart.* In any one chart the total local cost
at distance at least \(h/2\) from the board sides is \(O(E)\)
for a large fixed \(h\). Both scales of each containing tile
in these units are at least \(h/2\), so (32) applies.

In particular, on a bounded-shape window in this region of scale
\(L\ge C_1 E\), the fit of Proposition 7 identifies with \(G\)
up to \(O(E/L)\) throughout the window. Indeed compare this fit
with the central fit of an inscribed square of side comparable
to \(L\). On a common inner square (12) gives first moments
\(O(LE)\) and \(O(E^2)\) omissions. Apply (14) and the central
comparison above, increasing \(C_1\) if necessary.

Fix any maximal matching on the board to \(G\) at small fixed
tolerance in this chart. In every square of side \(L\ge4h\)
on the board, restrict attention to the part at distance at
least \(h\) from the board sides. There we have
\[
 \#\mathrm{unpaired}+\sum|u|^2\ll E^2,\qquad \sum |u|\ll LE .
\]
Count pairs meeting the indicated region by either endpoint.
For large \(L/E\) first prove the bounds at distance \(h\)
or more from the square's own sides. Apply (12) with the
movement estimate for \(G\) on the square trimmed by \(h/2\).
The spare margin contains all competitors, so the global
matching gives the same bounds there. To reach the edges,
shift the original square by \(\pm h\) on each axis, stopping
at the board sides. The four copies trimmed by \(h\) cover
the required region and all use the same matching.
For bounded \(L/E\), (35) and packing give
\(O(L^2+E)\) endpoints and \(O(L^2)\) pairs.

### 9.2. Three different tests of the error

Can the error in a window exceed the excess on the entire board?
We give one configuration in which both logarithmic terms in
(35) are necessary. Even a window with equal counts can require
the logarithm in (34). The proof of Theorem 4 is independent
of this construction.

For all large \(n\) and \(b_0\le b\le c\log n\), with \(b_0\)
large and \(c\) small, we construct an \(n\)-point set \(P\)
satisfying the area bound on a board of area \(A\ge\max(n,A_n-b)\).
Against **every** affine golden lattice \(J\) we obtain
\[
 \Delta_J(B_+)\ge n-N_J+c_0\log b,\qquad
 \Delta_J(B_-)\le-\tfrac15\log_\phi b+O(\log\log b)
\]
where \(c_0>0\) is absolute, \(N_J\) is the closed count on the board
and \(\Delta_J(B)=\#(P\cap B)-\#(J\cap B)\). Using \(J\)
in the tests of (34), we also obtain \(\Delta_J(B_0)=0\) with
\(\mathcal C_J(B_0)\gg\log b\).
The same \(B_+\) works for all \(J\). We choose \(B_-\) and
\(B_0\) after \(J\) is given.

Divide the board into three vertical strips of areas \(a,U,V\)
from left to right. Take the middle strip for \(B_+\), including
both dividing lines. The first inequality asks for a net
shortfall in the two outer strips. We will put a sparse
section on the right and choose \(U\) so that no comparison lattice
can compensate by putting too many sites in the middle.

*Limiting the count in the middle.* Put \(d(V)=\tfrac15\log_\phi V\).
For all large \(V\) we can choose \(U\in[V,2V]\) such that every
golden section of area \(U\) has count at most \(U+d(V)-\eta\log V\)
for an absolute \(\eta>0\).

Indeed reduce the width to \(1<W\le\phi\) as in Section 5.4,
so we can take \(N=0,\ M=\lfloor U/W\rfloor\) in (10). Choose
\(K=\log_\phi V+O(1)\) with \(F_{K+1}>2V+2\).
A larger count would imply
\(f_M(x+W)-f_M(x)\ge K/5-\eta\log V-O(1)\).
Move \(x\) to the lower end of its segment,
at a jump \(ir\), and move \(x+W\) up to the right limit at
the preceding jump \(jr\). The slope \(-M\) and the range bound
limit each move to \(O(K/M)\). All four indices
\(i,M-1-i,j,M-1-j\) must satisfy
\[
                 |S(l)|\ge K/20-O(\eta K)-O(1)
\]
by the jump formula and the bound on each term.

There are at most \(V^{1/4}\) such indices for sufficiently
small \(\eta\). Indeed Section 5.3 gives \(D=O(\eta K)+O(1)\)
repetitions on the selected parity. The initial bit and the
positions of the repetitions determine this list. At most
\(D+2\) places on the other parity are free, since an interior
one needs two neighboring zeros. Thus for each sign and \(D\)
there are at most \(2^{D+3}\binom KD\) choices, giving the
claim by \(\binom KD\le(eK/D)^D\) for \(D>0\).
The first three indices determine \(M\) and give
\(W\equiv(j-i)r+O(K/M)\bmod1\). Since \(1<W\le\phi\), each
triple confines \(U=MW+O(1)\) to intervals of total length
\(O(K)\). The excluded areas thus have total length
\(O(V^{3/4}K)=o(V)\).

*Choosing the two outer strips.* Let \(\nu(a)\) be the minimum
closed count of a golden section of area \(a\). By a small
translation we can attain it without boundary sites. Put
\(m=\lfloor b/2\rfloor,\ k=\lceil\log m\rceil\).
Choose a peak area \(V\asymp m/k,\ V\le m/(100k)\) by Section 5.4
and \(U\) as above. Starting at \(a_0=A_{n-m}-1\), take \(k\)
steps of length \(U+V\). For some step starting at \(a\),
\[
                 \nu(a+U+V)\ge \nu(a)+U+V-O(1).
\]
Indeed cutting the entire added strip off a minimizing section
at the last area gives total increase at least \(k(U+V)-O(\log m)\)
by Section 5.4, so the average loss per step is \(O(1)\).
Set \(A=a+U+V\). By (9), \(a_0\ge A_n-Cm-1\ge A_n-b\)
since \(C<2\). The uniform lower bound for \(A_{n-m}\) in
Section 5.4 gives \(a_0\ge n\) for small \(c\).

Choose \(G\) attaining \(\nu(a)\) on the left, with no sites on
the boundary of the board or the dividing lines. Leave its
sites on the left unchanged. Replace the right strip by a peak section with
\(V-d(V)+O(1)\) sites. Project each removed site onto the
dividing line next to it. An open rectangle crossing that line
and losing a site contains its projection. Inside the right
strip the new section gives the area bound.

Put all further changes inside \(B_+\). The two outer strips
now have \(\nu(a)+V-d(V)+O(1)\) points, whereas every \(J\)
has at least
\[
 N_J-\#(J\cap B_+)\ge \nu(A)-U-d(V)+\eta\log V
            \ge \nu(a)+V-d(V)+\eta\log V-O(1)
\]
sites there. Subtracting these counts from the respective
totals proves the first inequality since \(\log V\sim\log b\).

*The negative window.* Balance the middle strip to a square.
Inside it place a row of \(k\) adjacent open squares of a
common peak area \(T\asymp U/k^2,\ T\le U/(100k^2)\).
Replace each interior by a peak section. Keep boundary sites
and project each removed site to all four sides of its square.
As before, this protects every crossing rectangle.

Each interior now contains \(T-d(T)+O(1)\) points. Every \(J\)
has at least \(kT-d(kT)-O(k)\) sites in their union, by counting
the enclosing rectangle and discarding at most one site per
dividing line. Thus some square has deficit at least
\(d(T)-d(kT)/k-O(1)=d(b)-O(\log\log b)\).

*Two adjacent lattices.* Elsewhere in the middle strip place two
open squares of area \(T\) side by side. Keep \(G=g+\Lambda\)
on the left. Reflect its sites in the center \(z\) of the right
square, with the same projections onto the sides. Choose
\(z\in g+v/4+\Lambda\) for a primitive \(v\in\Lambda\), possible
by bounded covering radius. Reflection preserves the open count
and gives \(G+v/2\) inside the right square.

There is room to complete the set. We have \(\nu(a_0)\le n-m\)
and \(\nu(a)\le n-m+3kV+O(\log m)\) by extending a section.
The two smaller strips, including all projections, cost
\(O(U+V+kT)=o(m)\) points. Put the remaining \(\gg m\)
points in a separate unit square there. This square has excess
\(\gg b\) against every \(J\) by packing.

The central region of Section 7.3 lies entirely in the left
strip. It still contains a full empty box of area \(C\).
The minimum in Proposition 7 is zero there, and a site and its
two basis translates determine \(G\) uniquely at covolume one.
In fact any \(J\) satisfying (35) must have \(1+(n-N_J)_+\asymp b\).
The upper bound follows from (9), and the unit square forces
the lower bound.

*Equal counts.* Fix any \(J\). Cut the two adjacent squares
horizontally at common heights, counting only their interiors.
The two discrepancies below a cut are integers of size \(O(\log T)\)
by Section 5.4. Among \(\lceil\log^3 T\rceil\) equally spaced
cuts spanning half the height, shifted together to miss all
points and sites, two have the same pair of discrepancies.
Between them both open windows have equal counts and common
area \(T'\gg T/\log^3 T\).

Use their two facing bottom corners. At one sufficiently large
fixed level \(t\ge t_*\) there are \(\lfloor\log_2 T'\rfloor-t-1\)
pairs of corresponding tiles. Balance each pair together.
The two tiles now have fixed comparable sizes of order \(2^{t/2}\).
In this common chart take a bounded basis of \(\Lambda\) as in
Section 4.1. One basis vector \(w\) has \(\det(w,v)\) odd, since
\(v\) is primitive. By bounded covering radius we can place sites
\(p,p+w\) well inside the left tile and a site \(q\) of the
reflected lattice well inside the right. Since
\(q-p\in v/2+\Lambda\),
\[
            \det(w,q-p)\in\mathbb Z+\tfrac12 .
\]
Three sites of \(J\) would give an integer. Since the diameter
is bounded for fixed \(t\), one of the three points is at least
a fixed distance from \(J\). A smooth bump there, supported
inside \(Q(8)\) and scaled to have normalized \(C^4\) norm at most
one, gives a fixed positive test error on that tile. Since
\(\log T'\asymp\log b\), at least one of the two windows \(B_0\)
satisfies \(\Delta_J(B_0)=0\) and \(\mathcal C_J(B_0)\gg\log b\)
from the smooth tests alone. For \(J=G\) we can use the entire
reflected square, since the left square agrees with \(G\).

## 10. Independent reversals near a side

For a fixed loss \(b\) from the best section, one lattice predicts
the count in every rectangle to bounded error. How many different
orders does this allow? Consider a rectangle in the two *ranks*.
Reversing two adjacent horizontal ranks changes its count only if
one of its two vertical cuts separates the pair. Even an arbitrary
set of disjoint adjacent reversals on that axis changes the count
by at most two.

Can we make many such reversals while keeping the empty-area
bound? A strip of height \(s\) at the bottom of a golden section
supplies \(\asymp ns\) points. We give a fixed fraction of them
two choices of rank each. The repair contracts intervals of total
length \(O(s)\) by a fraction \(O(s)\), so the loss in \(C/D(P)\)
is \(O(ns^2)\). Setting \(s\) proportional to \(\sqrt{b/n}\)
will give \(\asymp\sqrt{nb}\) independent choices.

### 10.1. Reversing neighboring ranks

Let \(K_0/n\le b\le c\log n\), with \(K_0\) large and \(c>0\)
small. By Sections 5.2 and 5.4 there is a boundary-free golden
section with exactly \(n\) sites and area \(A_0>A_n-b/3\), where
\(A_n-b\ge n\). Rescale it to the unit square and put
\[
 D=C/A_0,\qquad d_0=r^3,\qquad s=\eta\sqrt{b/n}
\]
for a small fixed \(\eta>0\). Distinct sites have absolute product
of coordinate differences at least \(d_0D\).

*Choosing the pairs.* Apply the symmetry of Section 2.2 to the
raw step \((1,1)\), orienting each image upwards. The resulting
steps attain the product bound and their rises form a geometric
progression of ratio \(\phi\), with alternating horizontal signs.
Choose the largest such rise \(v\le 1-s\) and
write the step as \((\sigma u,v)\), where \(\sigma=\pm1\). Then
\[
 v>r(1-s)>.61,\qquad u=d_0D/v<.4D .
\]
Each site with \(.26<x<.28\) and \(0<y<s\) has its partner
at this step in the section. Move the starting site horizontally
by any distance up to \((1+s)u\) in direction \(\sigma\).
Call the reversal of the two ranks a *switch*.

The partners are distinct and above the strip. Each horizontal
gap is at least \(d_0D\), so \((1+s)u<2d_0D\) allows only the
indicated adjacent reversal. We may also use the transposed
construction, with the sign available on that axis. Its starting
points are close to the left side and its partners far to the
right. Both lie outside the horizontal pairs, whose abscissae
stay near \((.26,.28)\). Thus all the choices are disjoint.
The count of eligible pairs on each axis is
\(.02A_0s+O(\log(2+A_0s))\asymp ns\) by Section 5.4, taking
\(K_0\) large after fixing \(\eta\).

*Which empty rectangles can grow?* Before contracting, let a
newly empty rectangle of width \(w\) and height \(h\) have
\(wh>D\). Some original interior site must have left it.
Suppose one such site moved horizontally, interchanging axes
if necessary. It started at height \(y<s\).

If \(h\le8s\), the rectangle lies below \(9s\), out of reach of
the vertical moves. On each exit side trim the largest distance
moved by a site lost through that side. What remains was empty
originally. Here all horizontal moves have the same sign, so
even if the cut exhausts the width,
\[
                    wh\le D+8s(1+s)u\le D(1+4s).
\]

For taller rectangles a second site limits the width. This
site may itself move in Appendix A.1. Suppose the lost site
moved a distance \(a\), with \(y\le z\) and \(h>8z\).
Step in the opposite horizontal direction with rise in
\([r^2(h-z),h-z)\), possible since
the rises with this sign have ratio \(\phi^2\). The endpoint
is above the lost site and below height \(h\), hence strictly
between the horizontal sides. Its run satisfies
\[
                        d_0D\le l\le rD/(h-z).
\]
If the endpoint moves only horizontally by at most
\(\epsilon<l\), then \(w\le l+a+\epsilon\). Indeed the lost
site started within \(a\) of the exit side. Any greater width
would put the endpoint inside the rectangle both before and
after its move.

Here take \(z=s\). Then \(l<.01\) since
\(ns\ge\eta\sqrt{K_0}\). The second site is stationary.
Its rise exceeds \(s\) and its abscissa keeps it away from
vertical movers. Thus
\[
 \frac{wh}{D}\le\frac{rh}{h-s}+(1+s)\frac{u}{D}h,\qquad
                         \frac{u}{D}<\frac{r^2}{1-s}.
\]
The right side is convex in \(h\). At \(8s\) and at \(.9\) its
upper bounds tend to \(8r/7\) and \(r+.9r^2\), both below one.
At one the bound is \((1+sr^2)/(1-s)\le1+2s\). Thus such a
rectangle has \(h>.9\), \(wh\le D(1+2s)\) and \(w<2D\).
Its entire horizontal interval is within \(2D\) of the starting
abscissa. This argument also applies if a vertical mover left
the same rectangle.

*Restoring the area bound.* For the short rectangles reduce the
vertical derivative from one by \(4s\) below \(9s\). For the tall
ones reduce the horizontal derivative by \(2s\) on the union of
the \(2D\)-neighborhoods of all eligible starting abscissae.
Add the transposed reductions. The resulting derivatives are
positive. Integrating from zero gives two increasing maps.
In each case an entire side contracts by a fraction \(\lambda\)
with \(wh\le D(1+\lambda)\). Every empty rectangle in the image
has an empty preimage, so \((1-\lambda)(1+\lambda)\le1\)
restores the bound \(D\) throughout.

The short rectangles cost \(36s^2\) in length. The other
reduction acts on a union of length \(O(nsD)\), so it too
costs \(O(s^2)\). If the new side lengths are \(a_x,a_y\),
rescaling back to the unit square gives
\[
           C/D(P)\ge A_0a_xa_y\ge A_0-O(ns^2)>A_n-b
\]
for sufficiently small \(\eta\). The maps are increasing, so
every chosen reversal survives. In fact moving by
\((1\pm\rho)u\), \(0\le\rho\le s\), leaves gap
\((1-2s)\rho u\) before rescaling. Only the reduction around the
starting coordinate acts there. We can make each gap arbitrarily
small, or choose either order at a tie.

Already the horizontal switches alone give distinct permutations
for all subsets of the eligible pairs. We have proved
\[
       \log|\Pi(\mathcal C_{n,b})|\gg\sqrt{nb}
                   \qquad(K_0/n\le b\le c\log n).                \tag{36}
\]
Taking \(b=c\log n\) gives the lower bound for \(\mathcal C_n\)
in Theorem 4. Every fixed \(b>0\) lies in the displayed range
for all sufficiently large \(n\).

### 10.2. Can another section absorb a switch?

Deleting one point from each reversed pair recovers the order
of the original section on the remaining labels. Could we delete
fewer points by choosing a different section? Define the *deletion
distance* between two permutations of size \(n\) as the least
number of deletions on each side that leave the same relative
order on both axes.

**Proposition 9.** For sufficiently large \(n\), an order in
Section 10.1 with \(M\) switches has minimum deletion distance
\(M\) over all golden sections of exactly \(n\) sites.
At a tie count a switch precisely when the chosen order reverses
the original ranks.

**Proof.** Count the switches on both axes together in \(M\).
Suppose a target section admits a match after \(k\le M\)
deletions on each side. Let \(j\) count switches with both endpoints
retained. At least \(M-j\) deletions hit switched pairs, so at most
\(j\) source deletions occur elsewhere. We show that \(j=0\).

*Locating the matched ranks.* Put \(L=\log(2+n)\). A rectangle of
rank intervals \(I\times J\) in either order contains
\(|I||J|/n+O(L)\) labels. Indeed Section 5.4 applied to the two
projections gives the side lengths in unit coordinates up to
\(O(L/n)\), and a second application gives the count. Disjoint
adjacent swaps affect only the cuts at the ends. Bounded unions
obey the same estimate.

Both endpoints of every switch lie in \(T_x\times T_y\), with
each factor a union of boundedly many rank intervals of total
length below \(n/3\). On each axis take the original ranks in
\((.25,.29)\cup(0,s)\cup(v,v+s)\) with the relevant rise \(v\)
and two extra ranks at each end. Map each interior cut to the
target cut just after the last matched label of its prefix,
or to zero for an empty matched prefix. Fix the extreme cuts.
Write \(I'\) for the interval between the image cuts, extending
this notation to unions and complements.

Outside \(T_y\) at most \(j\) source labels were deleted.
Thus the target count in \(I'\times(T_y')^c\) is at least the
source count in \(I\times T_y^c\) minus \(j\). Put
\(B=\max(0,|T_x|-|T_x'|,|T_y|-|T_y'|)\).
Since \(n-|T_y'|\le n-|T_y|+B\), the rank estimates give
\[
 |I'|\ge \frac{|I|(n-|T_y|)}{n-|T_y|+B}-O(j+L)
       \ge |I|-\frac{|I|B}{n-|T_y|}-O(j+L).
\]
For \(I=T_x\) the coefficient of \(B\) is below one half.
Interchanging axes gives \(B\le B/2+O(j+L)\). Applying the
bound to each prefix and its complement now controls every cut
to \(O(j+L)\) ranks. Bracket a matched rank by its two cuts.
Since the switches moved it by at most one place, the projection
counts put its coordinates *before any moves* within
\(O((j+L)/n)\) of the target coordinates.

*Testing one reversal.* Each intact switch will be compared
with an untouched pair having the same original step. For horizontal
switches choose starts with \(.44<x<.54,\ 0<y<s\), and transpose
for the other list. Each list has
\(.10A_0s+O(\log(2+A_0s))>2M\) pairs by the choice of \(K_0\),
since \(.10>2(.02+.02)\). They are adjacent on their short axis.
At most \(k\) pairs lose an endpoint and at most \(k\) other pairs
span a deleted target rank. Choose a surviving pair consecutive
on that axis in the target.

Orient this pair and an intact switch by increasing target rank on
the short axis. Their original vectors cancel because exactly one
pair reversed. If \(t\) target ranks intervene in the switch, the
sum of the target vectors has positive short component
\(O((t+2)/n)\) by the empty-area bound on consecutive gaps.
Its long component is \(O((j+L)/n)\) by the coordinate comparison.
Product separation therefore gives \((t+2)(j+L)\gg n\).
The endpoints of each switch were adjacent on its short
axis in the source order. Thus in each orientation their
target spans are disjoint and every intervening rank was
deleted. There are at most \(k\) such ranks per axis.
Summing gives
\[
                       jn\ll(2k+2j)(j+L).
\]
For \(j\ge1\) the right side divided by \(j\) is
\(O(\sqrt{nL}(1+L))=o(n)\). Thus \(j=0\) and \(k=M\). \(\square\)

Fix the original section and both lists of pairs. For sufficiently
small fixed \(b>0\) the deletion distance between any two switch
patterns equals the number \(H\) of differing decisions,
their Hamming distance. One deletion per
differing pair suffices. With at most \(H\) deletions on each
side, matched ranks differ by at most \(H\), hence by at most
\(H+2\) in the original section. Consecutive coordinates there
are at distance at most \(D\) by the empty strip between them.
Since \(H\ll\sqrt{nb}\), we have \((H+2)^2D^2<d_0D\) for small
\(b\) and large \(n\). Product separation forces every match
to identify the same original site. Each differing pair must
therefore lose an endpoint.

## 11. Counting the possible orders

Even specifying an arbitrary subset of \(\lfloor\sqrt n\rfloor\)
ranks takes \(\asymp\sqrt n\log n\) bits, more than the entire
order should cost at fixed loss. Section 10 suggests which ranks
are cheap to change. Its horizontal switches start at small
vertical depth. We will use vertical ranks to count the possible
horizontal orders, and conversely.

### 11.1. The error that changes a rank

Take \(P\in\mathcal C_n\), write \(A=C/D(P)\ge n\) and use
the lattice \(G\) from (32), of closed count \(N\). Then
\(E=1+(n-N)_+\ll\log n\) by Section 5.4. Whenever
\(A\ge A_n-b\) with \(b\ge0\), the bound \(A\le A_N\)
and (9) give \(E\le1+\sqrt5 b\).

Use coordinates \(X=Ax,\ Y=y\) for the unit square. Distinct
lattice sites on this board have horizontal separation at least
\(1/\sqrt5\), since their vertical separation is at most one.
Write \(v_p=\min(Y_p,1-Y_p)\) for the depth of a site \(p\),
and \(\delta X_p\) for the horizontal displacement from \(p\)
to its actual partner. For vertical displacements use the
coordinates \(Ay,x\) instead.

The estimate we need is the following. After \(O(E^2m^2)\)
omissions from each set, where \(m=\lfloor\log_2 A\rfloor\),
there is one matching and, on each axis, a continuous function
\(F\) such that
\[
 \max |F|+\operatorname{Var}F+\sum_p v_p\rho_p\ll E,\qquad
                  \rho_p=|\delta X_p-F(X_p)|.                    \tag{37}
\]
The two functions may differ. The same pairs occur in both sums.
For two surviving labels the difference of the displacements is
bounded by the variation of \(F\) between them plus their two
residuals. A common translation contributes nothing to this
difference.

A residual of size one near mid-height costs a constant in (37).
Even the \(k\) shallowest sites have total depth
\(\gg(k-2)_+^2/n\) by vertical spacing. Thus at most
\(O(\sqrt{nE})\) residuals can exceed a fixed positive constant.
In Section 11.6 this same bound will pay for the entire order
in bits.

The main difficulty is obtaining one sum over all depths. We
first match points to sites and subtract a translation on each
tile. A comparison in thin windows then controls how much the
horizontal gaps can grow. Following opposite supports towards
the middle of the board will replace the separate translations
by the single function in (37).

### 11.2. A matching up to the sides

For this step allow the general board of Theorem 3. Use the
coordinates and tiles of Section 7.1. At an endpoint \(z\) let
\(x,y\) be its distances to the nearer vertical and horizontal
sides. A displacement \(\delta\) from site to point sweeps out
areas on the two scales \(y|\delta x|\) and \(x|\delta y|\).
Write
\[
 L_z=\sqrt{1+xy},\qquad D_z=y|\delta x|+x|\delta y|,\qquad
 c_z=\max(x/W,y/s).
\]
On a tile \(q\) of scales \(X,Y\), the corresponding norm is
\(|w|_q=Y|w_x|+X|w_y|\). Dividing by \(L=\sqrt{XY}\) gives
the sum norm in its balanced chart.

The affine map from Section 7.3 may carry the same translation
into a whole row of tiles. Subtracting a constant on each tile
leaves a variation controlled by the derivative. Call a tile
high when \(R_q=XY\ge100R_0\), with \(R_0\) a sufficiently
large fixed cutoff above the levels excluded in (32).
Start the paths already at \(R_q\ge R_0\) to leave room for
buffers. Follow the path of Section 7.3, keeping the cap
fits and the central \(G\). For the first \(k_q\) steps we can
now use the measured cost \(P_q=\mathcal E_q\) by (32). On
the caps keep \(P_q=Z_q\), with sum \(H_0\). The path bound
with these costs is \(\widetilde V_q\). We also need a bound
\(K_q\) for the variation across the tile. Put
\[
 J_q=\sum_{0\le\ell<k_q}2^{-\ell}P_{q_\ell},\qquad
 \widetilde V_q=J_q+2^{-k_q}H_0,\qquad
 K_q=P_q+J_q+\sum_{q'\text{ on path}} P_{q'}R_q/R_{q'} .
\]
Then \(\sum K_q+H_0\ll_H E\). Indeed (32) pays for the off-cap
costs, and (33) for the caps since their reciprocal areas sum
geometrically. At each diagonal step the map to successors is
injective within a corner. For fixed \(q'\) the ratios
\(R_q/R_{q'}\) sum over predecessors by two geometric series,
one for each side length.

**Proposition 10.** One partial matching to the closed section
has the following properties. On high tiles with small fixed
buffers there are translations \(a_q\) such that for \(p=1,2\)
\[
 |a_q|_q\ll 2^{-k_q}H_0,\qquad
 \sum_q R_q^{-1}\sum_{\rm pairs}|\delta-a_q|_q^p\ll_H E^p .        \tag{38}
\]
Count pairs meeting the buffer by either endpoint. Outside
\(O_H(E)\) high tiles there is full coverage there and
\(\max|\delta-a_q|_q\ll K_q\). Over the entire board, counting
endpoints of both sets,
\[
 \sum_{\rm unpaired} L_z^{p-2}+
 \sum_{\rm paired}(D_z-C_H(1+c_zH_0))_+^p/L_z^2\ll_H E^p .        \tag{39}
\]
For \(xy\) above a sufficiently large constant one may drop the
\(1\) in the threshold and require any prescribed small fixed
tolerance in the chart balancing \(x,y\).

**Proof.** Start pairs on tiles with \(R_q\ge R_0\), skipping
those where \(\widetilde V_q>\eta L\) for small \(\eta\). A skipped tile can
still receive pairs from a neighbor. The skipped tiles have
\(\sum L\ll E\). Indeed \(J_q\) pays for \(L\) unless
\(L\ll 2^{-k_q}H_0\). At fixed \(k_q\), corner and first cap
the possible \(L\)'s form a geometric list. Use zero shift on
skipped tiles. Packing bounds the number of sites by \(O(L^2)\)
and the actual count obeys the same bound apart from failed
anchors, charged separately to \(P_q\). Incoming pairs have bounded
balanced error. Thus each skipped tile
costs \(O(L^p)\) in the sums, apart from these failures.

On a remaining path each subsequent cost divided by its balanced
side is at most \(\widetilde V_q/L\). By (14) the map from \(G\) to the
starting fit moves its buffer by \(O(\widetilde V_q/L)\) in balanced units.
Let \(a_q\) be its displacement at the tile center multiplied by
\(2^{-k_q}H_0/\widetilde V_q\), with value zero if \(\widetilde V_q=0\). The discarded
constant part costs \(O(J_q)\) in \(|\cdot|_q\). The oscillation
costs \(O(K_q)\), since a derivative error \(O(P_{q'}/R_{q'})\)
at a later step contributes \(O(P_{q'}R_q/R_{q'})\) on this tile.

In each such tile start with a maximal matching to its fit
at a small tolerance. Keep the pairs at successful anchors
and transfer their sites back to \(G\). Work throughout a
buffer slightly larger than the one in (38). Choose the
tolerance small even after bounded chart changes and take
\(\eta\) smaller still. At a shared endpoint the tiles have
comparable scales. Two possible sites for the same point
coincide by lattice separation. Two possible points for one
site coincide by local coverage at either successful anchor.
Thus the pairs can be combined.

On transferring the combined pairs to a tile's own fit they
extend to a maximal matching there at a larger small tolerance.
Use this matching for the moments and the original smaller
tolerance for counting omissions.
By (12) the omissions cost \(O(L^{p-2}(P_q+P_q^2))\), including
failed anchors. For \(p=1\) this is \(O(P_q)\) since \(P_q/L\le\eta\).
For the centered contribution in (38), changing from
balanced units to the tile norm and dividing the sum by
\(R_q\) costs a factor \(L^{p-2}\). Thus (12) contributes
\(O(P_q^p)\) for either moment. The discarded part of the
translation and the oscillation add \(O(K_q^p)\) by packing.
For \(P_q\le\tau\) small, (24) on the local
fit gives full coverage and balanced error \(O(P_q/L)\).
This proves (38) and the maximum bound, since only \(O(E)\)
tiles were skipped or have \(P_q>\tau\). It also gives (39)
at large products, since \(c_z\asymp2^{-k_q}\).

For \(xy<R_0\) use the split \(h\) of (26). In corner coordinates
\((2^{-h}x,2^hy)\) omit a fixed square large compared with the
cutoff. Outside, take the larger coordinate as tangential, so the
corresponding strip is active with room for buffers. Charge this
square and the \(O(E)\) excluded strips to the groups in the
identity of Section 8.1 meeting them. Only \(O(E)\) groups of bounded
lattice mass occur. The square meets boundedly many active indices
and bounded levels above \(l\), besides the residual group.
Outside, the perpendicular index is inactive and the tangential
index varies by a bounded amount per strip. The actual mass is
at most the lattice mass plus \(V\).

On the remaining strips (28) and the return in Section 8.3 give
coverage in both directions through bounded heights, including
actual side points. Ideal side points cause a strip to be dropped.
Keep strip pairs meeting \(xy<R_0\) by either endpoint.
The errors \(O(T^{-2}),O(1)\) in strip units give \(D_z=O(1)\).
Partners agree on buffered strip overlaps by Section 8.3.
At a shared endpoint of the two constructions the product is
comparable to \(R_0\), so the strip errors in balanced units
are \(O(\sqrt{R_0}/T^2+1/\sqrt{R_0})\). Take \(R_0\) large
and then \(A\) large. A shared point has a unique nearby site
by lattice separation, and a shared site has a unique partner
by isolation at the successful tile anchor. \(\square\)

Return to the \(A\times1\) board. Fix the matching of
Proposition 10, calling the sites of \(G\) its *labels*. There
are \(O(E^2)\) unpaired endpoints by (39) with \(p=2\).
On a high tile of scales \(U,d\) write \(\beta_q\) for the vertical
component of the transformed \(a_q\). Since the vertical term
of the norm is \(U|\delta Y-\beta_q|\), (38) with \(p=1\) gives
\[
           |\beta_q|\ll E/U,\qquad
           \sum_q\sum_{\rm pairs}|\delta Y-\beta_q|/d\ll E .
\]
This is the estimate we shall use on two bands in one tile.
The unknown translation will cancel between the bands.
Interchanging the axes replaces \((U,d)\) by \((Ad,U/A)\) in the new board
coordinates. The tile norm and the matching stay the same.

### 11.3. Keeping the same partner under a change of units

The estimates in Section 9.1 allow a different matching in
each chart. To compare orders we need the same point on both
axes. In fact, apart from \(O(E^2m)\) labels, the fixed partner
of Section 11.2 satisfies
\[
  D_p=v|\delta X|+x_*|\delta Y|\ll E
                  \qquad (x_*v\ge 4h_1^2),                       \tag{40}
\]
where \(p=(X,Y)\), \(x_*=\min(X,A-X)\), \(v=\min(Y,1-Y)\)
and \(h_1=C_2 E\) for a large constant \(C_2\). Both products
on the left are invariant under a change of units. Swapping the
axes just exchanges them.

*One scale.* In the chart \((\lambda X,Y/\lambda)\) test the
labels at depth at least \(h_1\) from all sides. Cover them by
inner halves of squares of side comparable to \(h_1\) with bounded
overlap at depth at least \(h_1/2\). Their local costs \(Z\)
sum to \(O(E)\) by Section 9.1. Count exceptions on each square
before changing its reference lattice.

Indeed on its own fit all but \(O(Z+Z^2)\) sites in the inner
three quarters have a successful anchor within \(\delta_0/2\),
for small fixed \(\delta_0\). This follows from (12), since
each failed anchor costs one. A successful anchor excludes
any other point within \(200\delta_0\) by Section 4.1.
The identification from \(G\) moves the inner half into the
inner three quarters by \(O(E/h_1)<\delta_0/2\) for large
\(C_2\). Thus apart from \(O(\sum(Z+Z^2))=O(E^2)\) labels,
each test finds a point within \(\delta_0\) and no other
within \(100\delta_0\).

*The two extreme scales.* There are \(O(m)\) relevant powers
of two, since \(2h_1/A\le\lambda\le1/(2h_1)\). Call a label
regular if it is paired and passes every applicable dyadic
test. Including the unpaired labels leaves \(O(E^2m)\) exceptions.

For \(x_*v\ge4h_1^2\) we test exactly the powers of two in
\[
                 h_1/x_*\le\lambda\le v/h_1 .
\]
Consecutive tests of a regular label find the same point by
isolation, since distances change by at most a factor two.
The endpoints have ratio at least four. Thus the power
nearest their geometric mean \(\sqrt{v/x_*}\) in logarithmic
units is tested. This mean balances the two depths. Choose
the tolerance in Proposition 10 below \(\delta_0\) and \(C_2\)
large enough for its product cutoff. The fixed partner is then
within \(2\delta_0\) at that test.
The largest tested power is at least \(v/(2h_1)\)
and the smallest at most \(2h_1/x_*\). The former bounds
\(v|\delta X|\) by \(2h_1\delta_0\) and the latter gives the
same bound on \(x_*|\delta Y|\). This proves (40).

### 11.4. Reading horizontal stretch from vertical displacements

A row of depth \(d\) uses windows of width \(B/d\). Their
area scale \(B\) must leave room for two separated samples even
if all the exceptions in Section 11.3 fall in one window.

*Rows of windows.* Choose \(K E^2m\le B<2K E^2m\) with \(A/B\)
a power of two and \(K\) large. For dyadic \(d\le1/2\) divide
each row \(d/2<v\le d\) into windows of width \(B/d\) from
the left, joining the two halves at \(d=1/2\). Keep the windows
in \(x_*>2B/d\), assigning ties consistently. Allow small fixed
relative buffers. In the chart \(\lambda=d/\sqrt B\) the sides
are comparable to \(\sqrt B\). Throughout the buffer
\(v\asymp d\) and \(x_*\gg B/d\). Thus every regular label
satisfies
\[
  \lambda|\delta X|+|\delta Y|/\lambda
  =\frac{d|\delta X|+(B/d)|\delta Y|}{\sqrt B}
  \ll \frac{E}{\sqrt B}
\]
by (40). The right side tends to zero.

Let \(Z_j\) be the total local cost of (5) in buffered window
\(j\), with common near-minimal assignments in each chart.
Then \(\sum_j Z_j\ll E\) over all rows. Indeed each meeting
tile of scales \(U,d'\) has \(d'\asymp d\) and \(Ud\gg B\).
Both scales in the row chart are therefore \(\gg\sqrt B\).
A tile can meet many windows, but only boundedly many rows.
Within each row we use one chart and count each anchor boundedly
often. Thus (32) applies.

*Two bands in the same tile.* Let \(S_j\) take \(G\) to the
lattice fitted in window \(j\). It moves sites by \(O(E/\sqrt B)\)
in window units by Section 9.1. Write
\[
       S_j(X,Y)=(X+F_j(X),Y+H_j(Y)),\qquad
       H'_j=-F'_j/(1+F'_j).
\]
The second equality follows from the determinant. Both slopes
are small. Thus two heights a distance comparable to \(d\)
apart give values of \(H_j\) differing by \(\asymp d|F'_j|\).

Choose two such horizontal bands of fixed relative thickness
inside one tile \(q\) in the window. The grids align since
\(A/B\) is a power of two. In the joined row take both bands
in the same half. Each band has \(\gg B\) labels by covering
radius, so \(\gg B\) are regular by the choice of \(K\).
Subtract the same \(\beta_q\) from both sets of values.
At least one band stays at distance \(\gg d|F'_j|\)
from this constant. Summing over the regular labels in the
two bands gives
\[
 B|F'_j|\ll \sum |H_j(Y)-\beta_q|/d
 \ll Z_j+\sum|\delta Y-\beta_q|/d .
\]
Indeed after moving the sites by \(S_j\) the pairs still have
error \(O(E/\sqrt B)\) in window units. They extend to a maximal
matching to the fit at small fixed tolerance. Their first moment
in window units is \(O(\sqrt B Z_j)\) by (12). Dividing by \(\sqrt B\)
bounds the sum of \(|\delta Y-H_j(Y)|/d\) by \(O(Z_j)\).

Put \(J_j=Z_j+B|F'_j|\). By the vertical estimate at the end
of Section 11.2 and bounded overlap, \(\sum J_j\ll E\).
On neighboring overlaps in each row, (14) gives
\(d|F_j-F_i|\ll Z_j+Z_i\). Indeed the map in (14) and
\(S_j S_i^{-1}\) both identify the two lattices and are
close to the identity there, so they agree on a basis triple.

*The increase across one box.* Call a window good if \(Z_j\le\tau\)
for small fixed \(\tau\). On a good window (24) gives a full
pairing on a slightly enlarged window inside the buffer.
Write \((\xi_p,\eta_p)\) for
the displacement from \(p\in G\) to the point paired locally
with \(S_jp\). Then
\[
 d|\xi_p-F_j(X_p)|+(B/d)|\eta_p-H_j(Y_p)|\ll Z_j .
\]
At a regular label this is the fixed partner. Both candidates
are within \(O(E/\sqrt B)\) of the label in window units and
the local anchor is isolated by Section 4.1 since \(\tau<1\).

Take a golden box of height \(h\asymp d\) and width \(w=C/h\)
inside a smaller enlargement of the window. Even after applying
\(S_j\), the box and a small relative enlargement lie within
the full pairing region. Indeed the motion in window units is
\(O(E/\sqrt B)\) and the spare margin is of order \(\sqrt B\).
For its left and right supports we claim
\[
                   d(\xi_R-\xi_L)_+\ll J_j/B .                   \tag{41}
\]
A common horizontal shift can exceed the width. Compare first
with the image box under \(S_j\), of width \((1+F'_j)w\)
and height \(h/(1+F'_j)\). The errors above are small relative
to these dimensions. The four partners therefore bound an
empty rectangle. Indeed any point inside would be paired back
into the enlarged image box, whose only sites are the four
supports by Section 7.4.

In the original units the change in height
\(\Delta h=\eta_{\rm top}-\eta_{\rm bottom}\) is
\(O(d|F'_j|+dZ_j/B)=O(dJ_j/B)\) by the reciprocal slope.
The area bound gives
\(\xi_R-\xi_L\le-w\Delta h/(h+\Delta h)\), proving (41).

### 11.5. Carrying the estimate to the middle

A narrow band about mid-height will determine \(F\). From
each label with \(x_*v\ge5B\) we follow two paths to this band.
One bounds the positive error, the other the negative error.
Their horizontal range controls both the number of paths we
discard and the total error on those we keep.

*The middle band.* By the symmetry of Section 2.2 take a basis
\((u,t),(\phi u,-t/\phi)\) with \(ut=1/\sqrt5\), reflecting
vertically if necessary. Choose \(t\) in \([t_*/\phi,t_*]\) for a
small fixed \(t_*>0\). Center a band \([y_0,y_0+t+t/\phi)\)
at \(1/2\). Below \(y_0+t/\phi\) only the first step stays
inside, and from that height onwards only the second does.
Either gives the next site in \(X\). Mixed-sign coefficients
exit the band and \(2u>\phi u\). The two steps join opposite
supports with box heights \(\phi^3\) times the absolute rises.
For small \(t_*\) these boxes fit the smaller enlargement.

In each good window of the middle row prescribe
\(F(X_p)=\delta X_p\) at the regular band labels. In a window
with no prescribed values take the value of \(F_j\) at its
midpoint. Interpolate linearly and extend constantly at both
ends.

To bound the variation within a good window, consider the local
values \(\xi_p\) at *all* its band sites in order. Their positive
increments sum to \(O(J_j)\) by (41) on \(O(B)\) steps. Their net
change is also \(O(J_j)\) by comparison with \(F_j\) at the
ends and \(B|F'_j|\le J_j\). Hence their total variation is
\(O(J_j)\), and restricting to regular labels can only decrease
it. Each prescribed value differs from \(F_j\) at either end of
the window by \(O(J_j)\). Thus passing between windows costs
\(O(J_i+J_j)\) by the overlap estimate. Since \(F_j=O(E)\)
on this row, we have \(\max|F|+\operatorname{Var}F\ll E\).

*Two walks.* From a label with \(x_*v\ge5B\), walk to successive
opposite supports, always to the left on one walk and always to
the right on the other. Stop on reaching the band.
Outside it, choose a golden height \(h\) in
\([\gamma v,\phi^2\gamma v]\) advancing towards the middle,
using the current depth \(v\). This is possible by Section 7.4.
Take \(\gamma>0\) small enough to stay on the same half and
keep the box in the smaller enlargement of the current window.
We take \(\tau\) small for both choices of box heights.

Each step increases depth by \(\phi^{-3}h\ge\phi^{-3}\gamma v\)
and travels \(C/h\) horizontally. Thus a walk starting in row \(d_0\)
takes boundedly many steps per row and travels \(O(1/d_0)\)
in all. The horizontal distance to the nearer side therefore
stays at least \((5B-O(1))/d_0\), greater than \(2B/d\)
in every row \(d\) visited.

*How many starts reach a window?* From row \(d_0\le d\)
only starts within horizontal distance \(O(1/d_0)\) of the
window can reach it. Packing in height \(O(d_0)\) and width
\(B/d+O(1/d_0)\) gives
\[
       O(1+B d_0/d)\quad\text{starts per initial row}.
\]
For a single target label the same argument gives \(O(1)\)
per row.

Discard any start for which either walk visits a bad window
or an exceptional label, including at the two ends. This
removes starts only. Every regular vertex keeps its fixed
partner even if its own walk in another direction fails.

There are \(O(m)\) initial rows since \(v\ge10B/A\). Summing
over them costs \(O(m+B)\) starts per bad window and \(O(m)\)
per exceptional label.
The product cutoff costs
\(O(mB)\) labels by covering each corner with the strip
\(v\le 10B/A\) and one rectangle of area \(O(B)\) per
remaining row. With \(O(E)\) bad windows and \(O(E^2m)\)
exceptional labels, the total loss is
\[
          O\big(mB+E(m+B)+E^2m^2\big)=O(E^2m^2)
\]
since \(E\ll m\). Make these exclusions on both axes.
The two omission counts differ by \(|n-N|=O(E)\).

*Summing the errors.* Every remaining path uses the fixed
partners at all its vertices and ends where \(\delta X=F\).
On the leftward walk (41) bounds the starting displacement
minus the final one, and on the rightward walk it bounds the
reverse difference. Hence for a start \(p\)
\[
 \rho_p\ll\operatorname{Var}_{I_p}F+
                   \sum_{\rm steps}\frac{J_j}{Bd},
\]
where \(I_p\) spans both walks and a step uses its starting
window \(j\) in row \(d\). At each \(d_0\) the intervals
\(I_p\) have bounded overlap by the same packing argument,
so the variation terms weighted by \(v_p\) cost \(O(d_0 E)\).
Since each walk takes boundedly many steps in row \(d\), the
weighted step terms for one window there cost at most a constant
times
\[
          \frac{J_j}{Bd}\sum_{d_0\le d} d_0(1+B d_0/d)\ll J_j .
\]
Summing over the dyadic rows and using \(\sum J_j\ll E\)
proves (37).

### 11.6. From depths to ranks

Two uses of (37) finish the argument. We can discard points
until every remaining coordinate difference is accurate. To
count orders we keep even large residuals and record which
ranks they can change.

**Proposition 11.** For \(P\in\mathcal C_n\) there are nested
partial matchings to the closed section of \(G\) for
\(0<\epsilon\le .01\). Every signed coordinate difference of
surviving labels differs from the corresponding lattice difference
by at most \(\epsilon\) times the magnitude of the latter, on
both axes. If \(D(\epsilon)\) is the larger of the two omission
counts, then
\[
 \int_0^{.01}D(\epsilon)^2\,d\epsilon\ll nE,\qquad
          D(\epsilon)\ll\min(n,\sqrt{nE/\epsilon}).               \tag{42}
\]
Nested means that a pair kept at one tolerance remains paired
at every larger tolerance. For \(1\le E_0\ll\log n\), the union
\(\Pi\) of the orders from all such sets with \(E\le E_0\)
satisfies
\[
                        \log|\Pi|\ll\sqrt{nE_0}.                 \tag{43}
\]

**Proof.** On either axis take any subset of the surviving
labels in *transverse ideal order*. At rank \(i\) out of \(l\)
put \(w_i=\min(i-1,l-i)\). Spacing gives \(w_i\le\sqrt5 A v_i\),
so (37) implies
\[
                         \sum_i w_i\rho_i\ll nE .
\]
The important feature of these weights is that the ideal order
alone determines them.

*Discarding inaccurate pairs.* At threshold \(t\) delete
\(\rho_i>t\). Any \(k\) labels have total weight
\(\gg(k-2)_+^2\). Integrating the weights of the deleted labels
therefore bounds the integral of the squared count beyond two
by \(O(nE)\). Also delete sites whose abscissa belongs to an
interval \(I\) with \(\operatorname{Var}_I F>t(1+|I|)\).
There are \(O(\min(n,E/t))\) such sites. Choose one witness
interval per failure, take disjoint intervals greedily by
decreasing length and count sites in their triple dilates by
spacing. The variations on the disjoint intervals sum to
\(O(E)\). The square of the count bound integrates to \(O(nE)\)
by splitting at \(t=E/n\).

For every surviving pair of labels the increment error is at
most \(t(3+|\Delta X|)\). With \(t=\epsilon/(1+3\sqrt5)\),
spacing gives the stated relative accuracy. Take the union of
the deletions on both axes. The preliminary loss has square
\(o(nE)\) since \(E\ll\log n\). This proves the integral bound,
and nesting gives the pointwise one. For orders alone a section
of exactly \(n\) sites costs only \(O(\log n)\) further omissions.
Enlarge the board slightly preserving its closed list, then trim
or extend one side a site at a time by injective projections.

*Encoding the orders.* Fix the two desired orders, resolving
all ties before making any deletions. On both axes use the
preliminary exclusions and the interval test at a small
fixed threshold \(t\). Record each omitted ideal label by its horizontal rank, and each omitted
actual point by the pair of its two full ranks. This takes
\(O(E^2m^2\log n)=o(\sqrt n)\) bits. Large residuals stay
in the lists below.

The ideal permutation itself costs \(O(\log n)\) bits.
Indeed in square coordinates choose a compact
golden frame with bounded translation as in Section 4.1.
The \(O(n)\) candidate indices have fixed orders up to reflections,
and two rank intervals specify the section.

On each axis the remaining corrected positions \(X_i+F(X_i)\)
are in ideal order with gaps at least
\((1-t)/\sqrt5-t>0\) by the interval test. Record
\(r_i=\lfloor\kappa\rho_i\rfloor\) for a large fixed \(\kappa\).
Insert the labels by increasing \(r_i\), breaking ties in ideal
order. At each insertion record the actual rank among the labels
inserted so far minus the rank among those same labels in ideal
order. Encode this signed difference \(z\) by the nonnegative
integer \(s_i=2|z|-\mathbf1_{z<0}\).

To see why this insertion order helps, take any earlier
label \(j\). Since \(r_j\le r_i\), both residuals are below
\((r_i+1)/\kappa\). The two labels can change sides or tie
only if their corrected positions are within \(2(r_i+1)/\kappa\).
By the gap bound there are \(O(r_i)\) such labels and none
when \(r_i=0\), for large \(\kappa\). Thus \(s_i\ll r_i\).

On each axis the lists \(r_i,s_i\), indexed by ideal labels,
recover the surviving order by successive insertions. Fill
the free full ranks in this order. The recorded rank pairs
then complete the permutation.

The lists satisfy \(\sum w_i(r_i+s_i)\ll nE_0\) in the
remaining transverse ideal ranks. Zero weights cost \(O(\log n)\)
bits since the errors are \(O(A)\). Each positive weight occurs
at most twice. For \(t=(nE_0)^{-1/2}\), multiplying geometric
series for the two integers on each of the two axes bounds the
logarithm of the number of lists by
\[
 O(tnE_0)+8\sum_{j\ge1}-\log(1-e^{-tj})
 =O(tnE_0)+8\sum_{k\ge1}\frac{1}{k(e^{tk}-1)}
 \ll tnE_0+t^{-1}.
\]
This proves (43). \(\square\)

*Proof of Theorem 4.* For \(\mathcal C_n\) we may take
\(E_0=O(\log n)\) in (43). For \(\mathcal C_{n,b}\) we may take
\(E_0=1+\sqrt5 b\). For \(1\le b\le c\log n\)
this gives \(O(\sqrt{nb})\) uniformly. The lower bound (36)
matches all three estimates. \(\square\)

The comparison of areas leaves open the size of the bounded
difference \(C/D_n-A_n\). The proof of Theorem 2 absorbs a bounded
number of sites at the four sides. At the scale of a single site
it matters which of them cross the boundary.

## A. How much can distances change at fixed ranks?

Taking all switches off in Section 10 leaves the original
permutation. There is still room to vary the distances between
points. We test this in two ways. First, how many points must
one omit to recover relative distances at a given accuracy?
Second, on how many tiles can one control the largest displacement?
Both tests use product separation. In the first we compare two
copies of the same step. In the second we compare two multiples
of a step reaching from one tile into another. In unit coordinates
a nonzero step \(w\) of a golden lattice of density \(\rho\)
satisfies \(|w_xw_y|\ge1/(\sqrt5\rho)\). The examples can be
realized together, even with any prescribed choice of the
switches.

### A.1. Relative accuracy at every tolerance

For \(K_0/n\le b\le c\log n\) as in Section 10, prescribe on
each axis a nonincreasing function \(k\) with
\[
  k:(0,.01]\to[0,n],\qquad \int_0^{.01} k(t)^2\,dt\le nb .         \tag{44}
\]
There is one configuration in \(\mathcal C_{n,b}\) such that at
each \(t\) any matching accurate to relative error \(t\) omits
\(\gg k(t)\) actual points for each prescribed function. We test
both coordinate differences of every pair of matched labels.
It suffices to compare magnitudes and divide the error by the
larger length. The target may be a fresh affine golden lattice
of density at most \(2n\) in unit coordinates at every tolerance.

For a single tolerance \(t_*\), take the constant
\(\min(n,\sqrt{nb/t_*})\) up to \(t_*\) and zero above it.
This attains the pointwise order in (42) for \(b\ge b_0>0\),
since \(E\ll1+b\). Taking \(b=c\log n\) gives the unrestricted
order. For \(b\ge b_0>0\) no one example attains this bound up
to a uniform positive factor at every tolerance. On
\([b/n,.01]\) the squared bound integrates to \(nb\log(.01n/b)\), whereas (42) allows only
\(O_{b_0}(nb)\).

*Changing a gap without reversing it.* Use the original golden
section of Section 10.1. For the horizontal construction put
\[
 q(t)=(M_*+\eta k(t))/n,\qquad S=\sup q<.01,\qquad
 f(y)=\sup\big(\{t:y<q(t)\}\cup\{0\}\big),
\]
where \(M_*\) is a large fixed constant. Choose the step of
Section 10.1 with \(S\) in place of \(s\), writing its horizontal
length as \(u'<.4D\). At \(.40<x<.42,\ 0<y<S\) move starting
sites horizontally by any magnitude in \([8,10]u'f(y)\) with
either sign. Use the same step from \(.66<x<.68\) for unmoved
comparison pairs. Repeat with the axes interchanged. These extra
moves have size at most \(.04D\) and occur in bands disjoint
from the switches on their axis. Product separation keeps every
rank unchanged by the extra moves.

*Restoring the area bound.* Perform all moves before the
contractions of Section 10.1. In a newly empty rectangle of
area \(wh>D\) consider the horizontal losses, interchanging
axes if there are none. If any came from \(.26<x<.28\),
the tall rectangle argument is unchanged. Its stationary
witness stays outside the new bands. In the short case trim
at most \((1+s)u\) on the exit side for these moves and
\(.04D\) on the opposite side. The same bound holds since
\(8((1+s)u/D+.04)<4\).

Otherwise choose a lost site of largest horizontal displacement
\(a\), starting at height \(y\). Put \(z=\max(y,M_*/n)\).
If \(h>8z\), the second site of Section 10.1 has run
\(d_0D\le l\le rD/(h-z)<.01\), so it stays away from switches
and vertical movers. Taking \(\epsilon=.04D<l\) gives
\[
             w\le l+a+\epsilon\le(8r/7+.08)D/h<D/h,
\]
a contradiction. Thus \(h\le8z\) and the top lies below \(9z\),
excluding vertical losses. Trimming \(a\le10u'f(y)\) on both
sides gives \(wh\le D+2ah\le D(1+64zf(y))\).

Accordingly subtract a further
\[
          80\int_0^{.01}q(t)\mathbf1_{Y<9q(t)}\,dt
\]
from the vertical derivative at \(Y\), and transpose for the
other axis. Throughout the short rectangle this reduction is at
least \(80zf(y)\), since monotonicity and the floor \(M_*/n\)
give \(q(t)\ge z\) for \(0<t<f(y)\).
The maps remain increasing. Each extra length loss is at most
\(720\int q^2=O(\eta^2 b/n+M_*^2/n^2)\). Choosing \(\eta\)
small and then \(K_0\) large leaves the area above \(A_n-b\).

*Detecting the changed gaps.* At tolerance \(t\) use the moved
and comparison pairs starting below \(q(t)\). Each list has
\(\gg nq(t)\) disjoint pairs by Section 5.4 and the constant
floor \(M_*/n\). The horizontal contractions act by translation
there. Before rescaling the two gaps have lengths
\((1\pm\delta)u'\) and \(u'\), where \(8t\le\delta\le.1\)
since \(f(y)\ge t\) whenever \(y<q(t)\).

Suppose an intact pair survives in each list. Undo the horizontal
rescaling also on the ideal gaps and call their lengths \(I,J\).
An actual length \(d\) allows an error of at most \(td/(1-t)\).
Hence
\[
          \bigl||I-J|-\delta u'\bigr|
             \le \frac{2.1t}{1-t}u',\qquad 0<|I-J|<.13u'.
\]
Orient both ideal vectors by increasing horizontal coordinate.
Their difference is nonzero. Back in unit coordinates its
vertical component has magnitude at most \(2/(1-t)\), and its
horizontal component at most \(.13u'/a_x\). This contradicts
product separation, since \(u'<.8/n\), \(a_x=1-O(b/n)\) and
\[
                   \frac{.26u'}{a_x(1-t)}<\frac1{2\sqrt5 n}.
\]
Thus one list loses at least one endpoint per pair. This works
at every tolerance on the same configuration, including at the
jumps of \(k\).

### A.2. The largest displacement on a tile

Suppose an \(n\)-point board satisfies the area bound and
\(A\ge A_n-b\) with \(0\le b\le c\log n\) and \(c\) small.
Put \(m=\lfloor\log_2 A\rfloor\). At each corner index the tiles
of Section 7.1 by the numbers of steps \(i,j\ge0\) from the two
caps. In inward unit coordinates their scales are
\(p_i=2^{-1-i},p_j=2^{-1-j}\), their level is \(t=m-2-i-j\ge0\)
and their depth is \(k_q=\min(i,j)\).

For the matching of Proposition 10 put
\[
        M_q=\max|\delta|_q=A\max(p_j|\delta x|+p_i|\delta y|).
\]
Take the maximum over pairs meeting \(I_q\) by either endpoint,
zero for an empty list. A retained tile must have full coverage
of both sets. Omitting a tile leaves the matching unchanged.

For every \(T\ge1+b\) we can achieve \(\sum M_q\ll T\)
on the retained tiles with at most
\[
             8m\log_2^+(m(1+b)/T)+O(m)                           \tag{45}
\]
omissions, where \(\log_2^+ x=\max(0,\log_2 x)\). For fixed
\(b\) this holds for all \(T\ge1\) with constants depending on
\(b\), by replacing \(T\) by \(T+b\).

Indeed each corner has \(2(m-2-2k)+1\) tiles at depth \(k\)
for \(2k\le m-2\), counting \(i=j=k\) just once. Thus at most
\(8m\) tiles occur at any depth. By (38) and its maximum bound,
\(M_q\ll K_q+2^{-k_q}H_0\) except on \(O(E)\) high tiles. Low
tiles number \(O(m)\). Outside these exceptions retain only depths
at least \(h=\lceil\log_2^+(m(1+b)/T)\rceil\). This costs at most
\(8mh+O(m)\) tiles. Since \(\sum K_q+H_0\ll E\ll1+b\), we have
\[
                  \sum M_q\ll E+m2^{-h}H_0\ll T .
\]

*An example preserving both orders.* For every \(0<b\le c\log n\)
there is one increasing deformation of a golden section in
\(\mathcal C_{n,b}\) forcing at least
\[
             8m\log_2^+(mb/T)-O_K(m)                              \tag{46}
\]
omissions whenever \(\sum M_q\le KT,\ T\ge1\). For fixed \(b>0\)
and \(K\) large enough for (45), the two omission bounds agree
to \(O_{b,K}(m)\). The example works for all \(T\) simultaneously.
At each \(T\) we may choose any one affine golden lattice of
density at most \(2n\) in unit coordinates
as a *common* target for all retained tiles. It suffices to
assign their actual points to sites of this lattice and measure
the maxima on those points alone.

The common lattice matters. With a separate translation on each
tile we could absorb \(a_q\) in (38), leaving total cost
\(O(\sum K_q)=O(1+b)\) after \(O(m)\) omissions. To detect the
remaining discrepancy we need points from two different tiles.

Take a boundary-free golden section of \(n\) sites and area
\(A_0>A_n-b/3\), of dispersion at most \(C/A_0\) in unit coordinates.
On both axes apply
\[
 z\mapsto z-\eta b(\psi(z)+1-\psi(1-z))/n,\qquad
 \psi(z)=\frac{\log(1+n\min(z,1/8))}{\log(1+n/8)}
\]
and renormalize. For small fixed \(\eta>0\) the maps are strictly
increasing and \(1\)-Lipschitz before normalization. Their image
lengths are \(a_x=a_y=1-2\eta b/n\). Taking preimages of empty
rectangles gives \(A\ge A_0a_xa_y>A_n-b\). In fact \(A=A_0a_xa_y\).
Inside \([.46,.54]^2\) a full golden box of area \(C/A_0\)
exists by bounded covering radius in balanced units, and the
maps act there by translation before rescaling.

*Comparing two tiles.* At each corner consider
\[
  4\le i\le h=\lfloor\log_2^+(mb/T)\rfloor,\quad
  j>i,\quad 2^t\ge C_1(2+b)^2
\]
with \(C_1\) a large constant. Fix \(i\) and put \(e_j=M_q/p_i\)
on each retained tile. We claim that two such tiles satisfy
\[
                e_j+e_\ell\gg b(\ell-j)/m
                    \qquad(\ell\ge j+3).
\]
We may assume both costs \(e_j,e_\ell\) are at most \(b\),
since \(\ell-j\le m\).

Choose an original site \(a\) with coordinates between .68 and
.72 of the respective scales \(p_i,p_\ell\), and a lattice step
\(v\) with \(|v_x|<.03p_i,\ .27p_j<v_y<.28p_j\).
Both search rectangles, one for sites and one for vectors,
have area above \(C/A_0\) since \(np_ip_\ell\gg C_1(2+b)^2\).
Then \(a\) lies in tile \(\ell\), while \(a+2v,a+3v\) lie
in tile \(j\). Their ordinates there are between \(.54p_j\)
and \(.93p_j\). All margins survive the \(O(b/n)\) deformation.

The relation \(a-3(a+2v)+2(a+3v)=0\) is preserved by any
affine map. On the three target sites this combination gives
a lattice vector since the coefficients sum to zero. A point in
tile \(j\) differs from its target by at most
\(e_jp_i/(A p_j)\) horizontally and \(e_j/A\) vertically, and
likewise for \(\ell\). Including the deformation, the vector
therefore has components
\[
                   O(bp_i/(np_\ell)),\qquad O(b/n).
\]
Their product is \(O(1/(C_1 n))\), so the vector vanishes by
product separation.

On the actual ordinates the same combination is therefore
\(O((e_j+e_\ell)/n)\). But the logarithmic contraction gives it
magnitude
\[
 \frac{\eta b}{n a_y\log(1+n/8)}
       \log\frac{(2+q)^3}{q(3+q)^2},
 \qquad q=\frac{1/n+y}{v_y}\le3\cdot2^{j-\ell},
\]
where \(y\) is the original ordinate of \(a\) and \(a_y\) the
vertical side length before rescaling. Indeed \(1/n<.01p_\ell\).
Since \((2+q)/(3+q)\ge2/3\), the logarithm is at least
\(\log(8/(9q))\ge(\ell-j)\log 2-\log(27/8)\).
This is \(\gg\ell-j\) for \(\ell-j\ge3\), proving the claim.

*Counting omissions.* If \(a_i\ge8\) tiles remain at \(i\),
pair the first \(\lfloor a_i/4\rfloor\) indices with the last
\(\lfloor a_i/4\rfloor\). Each separation is at least \(a_i/2\),
so \(\sum_j e_j\gg b a_i^2/m\). As
\(\sum_i p_i\sum_j e_j\le KT\), Cauchy-Schwarz gives
\[
          \sum_i a_i\ll h+\sqrt{mKT2^h/b}\ll_K m
\]
when \(h\ge4\). For each \(i\) there were
\(m-2-2i-\lceil\log_2(C_1(2+b)^2)\rceil\) candidates,
hence \(mh+O(m)\) in total since \(h=O(\log m)\).
The four corners and the two choices \(j>i\) and \(i>j\)
give eight disjoint lists. This proves (46), which is vacuous
for \(h<4\) after increasing the error constant.

*Combining the examples.* For \(K_0/n\le b\le c\log n\) incorporate
this last contraction by adding its derivative reductions to those
of Section 10.1 and Appendix A.1 before rescaling. On either axis
the total reduction is at most
\[
              6s+80(.01)^2+\eta b/\log(1+n/8)<1 .
\]
The extra length loss is \(2\eta b/n\), so the same choice of
small \(\eta\) and large \(K_0\) suffices. The maps are translations
on \([.46,.54]\) before rescaling. No moving point enters or
leaves the central square, so the same full box survives and
again \(A=A_0a_xa_y\) with the new side lengths. The added contraction
is also a translation on all the short intervals used to test
the switches and the relative errors.

The triples used for (46) have both inward coordinates below
\(1/16\). None moves before contraction, so the perturbation
of these points is still \(O(b/n)\). On each such interval the
extra cumulative loss \(g\) from the other constructions is
concave. Near zero its derivative is a sum of nonincreasing
cutoffs, and at the opposite end the extra loss measured from
that end is zero. Consequently
\[
                  g(y)-3g(y+2v_y)+2g(y+3v_y)\le0 .
\]
Subtracting \(g\) reinforces the positive contribution of the
logarithmic contraction. This proves (46) for the same
configuration as the bounds in Appendix A.1, with or without
switches. \(\square\)

**Availability.** The article and its source files are available at [10.5281/zenodo.25872371](https://doi.org/10.5281/zenodo.25872371).

**Use of AI tools.** The author chose the problem and guided the research. ChatGPT and Codex were used to develop and review the mathematical arguments, check the references and prepare the manuscript and figures.

**License.** © 2027 Fabian Fetik. This article is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## References

[BC] Boris Bukh and Ting-Wei Chao. [Empty axis-parallel boxes](https://arxiv.org/abs/2009.05820v3).
arXiv:2009.05820v3.

[BrS] Tom C. Brown and Peter Jau-shyong Shiue.
[Sums of fractional parts of integer multiples of an irrational](https://www.sfu.ca/~vjungic/tbrown/tom-27.pdf).
*Journal of Number Theory* **50** (1995), 181–192.

[BS] C. Baxa and J. Schoißengeier.
*Minimum and maximum order of magnitude of the discrepancy of \( (n\alpha) \)*.
*Acta Arithmetica* **68** (1994), 281–290.
[10.4064/aa-68-3-281-290](https://doi.org/10.4064/aa-68-3-281-290).

[DJ] Adrian Dumitrescu and Minghui Jiang.
[Computational Geometry Column 60](https://adriandumitrescu.org/column60.pdf).
29 October 2014.

[H] Tianyu Huang.
[The Optimal Dispersion Constant of the Unit Square](https://arxiv.org/abs/2612.48008v1).
arXiv:2612.48008v1.

[KW] Ralph Kritzinger and Jaspar Wiart.
[Improved dispersion bounds for modified Fibonacci lattices](https://arxiv.org/abs/2007.02297v3).
arXiv:2007.02297v3.

[LW] Thomas Lachmann and Jaspar Wiart.
[On the area of empty axis-parallel rectangles amidst 2-dimensional lattice points](https://arxiv.org/abs/2109.11222v1).
arXiv:2109.11222v1.
