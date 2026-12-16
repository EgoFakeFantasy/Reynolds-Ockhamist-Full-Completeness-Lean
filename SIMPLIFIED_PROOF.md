# Exact rays and full Ockhamist completeness

*A set-sized proof with arbitrary premises*

Local companion to the Lean development • 16 December 2026

## 1. The question and the answer

A covering family of maximal histories can miss a history. Consider the
natural-number spine of a comb, with one terminal exit at every tooth.
Designate just the histories which exit, and put $p$ precisely at the exits.
At the root $\Box Fp$ holds. Admitting the infinite spine on the same tree
falsifies it. We must be allowed to extend the tree, not just open up the
quantifier over histories.

We prove strong completeness for the original system below. The key step is
a representation theorem: a nonempty saturated bundle satisfying the cycle axioms
has a full extension preserving every old designated history, the complete
spectrum, and the three exact images at every labelled occurrence. The
simplification is to **store a moment together with its past**, using an
integer level only inside one condensation node. A needed copy always
fits: if no higher level is left at that node, every required colour
already returns cofinally. Only strictly higher nodes can still be needed.
All extensions therefore live in one set. A maximal extension argument takes the place of ordinal addresses, their classification and
a separate termination ordinal.

### Language and frames

A tree is a strict partial order with linearly ordered strict pasts and
a common weak predecessor for each pair of points. A history is a maximal
chain, by inclusion, not a chosen path code. It contains every predecessor of
each of its points, by past linearity and maximality. A bundle designates a
covering family of histories. It is full when it designates **all** histories.
We evaluate at pairs $(x,h)$ with $x\in h$ and $h$ designated. Valuations of
atoms $p_n$, $n\in\mathbb N$, depend on $x$ alone.

Primitive connectives are $\neg,\land,G,H,\Box$. The boxes quantify,
respectively, over the strict future on $h$, the strict past on $h$, and
the designated histories through the very same $x$. Write $F,P,\Diamond$
for the three duals, $G^*a=a\land Ga$, $H^*a=a\land Ha$,
$\bot=p_0\land\neg p_0$, and $\top=\neg\bot$. Empty conjunctions mean
$\top$; other Boolean connectives are abbreviations.

The base $B$ has propositional tautologies and distribution for all three
boxes. Its remaining axioms are:

* $Ga\to GGa$;
* $a\to GPa$ and $a\to HFa$;
* for $E=F,P$,
  $Ea\land Eb\to E(a\land b)\lor E(a\land Eb)\lor E(b\land Ea)$;
* $\Box a\to a$ and $\Diamond a\to\Box\Diamond a$;
* $Pa\to\Box P\Diamond a$, $G\bot\to\Box G\bot$, and
  $p_n\to\Box p_n$ (atoms only).

The rules are modus ponens, the three necessitations and the following
**theorem** rule: from $\vdash(p\land H\neg p)\to a$ infer $\vdash a$ when
$p$ does not occur in $a$. There is no unrestricted substitution rule.
The full system $R$ adds the following instances for each positive $n$ and
each list of formulas $a_j$ indexed modulo $n$:

```math
 \Box G^*\bigwedge_{j<n}(\Diamond a_j\to\Diamond F\Diamond a_{j+1})
 \quad\longrightarrow\quad
 \Diamond G^*\bigwedge_{j<n}(\Diamond a_j\to F\Diamond a_{j+1}).
 \tag{LC}
```

No distinctness or disjointness is required. This includes $n=1$.

**Theorem.** For every set $\Gamma$ of formulas and every formula $a$,

```math
 \bigl(\exists\text{ finite list }L\text{ from }\Gamma:
         R\vdash(\bigwedge L)\to a\bigr)
 \quad\Longleftrightarrow\quad
 \Gamma\models_{\rm full} a .
```

The right side uses local truth at one pair, in every full tree and
valuation. Moreover, $\Gamma$ is jointly satisfiable at one full pair iff
every finite part is. The result holds separately at every model universe
of the formalization.

### Soundness

Time is linear on a history. Historical alternatives form an equivalence
class, share the same actual past points and agree on atoms. If one history
ends at $x$, there is no point above $x$: otherwise it could be appended.
These observations verify the axioms of $B$. The theorem rule is sound by
changing the fresh atom to hold exactly at the point in question; this
does not change $a$. Necessitation is also only applied to theorems.

For (LC) at $x$, mark $y\ge x$ with $j$ if $\Diamond a_j$ there. The
antecedent gives a strictly higher point marked $j+1$ above every such
mark: a chain through $x,y$ extends to a maximal history, admissible by
fullness. Call a chain above or at $x$ fair if strictly above each member
each mark occurs on the chain. The empty chain qualifies and nested unions
preserve fairness, so take a maximal fair chain. Extend it together with
$x$ to an actual maximal history. A point of this history at or above $x$
lying weakly below a fair-chain point has all the required later marks.
A point strictly beyond the entire fair chain cannot carry a mark: starting
there and cycling forever would enlarge the fair chain. This proves the
consequent, including when the fair chain is empty. We never assume an
arbitrarily chosen increasing sequence exhausts a history.

## 2. A bundled source, with the designated pair retained

We recall the bundled argument to specify exactly what is needed before
the extension. In this section consistency of a formula $a$ means
$B\nvdash\neg a$.

### 2.1 Naming and unfolding

A request is a finite guarded path: a formula, or
$b\land\langle d\rangle r$ with $r$ a request and $d$ one of the three
directions. A tag conjoins $N(p)=p\land H\neg p$ at its final formula.
A consistent conjunction $a\land r$ stays consistent after some such
tagging. Indeed

```math
 \operatorname{Cons}(u\land\langle d\rangle v)
 \ \Longleftrightarrow\
 \operatorname{Cons}(v\land\langle d^{-1}\rangle u)
```

by normality and the two converse units (for the historical direction the
unit follows from its S5 axioms). Move the finite guards to the far end,
apply the contrapositive of the theorem rule with a fresh atom there,
and move back. This uses no rule with open hypotheses.

Starting from a consistent seed, enumerate all requests. At each step
conjoin the tagged request if the untagged conjunction is consistent;
otherwise conjoin the negation of the untagged request. Form the theory of everything entailed
by some stage. It is Boolean-complete since paths of length zero are
included, closed under theorem consequence, and every request it accepts
has a tagged witness in the theory. Use all such named theories as worlds.
Write $xR_d y$ when each $[d]b\in x$ has $b\in y$. The usual existence
property holds **within these worlds**: starting with
$\langle d\rangle a\in x$, run the same construction for $a$ with the
permission test $\langle d\rangle(-)\in x$. It implies consistency, passes
to consequences and permits one side of each split by normality. Tagging
is permitted by the named request property of $x$: prepend a trivial
guard and this outer step, keeping the current finite conjunction as
part of the next guard. Thus every member of the resulting $y$ is
$d$-possible at $x$, as required.

The future and past relations are converses, and the historical relation
is an equivalence. The future is transitive and irreflexive: each world
has some $N(p)$, precluding itself as predecessor. Both temporal cones are
linear. Indeed, for distinct incomparable $d$-successors $y,z$ of one
world, choose $[d]u\in y$ with $u\notin z$, $[d]v\in z$ with $v\notin y$,
and $e\in y\setminus z$. Apply the linearity axiom to
$e\land[d]u\land\neg v$ and $\neg e\land[d]v\land\neg u$. All three
disjuncts are impossible. Thus temporal comparability (including equality)
partitions the worlds into strict linear columns.

Project to instants, the historical equivalence classes. Atoms and past
occurrence of atoms agree at an instant by the atomic axiom and the
past-sharing axiom. Hence $N(p)$ agrees too, and a column visits each instant
at most once. If $x,y$ have the same instant and $z<x$, choose a name
$N(p)$ of $z$. For each $a\in z$, apply past-sharing to
$P(N(p)\land a)$ at $x$. On the column of $y$ this gives a predecessor
with a historical alternative satisfying $N(p)\land a$. The predecessor
itself has the name, hence is the same $t$ for every $a$; all members of
$z$ are historically possible at $t$, so $z,t$ have the same instant.
Consequently strict time projected by existence is irreflexive,
transitive and past-linear, and every projected column is downward closed.
The terminal axiom makes terminal status constant at an instant. Two
worlds with the same instant and the same projected column agree by
induction on formulas: the columns have corresponding times and historical
alternatives depend only on the instant. In particular terminal alternatives
coincide.

Start at a world for the seed. An itinerary is a finite sequence of
switches at strictly increasing instants, each to a column through the
switch instant having a strict future there. At time $t$ of the final
column record $(t,\text{switches strictly before }t)$. Use all points so
obtained, ordered by strict time and restriction of the later record to
the earlier time. Restriction composes; past linearity follows from
comparability of instants below a common one. Every point has an ancestor
or itself on the initial column before any switch in its record, giving
common past.

Designate the whole path of each itinerary. These paths are downward closed.
Each has a point seeing its whole switch list, since the last switch has
a future. If a point comparable with a whole path were outside, it would
be above the path. Its list must extend the whole list at that visible
point. With no additional switch it is on the path. The first additional
switch would be through the old final column, which has a later point by
the terminal axiom. At that later point the two records must both include
and omit the extra switch, impossible. Thus the paths really are maximal.
Equal paths have equal lists by comparing points seeing each full list.
At each path point read the world on its final column. Temporal images
are exact. Every historical alternative is available by cutting the
itinerary at the point and switching there, unless it is terminal, in
which case there is only one alternative. The truth induction therefore
realizes the seed in a covering bundle. This is the internal result
`Native.bundled_complete`, not an assumption about full semantics.

### 2.2 All premises in one model

Suppose no finite list from $\Gamma$ implies $a$ in $R$. Enumerate the
whole language, and at step $n$ filter its first $n+1$ terms separately
for membership in $\Gamma$ and for theoremhood in $R$, obtaining lists
$\Delta_n,\Theta_n$. This is classical selection, not a decidability
assumption. Empty lists and repetitions cause no problem.

Put $\operatorname{Glob}b=H^*\Box G^*\Box b$. It is equivalent to truth
everywhere in the bundle: pass to a common weak predecessor, change history,
go weakly forward, and change history again. Every $R$-theorem has an
$R$-provable globalization. The formula

```math
 \neg((\bigwedge\Delta_n)\to a)\ \land\
 \bigwedge_{b\in\Theta_n}\operatorname{Glob} b
```

is $B$-consistent, since a refutation would, by Boolean logic and the
globalized theorems, prove the forbidden implication in $R$. Section 2.1
gives a bundle with a named pair realizing this formula.

Take their ultraproduct over a nonprincipal ultrafilter on $\mathbb N$
(extend the cofinite filter by maximality). Use two sorts, moments and
designated histories, with incidence, order and unary atom predicates.
These are first-order requirements: histories are extensional, cover the
tree, are chains, and contain every point comparable with all their
members. Thus their interpretations really are maximal chains in the
product; **not** all maximal chains are asserted to occur. Interpret the
named pair coordinatewise. Translate $F,P$ by quantifying a point on
the current history with the indicated strict inequality and $\Diamond$
by quantifying an incident history. Truth transfers: on representatives
the atomic clauses are the definitions, Boolean clauses use the
ultrafilter laws, and existential truth on a large set gives a product
witness by coordinatewise choice, using default elements elsewhere.
Both sorts are inhabited by the named pair. Every premise holds at
the resulting pair, $a$ fails there, and every $R$-theorem holds globally,
since the corresponding conditions hold on tails.

The resulting bundle is **domain-saturated**: in each of the three
modal domains of every occurrence, a family of formulas jointly realizable
there in each finite part is realized there all at once. Indeed the
translation gives countably many tests in one variable of the appropriate
sort with fixed parameters and the domain condition included. For each
coordinate $n$ realize the longest initial segment of length at most $n$
realizable there, choosing a default if necessary. For any fixed $k$ the
coordinates realizing the first $k$ tests form a large set by finite
satisfiability and transfer, and so do those with $n\ge k$. This proves
the claim, including finite families by repetition. The empty finite
test requires that the domain is inhabited.

## 3. Spectra and the initial kernel

Fix for now **any** domain-saturated bundle $M$ with an occurrence.
Write $S$ for the set of complete theories of its designated occurrences.
Give it the topology of formula tests $[b]=\{s:b\in s\}$. These tests form
a countable clopen base closed under Boolean operations.

### 3.1 Exact images and compactness

For a type $s$ and $E=F,P,\Diamond$, the set of types reached from *any*
representative is exactly

```math
 E(s)=\{t\in S:\text{for all }b\in t,\ Eb\in s\}.
 \tag{1}
```

For the reverse inclusion use a finite conjunction of members of $t$,
then saturation, then completeness under negation. In particular the
relations are closed, and each image is compact: a family of clopen
conditions with the finite intersection property in that image is realized
by saturation. This clopen criterion implies compactness by refining an
open cover to basic clopens. Write $C(s)$ for the third image.

Images of compact sets are compact as well. For finitely satisfiable
tests in such an image, the source points that hit the conjunction of a
finite sublist form a clopen set, by (1). Compactness finds a common source
and saturation gives the desired target. The same argument or a finite
union allows the current point as well. From one fixed pair every pair is
reachable by weak past, current, weak future, current, as in §2.2.
Thus $S$ itself is compact. This argument needs no first-order
saturation of the particular bundle.

Write $s\rho t$ for $t\in F(s)$. Then $P$ is its converse, $\rho$ is
transitive, and $C$ is an equivalence, by (1) and the actual relations.
A designated history through $s$ realizes exactly
$P(s)\cup\{s\}\cup F(s)$. This set depends only on the temporal component:
whenever $s,t$ are comparable in either direction they have a common
representative history, giving equality of these sets. Write $L_i$ for
such a component. Its weak order $\rho\cup{=}$ is total. It is a preorder:
different occurrences of the same type may witness $s\rho s$.

A **colour** is the vector of truths $\Diamond b$ at a point. By (1),
equal colour means the same set of currently realizable types, exactly
one $C$-class. The colour space is a compact Hausdorff image of $S$ in a
Boolean cube. Similarly index a component by the vector
$Pb\lor b\lor Fb$. Equal vectors give equal components: every finite
type test is hit on one history iff hit on the other, and the three-piece
ranges are compact. This gives a compact Hausdorff parameter space $I$.
Any clopen region $V$ of $I$ is defined by a Boolean combination $\chi_V$
of finitely many of those coordinates, by compactness. It is history-
constant, **not** necessarily independent of history.

### 3.2 Future and colour determine the past

We shall use this identification test: a relation matching colours and
matching all strict future types in both directions, up to the relation
itself, relates only equal types. Such pairs agree on the Boolean and
$F$-closure of the tests $\Diamond b$ by induction. Call this fragment
agreement. It matches current alternatives by full type by (1); future
witnesses can be matched in the fragment by realizing their fragment
theory, using conjunctions and saturation.

For the past step, first take two fragment-agreeing pairs at the same
moment $x$. Their histories share the past, and fragment agreement
propagates to each shared $y\le x$. Induct on the fragment. In the
future case a witness in $(y,x]$ transfers by induction; a witness
above $x$ transfers by the agreed future test at $x$. Now for agreeing
pairs at different points, change history at the first point to realize
the whole type of the second pair. Propagate agreement down the common
past and transfer that new history's past witness by (1) to the second
pair. This matches strict past witnesses in the fragment both ways.
Induction on all formulas finishes: atoms are equivalent to their
historical possibility, and $\Diamond b$ was included for arbitrary $b$.
In particular mutually $\rho$-accessible types of the same colour are
equal, since their strict future sets coincide.

### 3.3 Nodes and first classes

Put $A\,R_c\,B$ when an actual earlier point of colour $A$ and a later
one of colour $B$ exist. We may choose a designated history through the
later point. An occurrence of the later colour at **any** prescribed point
admits a strict ancestor of the earlier colour: use (1) first for $C$,
then for $P$. Dually each earlier-colour point has a future witness on
some history. This makes $R_c$ transitive. It is closed, being the
projection of the compact graph of $\rho$. Collapse mutual reachability
under $R_c\cup{=}$ to obtain nodes $D$, ordered by reachability; write
$\nu(s)$ for the node of a type or its moment. Equivalently use the
principal lower sets under this preorder, ordered by inclusion. The
quotient is compact Hausdorff with closed order: the equivalence is
closed and the order is the compact image of the preorder. For clarity,
in a compact Hausdorff space a closed equivalence has a closed quotient
map (saturations of closed sets are compact); disjoint neighbourhoods of
two compact classes can therefore be shrunk to saturated neighbourhoods.

The lower cone of any node is linear by realizing earlier colours on a
single actual past. A component meeting a node meets every earlier node, and
$s,t\in L_i$ with $\nu(s)<\nu(t)$ implies $s\rho t$, by totality and
monotonicity. A node is **cyclic** if its colours have self-reachability;
in that case every ordered pair of its colours is related by $R_c$,
including equal ones. A noncyclic node consists of a single colour with
no self-reachability. In a single component its slice then contains just
one type. Write $L_i^D,L_i^{<D},L_i^{\ge D}$ and so on for slices.

Fix a cyclic $D$ and an incident $i$. The compact nonempty slice $L_i^D$
has first and last weak-order classes: the closed lower sections have the
finite intersection property by totality, and likewise the upper ones.
Choose a first type $u$. On any occurrence of it, every colour of $D$
occurs at a strict ancestor. Those ancestors lie in its first class;
in particular $u\rho u$ by firstness and transitivity. The first class
$K_i^D$ therefore has exactly one type of every colour of $D$, by §3.2.
For every $u\in K_i^D$,

```math
 F(u)=L_i^{\ge D},\qquad P(u)=L_i^{<D}\cup K_i^D .
 \tag{2}
```

This is about **type images**; the order on moments stays strict.

One further consequence, called absorption, will be useful. If every
type of $L_i^D$ has a strict future in that slice of each colour of $D$,
then $L_i^D=K_i^D$. Relate equal types and also same-coloured members of
the slice. Futures in the slice can be matched by colour by hypothesis;
those at higher nodes match by exact type by strict node order. Section
3.2 makes the relation equality. Every slice type equals the first type
of its colour.

## 4. Zero segments from the original cycle scheme

Call an incident parameter $i$ **zero at $D$** when $L_i^D=K_i^D$, that
is, all types in that slice are mutually strictly accessible, including
themselves. It need not have an empty higher part. We show that if (LC)
holds everywhere then each cyclic $D$ has a zero parameter.

Let $S_D=\nu^{-1}(D)$, let $I(D)$ be its image in $I$, and for a closed
set of types write $\operatorname{hit}$ for its parameter image. For each
formula $b$ set

```math
 B_b=\operatorname{hit}(S_D\cap[b])\ \cap\
     \operatorname{hit}(S_D\cap[\neg Fb]).
```

These sets are closed by compactness. Their union is the nonzero
parameters: if $s,t$ in the slice fail $s\rho t$, (1) gives such a
$b\in t$ with $\neg Fb\in s$, and the converse is immediate.

If there were no zero parameter, some $B_b$ would contain a nonempty
relatively open part of $I(D)$. Otherwise successively choose nested
nonempty relative clopen subsets avoiding the enumerated closed sets;
compactness contradicts coverage. Thus there is a clopen $V\subseteq I$
with $\varnothing\ne V\cap I(D)\subseteq B_b$. Set
$g=\Diamond F(\chi_V\land b)$. This test is settled, i.e. independent of
history at a fixed point. It holds throughout $D$: choose one incident
parameter in $V$, realize its first-class type of the current colour at
this very point, and use (2) to see its $b$-witness. It is false at every
strictly higher node. Indeed a history witnessing it would have parameter
in $V$, meet $D$ by downward closure, and contain a type above $D$
satisfying $b$. The slice type with $\neg Fb$ in that component would
see it, a contradiction. No claim outside the upward cone is needed.

For a nonempty basic clopen colour region $U$ relative to $D$, let
$g_U$ be $g$ conjoined with its finite Boolean test on $\Diamond$-coordinates.
Then $g_U$ marks exactly $U$ in that cone. Include $U=D$ itself. At a
fixed point of $D$ take any finite list of these requests, preceded by
$g$. Use this very list in (LC). Its entries are settled, so each is
equivalent to its own historical possibility. Whenever one is true at
a reachable point, that point lies in $D$, and switching to a suitable
first-class type supplies a strict future of the next requested colour.
Thus the antecedent holds. The consequent supplies one designated history
on which, from **every** $D$-point at or above the chosen point, each
request is met strictly later in $D$, by advancing from the first entry
through the list. The list may overlap and repeat. No common refinement
is needed.

Apply current-domain saturation to the requests
$G^*(g\to Fg_U)$ at that point. One history works for every $U$. In the
compact $D$-slice of its component choose a type in the last weak-order
class. There is an occurrence of that class at or beyond the chosen point:
use a later witness if the current class is earlier. Every requested later
witness is in the last class. The request for $D$ gives strict recurrence,
and the compact colour image of the class meets every nonempty basic
clopen, hence equals all of $D$. Every type of the slice can therefore
reach all those colours strictly. Absorption gives a zero parameter,
contradicting the assumption.

Only existence of one such parameter at each cyclic node is used below.

## 5. What can be read on a missing history?

Let $b$ be an **actual** maximal history not designated by a nonempty
saturated bundle. It has no last point: a covering designated history
through that point would contain the whole of $b$. Its node image is a
chain closed downwards. It has a least upper bound $D$, possibly absent
from the history. Indeed a cluster point of its tails exists by compactness,
and is the least upper bound since all upper and lower sections are closed.
For any node strictly below $D$ some point of $b$ has strictly higher node,
by linearity of the lower cone.

The node $D$ is cyclic. If attained, use a later actual point. Otherwise
fix a component meeting $D$, and on the cofinal chain of strictly lower
nodes choose one type per node in this component. A cluster point $s$ of
the tails has node $D$ by the same closed-order argument. Every chosen
type strictly reaches $s$, by closedness and strict node order. Taking
the limit in the first coordinate gives $s\rho s$. There was no need
to put an imaginary endpoint on the history.

### 5.1 Labelling for any incident parameter

Fix *any* $i$ meeting $D$. At every point whose node lies at or below $D$
we can place some occurrence of parameter $i$ at that exact point:
realize its colour in the component by uniform ancestry (or (2) at $D$),
then use (1) for $C$.

Here is the required agreement lemma. Two designated histories through a
point $y$ with the same component agree in complete type at every point
of strictly earlier node. Take a first type $t$ of their common slice at
$\nu(y)$. On both histories this type occurs at or before $y$, by (1).
At the earlier of those two occurrences both histories have the colour
of $t$, and the second history's type is weakly before $t$ and weakly
after it by firstness. They agree by §3.2. The common-past argument of
§3.2 propagates this agreement to every earlier-node point. The statement
does **not** require the two histories to agree at $y$.

For $x\in b$ strictly below $D$, choose a guard $y\in b$ of strictly
higher node and a designated history of parameter $i$ through $y$.
Read its type at $x$. Any two choices share the earlier guard, so the
lemma makes this type unique. At points of $b$ in $D$ use instead the
unique first-class type of their colour, represented there. Denote the
labelling by $\ell_i$. For $s=\ell_i(x)$,

```math
\begin{aligned}
 L_i^{<D}&\subseteq\ell_i[b]\subseteq L_i^{<D}\cup K_i^D,\\
 \ell_i[b_{<x}]&=P(s),\\
 F(s)\cap L_i^{<D}&\subseteq\ell_i[b_{>x}]\subseteq F(s),\\
 L_i^{\ge D}&\subseteq F(s).
\end{aligned}\tag{3}
```

Here and below images are sets of **types**, though representatives are
chosen at the specified physical points. To verify (3), read two ordered
pre-boundary points using a single higher guard. Comparisons with or
inside the first class follow from strict node order and (2). Any type
strictly below $D$ occurs on a history through a guard of higher node,
necessarily before that guard, hence on $b$ with its prescribed label.
Likewise a requested past of a pre-boundary point occurs below that point
on its guarding history. For a requested future of node below $D$, take
a guard above the **requested** node, read $x$ on that history and apply
(1); the future witness precedes the guard. At a $D$-point each
$D$-colour occurs at a strict ancestor on $b$, giving the first class in
the past. These are all obligations in (3). In particular a prefix is not
yet a complete history merely because the past is correct.

Say that $b$ is **cofinal in colour at $D$** when it reaches $D$ and,
after each $x\in b$, every colour of $D$ occurs strictly later on $b$.
For a zero parameter, (3) gives exact futures on $b$ alone if and only if
it is cofinal in colour and $L_i^{>D}$ is empty. Necessity follows from
the last line of (3) and the upper bound; sufficiency follows from
first-class uniqueness. This criterion explains both why a single
appearance of each colour will not do and why a nonterminal zero
parameter still requires an attachment.

## 6. A single carrier for all extensions

From now on $M$ is the fixed saturated source with an occurrence and a
zero parameter at every cyclic node. New labels are **occurrences of
$M$**, not formulas evaluated in truncated subtrees. Write $T$ for its
moment set. A tag is $(n,x)\in\mathbb N\times T$, of node $\nu(x)$.
Order tags by strictly increasing node, or at the same node by increasing
integer, or at equal node and integer by strict source time. Denote this
strict partial order by $\prec$.

A point is a tag together with a set of tags:
$u=(\tau_u,A_u)$. Write $o(u)$ for its source moment, $n(u)$ for its
level and $d(u)$ for its node. The **fixed** strict order is

```math
 u<v\quad\Longleftrightarrow\quad
 \tau_u\prec\tau_v,\qquad \tau_u\in A_v,\qquad
 A_u=A_v\cap\{\tau:\tau\prec\tau_u\}.
 \tag{4}
```

Restriction composes, hence (4) is transitive and irreflexive. Among
predecessors of a given point a tag determines the entire point.

An ordered line is a chain downward closed even in this ambient order,
with two further properties:

1. each tag recorded at a member is witnessed by an actual predecessor;
2. if $u<v$ have equal node and $n(u)<n(v)$, then for each colour of
   that node there is a point of that colour strictly between $u,v$.
   Here a point's colour is that of its source moment.

An **exact ray** is such a line with, at each member $u$, a source
occurrence at $o(u)$. Earlier labels strictly reach later labels by
$\rho$, and the sets of types on either strict side of every member are
exactly its $P$- and $F$-images. A stage is a set of rays satisfying:

* the origins of active points (the union of the rays) cover $T$;
* every two active points have a common active weak predecessor;
* inclusion of the paths of two rays implies equality of the labelled rays;
* through every active $u$, each source occurrence at $o(u)$ is the
  actual label of some ray there.

The active points form a tree: predecessors of one point all lie on
any ray through it. Each ray is a maximal chain. Otherwise a comparable
outside point would have to be above the entire ray by downward closure,
so its own ray would strictly contain that ray. Designate exactly the ray
paths; the inclusion condition makes the reading unambiguous. Value
atoms by origin. The temporal images are exact on each ray. The current
image is exact by the last condition and (1). Induction on formulas
therefore identifies truth with source truth at the label. Every source
occurrence occurs by the first and last conditions. Each modal domain is
saturated: transfer any finitely realizable tests to the corresponding
source image, use saturation there and lift the type back. Each stage is
thus an actual saturated bundle, not just a diagram.

In particular we may apply §5 inside any stage. Reading back to $M$
preserves and reflects type, colour, strict type flow, component identity
and node order: the same spectrum and (1) give the same relations; colour
reachability is the projection of strict flow. Thus the resulting receiver
$D$ and all the parameters in (3) refer to the *fixed* source. In detail,
to request a component touching $D$ or a higher node, take an occurrence
of that component at $D$, lift it by surjectivity, use its component in
§5, and read the labels back. They now lie literally at the origins of
the points on $b$. All type witnesses transfer back by surjectivity and
truth. No new choice of a parameter space is needed at a limit.

## 7. One simultaneous extension

### 7.1 One copying operation

Take an ordered stem $b$, an upward-closed source part $U$, and a level
$k$ such that all stem tags precede $(k,y)$ for $y\in U$. For $y\in U$
make the point

```math
 j(y)=\bigl((k,y),\
   \{\tau_x:x\in b\}\cup\{(k,z):z\in U,\ z<_M y\}\bigr).
 \tag{5}
```

Its strict predecessors in the entire carrier are **exactly** the stem
and the copies of retained strict source predecessors. For a stem member
restrict the recorded set to tags preceding its tag: the copy tags
disappear, and the remaining stem tags are precisely its recorded past
by the line axioms. For a retained $z<_M y$ the restriction keeps the
stem and exactly the retained predecessors of $z$, by past linearity
below $y$ and strict preservation of time in the tag order. This proves
the stated comparisons by (4); uniqueness at each predecessor tag rules
out others. In particular $j$ preserves and reflects strict time.

Call a designated source history good if it meets $U$. For each good
$g$ take the stem followed by $j[g\cap U]$. These paths are chains, are
downward closed and have all their past tags witnessed, by the predecessor
calculation. For the renewal condition it suffices that whenever a stem
point and $j(y)$ have the same node, every colour of that node occurs at
some retained strict predecessor of $y$. Within a single copy the level
is constant.

For the initial stage take the empty stem, $U=T$, $k=0$, and label every
copy along $g$ by $(y,g)$. The stage axioms follow immediately from the
source bundle, including maximality of the designated histories and their
coverage. This embeds the original tree as a downward closed subtree.

For subsequent copies $U$ is the upward closure of a nonempty chain of
**anchors**. On any good history a point not retained lies strictly before
every anchor. Indeed the history contains some anchor, and the point is
strictly before that anchor. It is comparable with every earlier anchor
by past linearity and cannot lie at or above any of them. Thus the
discarded part belongs to **every** good history. Inclusion of retained
paths therefore implies inclusion of the entire histories, hence equality.
Each copy point has the complete current image if we take **all** the
good histories: every occurrence at $y\in U$ belongs to such a history.

### 7.2 Choosing the copy or finishing directly

Take an omitted actual history $b$ in a stage. It is an ordered stem:
downward closure follows from maximality, and both the recorded past
and renewal can be read off any ray through the later point. Let $D$ be
its receiver from §5.

**Ordinary copy.** If cofinality in colour fails, the levels of the
$D$-points of $b$ are bounded. Otherwise, after any point take two
$D$-points successively exceeding the preceding level. These are later
in the chain by (4) and the upper bound $D$. Renewal strictly between
them gives *every* colour, a contradiction. This includes the case that
$b$ never reaches $D$, when the level condition is vacuous.

Choose a level $k$ above all those used at $D$. Fix a source point $t$
of node $D$. Take as anchors all strict predecessors of $t$ of node
$D$, a nonempty chain by cyclicity. On every good history the retained
points are exactly those of node $\ge D$. In fact an omitted point of
such node would have to precede all anchors, hence itself be a strict
predecessor of $t$ of node $D$. Each retained point of node $D$ has a
retained strict predecessor of each colour there: first take an anchor
weakly below the point and use a strict ancestor of the desired colour
at that anchor. These are themselves anchors. This proves renewal;
the level choice gives the strict tag gap. It is immaterial how often
a lower node has been copied.

**Direct designation.** Otherwise $b$ is cofinal in colour. Choose a
zero parameter at $D$ and a designated source history witnessing it.
If it has no higher point, (3) and the criterion in §5.1 give an exact
ray with path $b$. Do not add points.

**Strict copy.** If that history has a higher point, take as anchors
*all* its points whose nodes are strictly above $D$. On each good history
the retained part is exactly the part strictly above $D$: any omitted
higher point would be before every anchor, hence on the witnessing history
and itself an anchor. Use level zero, since the tag gap is now strict
in the node coordinate. Renewal across the boundary is vacuous.

Every good history in this last case has a zero parameter at $D$, not
just the original witness. Indeed it shares an anchor with the witness
and hence the physical $D$-segment before it. At each point of that
segment every colour recurs strictly later there by (2) and the witness's
zero property. These are facts about **moments** shared by the good history,
not equalities of its temporal theories with the witness's. Since the good
history realizes its entire component, strict recurrence holds by colour
for every type of its own $D$-slice. Absorption in §3.3 makes that slice
zero.

### 7.3 Exactness at each pair

For each good $g$ use (3) for **its** parameter on the stem and give
$j(y)$ its source occurrence $(y,g)$. These are external source labels.
The stem keeps exact pasts, and all new comparisons are safe by (3) or
actual source order. Each future demanded at a stem point is in the
same component. Realize it on $g$. If retained, the copy supplies it;
if discarded, its node is strictly below $D$ and (3) supplies it after
the given point, or it is in the zero slice of the strict-copy case,
where cofinality supplies it after that point. At a copy point every
requested future stays in $U$ by upward closure. A requested past can
be realized before the source point on $g$ by (1); if retained, it is
copied, and otherwise its type occurs in the stem by the first line
of (3) or by recurrence of the zero slice. This verifies both inclusions
of the two strict temporal images at *every* point, not only the total
range of the concatenation. At a stem point the chosen occurrence is
at its origin; no new current type is introduced. All old current
witnesses remain. At new points use all the good histories as in §7.1.

### 7.4 Taking all packets at once

For each old maximal history keep its original ray if designated, and
otherwise choose its direct ray or the full family of rays from its
copy. Call this its packet. Every packet is nonempty. No copy point can
be an active old point: it is strictly above an entire old maximal chain.
No fresh point can be below an old point by downward closure of the old
active set. The old predecessors of every fresh point are exactly the
receiving history. Thus fresh points from distinct packets cannot coincide
or compare, since the receiving maximal chains would be included one
in the other. This proves disjointness even when the same numerical
level and source moment have been used on different branches.

Take the union of the packets. An inclusion of paths restricts to an
inclusion of old maximal histories, hence is internal to one packet and
gives equality by §7.1. Every new point has an old ancestor, giving a
common past by taking common predecessors in the old tree. Origins are
still onto, and current witnesses were checked above. Thus this is
another exact stage. Its rays restrict to whole old histories and every
old history is obtained as a restriction. Each formerly omitted history
either is now designated or has a point above all of it. If any was
omitted, this is a **strict** increase of the set of rays, including
when the repair added no points.

## 8. Unions and termination

Say $S'$ extends $S$ if it includes all its rays and each ray of $S'$
restricts to an actual maximal history of $S$. The point embedding is
inclusion, preserving and reflecting order, valuation and all old
designated occurrences with the same labels.

**Trace lemma.** Every actual maximal history of $S'$ restricts to a
maximal history of $S$, whether designated or not. If entirely old,
maximality is immediate. Otherwise take a new point $y$ of it. Its old
trace is precisely the set of old predecessors of $y$: all belong by
downward closure and no old point can be above $y$. This coincides with
the trace of a designated ray through $y$, which is maximal by the
extension requirement. In particular extension is transitive.

**No delayed bypass.** Suppose $S\subseteq S'\subseteq S''$ are such
extensions and $S'$ has a point above all of an old history $b$. Any
actual history of $S''$ containing $b$ must pass through a point in
$S'\setminus S$ whose old past is exactly $b$. Its trace on $S'$ is
maximal by the trace lemma. If it were entirely old it would equal $b$,
contradicting the point above $b$ already present in $S'$. Every new
point on that trace has old predecessors exactly $b$ by the same lemma
and maximality of $b$. In a sweep it therefore enters that very packet.
No earliest new moment is assumed to exist.

**Union lemma.** A nonempty chain of stages nested by ray inclusion
has a stage as its union. A ray brings all its past and temporal
witnesses with it. Two active points, or any two rays to be compared,
occur in a common stage, so common past and the inclusion condition
persist. Each current obligation at an active point has all its
witnesses already in the stage activating it. Surjectivity persists.
Hence §6 applies to the union. For a chain of extensions this union
extends every member: a ray from an earlier member persists, one from
a later member restricts to a whole history. The lemma does **not** state
that the union is full.

**Termination.** Fix the initial stage. Consider by inclusion all
sets of exact rays that are stages extending it. This is a nonempty
**set**: the ambient points belong to

```math
 (\mathbb N\times T)\ \times\ \mathcal P(\mathbb N\times T),
```

and paths and labellings take subsets and functions over fixed sets.
Even for a chain nested only by inclusion, the union extends the fixed
initial stage, since each ray already restricts to a whole initial
history. By the union lemma and the maximal principle there is a maximal
such stage. If an actual maximal history were missing, §7 would strictly
enlarge this stage, still extending the initial one by transitivity.
Consequently **every actual maximal chain is designated**.

The role of the level bound in §7.2 is essential: a bare appeal to
maximality on a fixed set would fail if the next copy might not fit.
Here a level is needed only when colour cofinality fails, exactly when
room is guaranteed. The proof does not require a bound on the length of
an increasing chain of nodes. Nor does it imply the sharper simultaneous
bounds on numbers of points and histories in the earlier address argument.

## 9. Conclusion

The full stage gives a model in the same universe. Formula truth and
each of the three images there are those of the reading map into $M$,
by §6. Every old point $x$ embeds via (5) at level zero with empty stem;
nothing can appear below it except the images of its old predecessors.
Every original designated history remains a whole maximal history,
with every original occurrence read literally. Every source occurrence
has a preimage. This proves the promised exact representation first
under the zero-segment hypothesis, then under the cycle scheme by §4.

Apply this to §2.2. The global $R$-theorems include all the cycles,
so the source pair lifts to a full pair satisfying $\Gamma$ and
falsifying $a$. Thus failure of finitary derivability gives failure of
local full consequence. Conversely any one finite implication proof
suffices by §1. Putting $a=\bot$ gives satisfiability exactly when no
finite sublist has an $R$-provably negated conjunction, by Boolean logic.
This proves compactness in both directions; the same argument gives
compactness of local consequence. Empty premises yield the original
formula-wise theorem.

The companion [verification report](VERIFICATION_REPORT.md) identifies
the independent theorem terms and both kernel replays. The source,
the topology of exact types and the zero-segment argument are shared
with the earlier development; the new construction begins with the
common carrier and uses the same local boundary facts. No bound or
regularity hypothesis on an ordinal is part of the result.

### Sources and scope

Mark Reynolds, *An Axiomatization of Prior’s Ockhamist Logic of Historical
Necessity*, Advances in Modal Logic 4 (2003), 355–370, especially
pp. 357–359 (semantics and calculus) and 362 (limit closure). The earlier
R291 argument (10 December 2026) is the source of the type analysis and
the local construction. [The formalization](Ockhamist/RayRepresentation.lean)
gives the exact new representation statement. This note makes no priority
claim about the published status of the problem.
