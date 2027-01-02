# The computation model

[Challenges/Model.lean](Challenges/Model.lean) defines two machines. The **rational
machine** performs exact field arithmetic and comparisons and can query a set
function. The **integer extension** runs without a set-function oracle and adds one arithmetic
instruction, Euclidean division with remainder. Paper I (*Submodular Minimization under
Congruence Constraints for Every Fixed Modulus*) uses the extension only
for the input pass of Corollary 5.1. All algorithmic results of Paper II
(*Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity*) use the
extension. The tables below give the size measures for algorithmic statements.

## Paper IV

The [machine and encodings](Challenges/DeltaModularIP/SCOPE.md#machine-and-encodings)
for Δ-modular integer programming use the integer extension with the constants
0 and 1 and the loops described in Appendix A. See the [program definitions](Challenges/DeltaModularIP/Algorithms.lean).

## How to read a bound

[Paper II, Theorem 1.1](Challenges/GroupConstrainedIP/TotalUnimodularity.lean)
uses one deterministic program `p` for every numbered finite abelian group.
It reads the addition table. The declaration `tuOptimization` also chooses
two computable functions `d, e : ℕ → ℕ` before quantifying over G.

Fix G of order m. A coefficient C may depend on G. For every TU instance,
write s for the row count plus the column count plus m, and w for the
largest register width in the input. The same successful run must return a
correct answer without oracle calls and meet both bounds

* `time ≤ C · (s + 2)^(d m)`
* `bits ≤ C · (s + w + 2)^(e m)`.

The computability assertion concerns both degrees. It places no such
requirement on the coefficient. Changing the bit length of the right-hand
side can change the width bound and the branches taken. It leaves the time
bound unchanged. Neither the group isomorphism nor a proof of total
unimodularity is supplied to the program.

[Runs and Solves](Challenges/GroupConstrainedIP/Minimizer.lean) express these
bounds and the integer optimization answer condition. In statements with
unrestricted exponents for fixed parameters, C defaults to one. Because
both bases are at least two, increasing the exponents absorbs any fixed
multiplicative constants.

In Lean, `∃` means “there exists”, `∀` means “for every”, and `∧` joins
requirements on the same run. In `IExec p x t y`, the input is `x`, the output
is `y` and `t` records the costs. `Exec o p x t y` also specifies the oracle
`o`. These are rules for successful execution. An invalid operation on the path
taken, such as division by zero, a bad index, a type mismatch or an illegal query,
leaves no possible run. The existence of a run proves legality as well as
termination. The output and all four cost fields are determined by the program,
input and oracle. A correct answer in this example reports infeasibility,
gives a minimizer, or gives a feasible point and an integral improving direction
of zero group label. A finite answer contains just the minimizer.
`Value.ipAnswer` uses Boolean flags for feasibility and unboundedness.
Comparing array lengths suffices to form either bit, even when all arrays
are empty and there are no rational registers.

## Programs and instructions

Names in the model are in `GroupOptimization.GroupSFM.Machine`, except for
`GroupOptimization.RationalTape.ratSize`. A `Value` is a bit, a natural-number
index, an exact rational register, a pair, or a finite vector of values. Integer
coefficients occupy rational registers. A subset of an `n`-element ground set is
a vector of `n` bits in index order (`Value.mask`).

A program is a finite tree built from the constructors of `Code` or `ICode`.
There is no place in the syntax to insert an arbitrary function, proof or
optimization routine. The operations of Paper I, Appendix D and Paper II,
Appendix J are encoded by `Prim.eval`, pair formation and the separate
query and integer division rules.

| Data | Operations |
|---|---|
| Structured values | Form a pair, select either component, read a vector length, read an entry by zero-based index |
| Bits | Negation, conjunction, disjunction |
| Unary indices | Addition, subtraction truncated at zero, multiplication, less-than, equality |
| Rational registers | Addition, subtraction, multiplication, division by a nonzero register, less-than-or-equal comparison |

For indices, less-than and equality give the other comparisons by Boolean
operations. For rationals, two opposite comparisons followed by conjunction
give equality. Negating the reversed comparison gives strict inequality.
Each comparison and Boolean operation incurs its own `Cost.step` charge.
Computing the operand pairs also incurs the corresponding pair charges.

### Operands and input data

The machines have no built-in constants. An operand comes from the encoded
input, a computation, an iteration index or a reply. Paper I supplies the
addition table and, in Corollary 5.1, the fixed residue list in the input.
Paper II supplies the addition table. Its identity can be found by scanning
for the row that leaves each column index unchanged. All these fields count
toward `Value.words` and `Value.width`. Each projection, length, lookup and
arithmetic operation is charged.

For example, `Code.sameTuple` compares the two vector lengths to initialize
its Boolean accumulator. `Code.residueIndex` subtracts the length of the
residue list from itself to obtain index zero. Given a nonzero rational
register q, a program can form q/q. An index cannot be used as a rational
register. If neither input nor replies contain a rational register, no
instruction can produce the first one. If all such registers are zero,
the available arithmetic can only produce further zero registers.

`Code.pair` and `ICode.pair` compute both operands by programs on the same
input. Their costs include joining those two runs and forming the pair.
Composition feeds the first result to the second. A branch runs its test
and the selected arm. Tabulation computes a length n and runs its body on
the source and each index from 0 through n − 1. A loop also computes an
initial accumulator and passes the current accumulator to the body.
Zero iterations return the initial value. Body inputs are the arguments
of these control constructs. The charge for their iteration is `Cost.many`.

### Queries

An `Oracle` gives the ground-set size, the domain of legal sets and a rational
reply for each set. `Exec.ask` requires the exact mask of a legal set. It returns
one rational and counts one call, including on repeated requests. The predicate
of legality supplies no membership test to the program. The oracle `silent`
has empty domain. In Paper I, Corollary 1.3, Theorem 6.2 and Proposition C.3
use subroutines that return sets. Their call conventions are given below.

### Integer division

`ICode.rational` runs a rational subprogram with `silent`. The control operations
are the same. `ICode.divide` takes two registers containing integers `a, b` with
`b > 0`. By `IExec.divide` it returns the pair `(⌊a/b⌋, a − b⌊a/b⌋)`. For
example, dividing −7 by 3 returns (−3, 2). The rational instruction `divQ`
would return −7/3. Neither layer exposes the numerator or denominator of an
arbitrary register.

In [Paper I, Corollary 5.1](Challenges/CongruencySubmodular/CongruencesWithIntegerCoefficients.lean)
the positive moduli are fixed. The list of residue tuples gives the numbering
of the product group. Each vertex has a column of signed integer coefficients,
each paired with the corresponding fixed modulus. The inner tabulation of
`Congruences.reduce` executes `divide` once per entry and selects the second
register. The outer tabulation produces one group index per vertex.

For each column, `Code.residueIndex` compares its tuple of remainders against
the fixed list. `Code.sameTuple` tests equality by comparing each coordinate in
both directions with `leQ`. The matching position is an index below the group
order. For a single modulus q in natural order this compares with 0 through
q − 1. This conversion uses only the ordinary rational machine. The subsequent
program receives the indices, family description, fixed addition table and mask
of permitted indices. The total cost joins both runs, including the comparisons
and the widths of the discarded quotients.

Paper II also needs to evaluate signed multiples of group labels. In a group
of order `m`, `z g = (z mod m) g`. After division the multiplier is between
0 and `m − 1`, so a bounded number of table lookups suffices even for very
large `z`. See [`IP.residue_smul`](GroupOptimization/GroupConstrainedIP/Lemmas/Lattice/Classes.lean)
for the identity, [`Run.zsmulMod`](GroupOptimization/Cographic/Remainders.lean)
for the table computation and [`EquationProgram.labels.residue`](GroupOptimization/GroupConstrainedIP/Programs/EquationPrograms.lean)
for the conversion to a cyclic label.

## Time, calls and register width

`Value.words` counts the space needed to move a value in arithmetic words. A
bit or a rational takes one word, an index `i` takes `i + 1`, a pair adds one
to the sum for its components, and a vector of length `n` adds `n + 1` to the
sum for its entries. Unary lengths and indices keep the cost of a large index
visible even when a register can hold a large integer in one word.

| Rule | Contribution to `Cost.time` |
|---|---|
| `Cost.step x y` | `(x.words + y.words + 1)²` for a primitive with input `x` and output `y` |
| `Cost.formPair y z` | `(1 + y.words + z.words + (Value.pair y z).words)²` for pair formation |
| `Cost.pair a b y z` | `(a.join b).time + (Cost.formPair y z).time` for computed operands |
| `Cost.answer x y` | `(x.words + y.words + 1)²` for a query and its reply |
| `Cost.query x a` | `(x.words + 2)²` for the special case of a one-word rational answer |
| `Cost.join a b` | `a.time + b.time + 1` for combining two runs |
| `Cost.many` | Sum of all `n` body times plus `(n + 1)²` |

For example, pairing two one-word results reads two words and writes three.
The operation costs 36. If the operands come from two runs, their times
and the one unit for joining them are added to 36. Both machines use this
rule. A division instruction writes its two results as a pair in one step.

The quadratic overhead allows copying, linear scans for lookups, arithmetic on
unary indices and loop bookkeeping. A tabulation joins the count to `many`.
A loop joins the count to the join of initialization and `many`. A scalar
arithmetic operation has constant cost independent of the bit lengths. In
particular integer division is **one unit-cost arithmetic operation**. Its two
pairs each occupy three words, so its exact `time` charge is `(3 + 3 + 1)² = 49`.

`Cost.calls` adds the query counts. There is no charge for the oracle's internal
algorithm. Every successful run satisfies `calls ≤ time`. The two width fields
take maxima, with zero for an empty collection.

* `ratSize` of a reduced fraction `p/q` with positive denominator is one sign bit
  plus the binary lengths of `|p|` and `q`. Zero has magnitude length zero, so
  the rational registers 0 and 1 have widths 2 and 3 respectively.
* `Value.width` is the largest such size anywhere in a value. Bits and indices
  contribute zero. `Cost.bits` covers all register inputs and outputs throughout
  the run, including temporaries and oracle replies.
* `Cost.seen` records the largest width of an answer actually received. A
  scalar-oracle bound uses `max(input.width, seen)` for `w`, which reduces to
  `seen` when the input has no rational registers. Unqueried values play no
  role. The program cannot inspect any of the cost fields.

## Paper I · Congruence-constrained submodular minimization

Appendix D numbers the fixed finite abelian group G of order m by a bijection
`e : Fin m ≃ G`. The encoding `Value.groupIndex` gives the position of a label.
Both papers use [`Value.labels`](Challenges/Labels.lean) for the vector of these
indices in vertex or coordinate order. `Value.fixedTable` stores the index of the sum at each pair of positions.
The table is constant data for the fixed group. The program reads it with
ordinary vector operations.

Write n for the number of vertices, A for the number of implication arcs,
s for the size measure below and w for the larger of the input and oracle
answer widths. A strongly polynomial bound uses `(s + 2)^c` for time and
`(s + 2 + w)^b` for register sizes. The program and polynomial exponents can
depend on fixed parameters. Theorem 1.1 gives the particular time exponent
`c m` with c absolute. Theorem 6.2 is stated more strongly: one program serves every
G and d, and its degrees are computable functions of (m, d).

| Result | Fixed parameters | Machine and size s |
|---|---|---|
| [Theorem 1.1](Challenges/CongruencySubmodular/Minimization.lean) | G | Rational value oracle, n + A |
| [Corollary 1.3](Challenges/CongruencySubmodular/Cuts.lean) | G | Rational with directed minimum cut, n + A + number of capacitated arcs |
| [Lemma 2.2](Challenges/CongruencySubmodular/Lemmas/MinimizationByEnumeration.lean) | Depth h is an input | Minimization oracle on n vertices, with the depth-dependent bounds below |
| [Corollary 5.1](Challenges/CongruencySubmodular/CongruencesWithIntegerCoefficients.lean) | Positive moduli | Integer reduction then rational value oracle, n + A |
| [Lemma 5.2](Challenges/CongruencySubmodular/Lemmas/MinimumCutWithRequirements.lean) | None | One directed minimum cut, same size as Corollary 1.3 |
| [Proposition 5.3](Challenges/CongruencySubmodular/IntegerPotentials.lean) | G | Rational value oracle, n + A |
| [Theorem 6.2](Challenges/CongruencySubmodular/MinimizationWithTables.lean) | G, d ≥ 1 | Rational with minimization oracle, n + tables + chain entries + options |
| [Proposition C.3](Challenges/CongruencySubmodular/PrimeTableDepth.lean) | G of prime-power order, d ≥ 1 | Same oracle and size as Theorem 6.2 |
| [Lemma D.1](Challenges/CongruencySubmodular/Lemmas/MinimizationOverRestriction.lean) | None | Rational value oracle on L[P,Q], n + A |
| [Proposition E.1](Challenges/CongruencySubmodular/MonomialFamilies.lean) | None | Rational evaluation without queries, η + κ + monomial count + additional bits |

Theorem 1.1 and Corollary 5.1 encode the two membership sets as masks and
the digraph as a list of distinct arcs. Requiring and excluding one vertex
describes the empty family on a nonempty ground set. Theorem 1.1 returns
one answer for each label in group order. `Value.minimumReply` represents
+∞ by an empty vector. A finite optimum gives a singleton vector containing
the minimizing mask paired with its rational value. This lets the algorithm
report emptiness even when there is no legal query.

The fixed moduli in Corollary 5.1 determine the length of the mask of
permitted residues. Proposition 5.3 uses implications alone. In Lemma D.1,
f is submodular on the original family, but only masks in the restriction
L[P,Q] are legal queries. The input gives n + 1 so the program can construct
a singleton reply even for an empty ground set.

### Integer outputs

Proposition 5.3 returns a vector of integer heights in the finite case.
The target can require a nonzero height even when every oracle value is zero.
Proposition E.1 evaluates an integer-valued function on binary coordinates
without input registers or queries.

`Value.signedBinary` specifies a two’s complement output using a sign bit and
a vector of lower bits, least significant first. If the vector has length k
and unsigned value u, the answer is u for a false sign bit and u − 2^k for
a true sign bit. For example, 0 and −1 each have an empty vector, with
opposite sign bits. Even on an input with only zero lengths and indices,
comparing a length with itself and negating the result supplies both bits.
The program must compute the full encoding using the ordinary instructions
and pay their costs. No operation converts a register to bits.

### Calls that return sets

[`WithRequests`](Challenges/Model.lean) interprets a rational program `p` with
the specified subroutine at each occurrence of `Code.ask`. In
`WithRequests call p x post`, every request must admit a legal reply. For
every such reply the rest of the program must succeed, and the final cost
and result must satisfy `post`. The program is fixed. Its branches can depend
on earlier replies.

For example, `Code.pair save (Code.comp request Code.ask)` keeps a value
beside a reply. The request computation and call incur their combined
`Cost.join`. Pairing the saved value with the reply incurs `Cost.pair`,
including the charge for reading both operands and writing the pair.
Only loops and tabulations repeat a body. Both first compute an index N.
`loopRuns` and `tabRuns` collect the costs of exactly N body runs, including
calls in those runs. As in `Exec`, `Cost.many` adds (N + 1)² to their sum,
and `Cost.join` combines this with the count and any initialization.

In Corollary 1.3 and [Lemma 5.2](Challenges/CongruencySubmodular/Lemmas/MinimumCutWithRequirements.lean)
the subroutine receives a directed network and two terminals.
At the call site a fixed program runs on this network with `Exec silent`
and must return a minimum source side. The caller pays for that entire
computation, including temporary registers. It uses no external oracle.

In [Corollary 1.3](Challenges/CongruencySubmodular/Cuts.lean), the input projections
separate the weighted graph from the data seen by the search. The search can
add membership requirements. For each resulting description, `Cuts.minimumCut`
pairs it with the saved graph and runs a reduction program. This program must
make one `Cuts.cutRequest` and compute the restriction and its exact ordinary
value, or report emptiness, for every minimum source side. The outer
`WithRequests` ranges over all these replies and charges the corresponding
runs. Both input projections and each pairing with the graph are charged too.
An empty or singleton feasible family allows a decision without a request.

Lemma 5.2 requires exactly one such call. The caller receives a positive index
n + 2 even on the empty ground set. In `Cuts.Augmented` the original vertices
and arcs keep their indices and capacities. The only new vertices are the
source n and sink n + 1. There are at most 3n + A extra arcs in total,
from the source, to the sink or along implications. `Cuts.Represents` tests
every side. Valid sides have capacity (5.1) plus the sum of positive weights
and lie strictly below c∞. Invalid sides have capacity at least c∞. Integral
input capacities and weights require integral network capacities.

`Cuts.cutRequest` encodes the network and terminals. A flag indicates whether
all capacities belong to {0, 1}. In that case each capacity is a bit, false
for zero and true for one. Otherwise each is a rational register. When all
original capacities and weights vanish, the paper's separating capacity is
one. The caller can form a true bit by comparing equal indices and the cut
program can count unit capacities using indices. This needs no rational
literal. With any nonzero register q, the caller can obtain one by q/q.

The network and the cost of running the fixed cut program are fixed before
quantifying over source sides. For every minimum source side Y, `Cuts.cutCall`
requires the caller to construct that same request and supplies the mask of Y
at the recorded cost. This includes the actual reply. The caller must restrict
Y to the original vertices and return this set as an optimum whenever the
family is nonempty. It must report infeasibility for an empty family.

Write `s = 2 + n + arcs.length + D.arcs.length`, including the shift of two.
For every permitted reply, construction, cut computation and recovery together
cost at most `s ^ c`. The rational size of every capacity, including capacities
encoded by bits, and every register width in the run are at most
`(s + x.width) ^ b`, where x is the original input and the exponents are
absolute. This is the size convention of Corollary 1.3.

In [Lemma 2.2](Challenges/CongruencySubmodular/Lemmas/MinimizationByEnumeration.lean),
Theorem 6.2 and Proposition C.3, `minimizationCall` reads the two masks of P and Q.
The oracle uses the same `Value.minimumReply` as Theorem 1.1.
An empty restriction gives an empty vector. Otherwise the single entry
holds a minimizing mask and its exact value.
`Cost.answer` charges for all words read and written. Each reply contributes
to `seen` and `bits`. Repeated requests count separately and may return
different minimizers.

Lemma 2.2 takes n and h as input. Each output entry pairs the least
minimizer’s mask with the exact ordinary minimum in a rational register.
It lists at most (n + 1)^(2h) candidates using at most (n + 1)^(2h + 1) calls with at most h inclusions and h + 1 exclusions
per call. For absolute constants c and b, this same run costs at most
`(n + 2) ^ (c * (h + 1))`, including requirement generation, charged calls and
output. The shift by one covers depth zero. Each register width is at most
`(n + h + 2 + t.seen) ^ b`, using the largest reply width of the actual run.

Theorem 6.2 uses these call limits with ν = (d + 1)m + 12(m − 1) + 2dm
and h = (m − 1)(d + 2ν). Proposition C.3 uses the same limits with
`h = d · h*(G)`, where `h*(G)` is the least universal transversal bound of
Proposition 4.1 for the given group. Empty chains fill unused slots. Each row
contains d lengths and one default option, so the number of rows is bounded
by the number of options.

## Paper II · Integer programming

Section 2.1 and Appendix J use the integer extension. No set-function
queries are permitted. Each algorithm that takes group data reads the
addition table, with labels and targets in its index order. With the other
parameters fixed, each program is chosen before G. The reduction in the
first conjunct of Theorem 15.1 works over all numbered finite abelian
groups. In the second conjunct, for each original solver, one enlarged
solver is chosen before G, the exponent a and the family H. A numbering
or an additive equivalence in Lean relates the input to G without
supplying an extra operand.

Fixing G allows the polynomial bounds to depend on G. Theorem 1.1,
Corollaries 1.2, 5.4 and 10.4, Theorem 10.1 and the programs in 2.4,
4.A, 4.6, 5.B, 6.1, 9.1, 11.1 and E.4 require time and width degrees computable
from the group order. For 1.2 and 10.4 fix k and β, and for 10.1 fix k
and D. Each of these statements allows a multiplicative coefficient chosen
after G and before the numbering and instance. Only the degrees must be
computable from the order. In Corollary 2.4 the same coefficient covers
preparation and recovery. Lemma 4.6 uses one for both ordinary programs.
In Theorem 6.1 it covers the full algorithm and the uniform integer
program for the restricted three-chain application.
The uniform program in 8.1 and the flow routines in 8.2, 8.A, F.A and
9.B–9.D read the original order bound m and deletion bound κ as indices.
The degrees are computable from those parameters and, in Claim 9.D,
the time and width degrees supplied by induction. One cell caller and
ordinary solver work for every order. Each recursive request
executes the supplied smaller-group program and charges its actual run.
In Claim 9.D the ordinary and inductive solvers each have a coefficient
for each group they solve over. A coefficient for the ambient group
bounds the total run. The separate factor C(m) bounding request sizes
is computable. Claim 9.A uses the group table and allows one coefficient
per group for reduction and recovery, keeping the absolute size factor
separate. Lemma 9.5 takes m and rational Θ.
The first part of Theorem 8.1 retains the fixed-m algorithm. Its uniform
part uses (F.1) and supplies the explicit length fractions required in 9.B.

[Lemma 11.1](Challenges/GroupConstrainedIP/Lemmas/StrictModularityAndProximity.lean)
states the mathematical alternative for every nonsingular B. Either the
target is unattainable or the quotient ℤⁿ / B ker Π of order |det B| · |im Π|
has the required labelling and target.

For each fixed determinant bound D, a program chosen before G reads only B
and the numbered group with labels and target. Its size measure is n + |G|.
A single uniform program chosen before D and G also reads D as a unary
index and uses size n + |G| + D. The machine cannot make an index from a
register. For nonsingular B with |det B| ≤ D, both programs reject an
unattainable target or return the numbered quotient’s addition table,
coordinate labels and target. Both use time and width degrees computable
from |G| and a coefficient for each fixed G. The width bound also includes
the input register width.

In Theorem 15.1 the reduction has bounds polynomial also in the group order and D.

The table gives the dimensions used for the running-time bound. Write p
for the number of matrix rows, n for columns, g for the group order and
r for the number of additional rows. Rational inputs use separate numerator
and positive denominator registers. Finite interval endpoints, coefficients
and right-hand sides also contribute to input register width.

| Result | Parameters fixed for the bounds | Dimensions or size measure |
|---|---|---|
| 1.1 | G for the coefficient, g for the computable degrees | p + n + g |
| 1.2 | Fixed k and β, degrees computable from g, coefficient depending on G | p + n + g + r, with r ≤ k |
| 1.4 | G, Δ | p + n + g |
| 1.5, 1.7 | G, Δ, k | p + n + g |
| 1.8 | None | p + n, with the dilation t in a register |
| 2.4 | G for the coefficient, g for the computable degrees | p + n + g for preparation, input words including saved data and reply for recovery |
| 5.1 | None | p + n, with a polynomial bit bound on ternary input |
| 5.4 | G for the coefficient, g for the computable degrees | p + n + g |
| 6.1, 9.1 | G for the coefficient, g for the computable degrees | 2 + vertex count + arc count + sum of trace-domain sizes |
| 8.1 | Fixed m ≥ 2, or computable degrees in the indices m and κ | Vertex and arc counts |
| 9.6 | G | Vertex and edge counts, including both vertex classes for matchings |
| 10.1 | Fixed k and D, degrees computable from g, coefficient depending on G | p + n + g + k |
| 10.4 | Fixed k and β, degrees computable from g, coefficient depending on G | p + n + g + r, with r ≤ k |
| 11.1 (fixed bound) | Fixed D, G for the coefficient, g for the computable degrees | n + g |
| 11.1 (indexed bound) | G for the coefficient, g for the computable degrees | n + g + D, with D as a unary index |
| 13.1 | G, Δ, h, k | p + n + g |
| 15.1 | None for the reduction | p + n + g + D, with external calls counted separately |
| 15.2 | G, h, k, ω, Φ | p + n + g |
| 15.B | G, h, ω, Φ | p + n + g + W, including the interval width bound |
| 15.4 | G, Δ, h, k and the additional minor bounds | p + n + g |
| 15.5–15.7 | G | p + n + g |
| 15.8, B.2 | None | p + n |
| E.4 | D in the fixed case, G for the coefficient, g for the computable degrees | p + n + g, plus D in the indexed case. Here p counts equations or basis vectors |

[The statement files](Challenges/GroupConstrainedIP/) give the input and
output specifications for each result. Theorems 1.3, 1.6, 7.1
and 7.2 are structural statements without a running-time bound.

### Affine comparisons in Appendix E

Claims E.A–E.C use [AffineCode](Challenges/GroupConstrainedIP/Lemmas/LinearProgrammingAndFiniteIntervals.lean)
to describe a family of runs indexed by a real t. Ordinary integer code
constructs the slope and intercept of each comparison as explicit fractions.
A comparison reads both fractions, charges `Cost.step` and returns a bit.
This is the only access to t. On any one branch, all stored values are
independent of t, including the explicit coefficients of the affine answer.
The dimensions and matrix entry bound control the time. The width bound
also includes the input registers. Lemma E.1 itself uses ordinary integer
code and resolves changing comparisons at their rational breakpoints.

### Index inputs and calls to a solver

In [Theorem 15.1](Challenges/GroupConstrainedIP/AdjoiningColumn.lean), D
is a positive **index** occupying D + 1 words. One `ICode` program runs under
`IWithRequests`. An occurrence of `Code.ask` in a rational subprogram denotes
a call to the supplied solver. `Column.solverCall` requires the program to
construct a complete input of (1.2), keeping F and the labels on x. The
right-hand side, objective and target may change. Each request must admit a
reply and the remainder of the run must succeed for every permitted reply.

The caller pays `Cost.answer` for the request and reply, excluding the
solver’s internal computation. For s = rank F, `Cost.calls` must be at most
2(s + g)D + 1. The count includes only executed calls. In particular a
branch may skip a call in a loop iteration. `Cost.seen` records the largest
register width in the actual replies for the register-size bound.
Every request in this same execution has width at most
`(p + n + g + D + w + 2)^e`, with w the original input width. This gives a
polynomial bound on all solver inputs independent of the reply history.
For a strongly polynomial solver on the original family, each reply width
and thus the caller's own width are then polynomial in the original data.

The two request interpreters use the same `RunSpec` rules. Keeping data
alongside a reply requires ordinary `Cost.pair`. A loop computes its count
and initial state, then runs its body exactly that many times. `Cost.many`
charges the body costs and quadratic iteration overhead. Two `Cost.join`
operations combine these costs with initialization and the count.
Tabulation likewise computes and pays for its length and each entry.

`Column.IsSolver` assumes correct replies for the reduction. In the second
conjunct of Theorem 15.1, substituting any original solver into the reduction
gives one enlarged program before the choice of G, exponent a or family H
of original matrices and labels. For each fixed G, a and H, `Preserves`
asserts that if the original solver is strongly polynomial for (1.2) on H,
then the enlarged program is strongly polynomial on the corresponding
problems with D ≤ (p + n + 2)ᵃ. The time and width bounds in this implication
may depend on the fixed group and family.
The applications in Propositions 15.2 and 15.4 and Theorem 15.6 use
algorithms of the paper as the solver.

[Corollary E.4](Challenges/GroupConstrainedIP/FiniteIntervals.lean) either
fixes D before choosing the program or supplies it as an index. In the
indexed case one program works for all D, in time polynomial in the
dimensions and D. Every polynomial bound on D in the number of coordinates
therefore gives a dimension-only polynomial time bound for this program.
In both cases the program and the two computable degree functions are
chosen before G. Theorem 10.1 uses this guarantee for preprocessing with
its original group and fixed D. A bit of the input selects equations
(false) or a point and a basis (true). One
program handles both presentations. Section 2 also supplies the entry
bit-length bound of Lemma 2.1 as an index. These indices are distinct from
the widths of the numbers in arithmetic registers.

[Claim 15.B](Challenges/GroupConstrainedIP/Lemmas/AdjoiningAColumnAndRankOneChanges.lean)
reads the original column count n and a unary width index W. It uses the
same program for all groups and all W. After Corollary E.4, Proposition 15.2
can take W = 2(n + p)gD′ where D′ = k!ωᵏ(1 + pΦ)ʰ. This is polynomial in p
and n for fixed structural parameters and group, even when the restricted
block has many fewer columns.

## Relation to strongly polynomial time

In the formulation of Grötschel, Lovász and Schrijver, the number of elementary
arithmetic operations and comparisons must be polynomial in the number of input
entries, independently of their magnitudes. The computation must also use
polynomial space in the binary input length. See
[Geometric Algorithms and Combinatorial Optimization, §1.3](https://doi.org/10.1007/978-3-642-78240-4).
Here the dimension bound pays for the operations and for moving structured data.
Together with the width bound it controls the binary space needed to store the
numbers. For oracle algorithms the corresponding accounting includes the calls
and allows for the size of the answers received.

The instruction set matters when applying this comparison. The rational
results meet the convention allowing only field operations and comparisons on
numerical registers. The integer results also count division with remainder
on integer registers as elementary. They give no simulation of
that instruction by a bounded number of field operations and comparisons.
The bounds concern arithmetic time and register growth. Actual bit operations
on long integers can take longer.
