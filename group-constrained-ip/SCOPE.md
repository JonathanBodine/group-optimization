# Scope: Strongly Polynomial Algorithms for Integer Programming beyond Total Unimodularity

[STATEMENTS.md](../lean/Challenges/GroupConstrainedIP/STATEMENTS.md) maps each numbered statement to its Lean declaration. This file says what the Lean
proves and what it does not, summarizes the model of computation, and lists the reading choices a reader could
dispute, each with its reason.

## What the Lean proves

Every numbered theorem, proposition, corollary, lemma and claim of the paper (101 results) has a statement-only
challenge with a comparator configuration, and the library proves all of them. The 29 main results (the theorems,
propositions and corollaries) are in
[Challenges/GroupConstrainedIP](../lean/Challenges/GroupConstrainedIP), one file per result; the 36 lemmas and 36 claims are in
[Lemmas/](../lean/Challenges/GroupConstrainedIP/Lemmas), one file per paper section. A claim includes the standing assumptions of the proof it belongs to.
The numbered definitions and the example are encoded as Lean definitions. Of the 34 numbered displays, 27 are Lean
definitions or parts of configured statements. The other seven, (4.3), (7.2), (7.3), (9.4), (14.2), (C.3) and (I.2),
are theorems of the library without a challenge file.

A reader who wants to check a result needs to read its challenge file and the definitions it imports from
`lean/Challenges/`, not the library proof.

The algorithmic results are statements about runs of one integer machine: a program, a successful run on the
encoded input, a correct encoded answer, and explicit bounds on time and register width. The structural results
(Theorems 1.3, 1.6, 7.1 and 7.2) impose no running-time bound.

The paper uses two results of the companion paper, *Submodular Minimization under Congruence Constraints for Every
Fixed Modulus*: Theorem 6.2 (minimization with tables) for Theorem 6.1, and Lemma 3.5 (greedy selection of summands)
for Theorem 9.1. The same library proves both. Theorem 6.2 is proved as one program for all groups.

## What it does not prove

- **Unnumbered claims.** Statements without a number are not formalized. This includes the remarks and proof
  sketches of the introduction and the section overviews, the comparisons with earlier work, and the example in the
  open questions of the introduction showing that Theorem 1.3 can require deleting m − 2 vertices for the cyclic
  group of order m. These have no number and no Lean counterpart.
- **Implementations.** The files specify mathematical results and machine runs. They contain no extracted
  executables and no measurements of running time.
- **The solver in Theorem 15.1.** Theorem 15.1 is a reduction relative to a solver for (1.2), taken as a
  hypothesis. The paper supplies that solver in Propositions 15.2 and 15.4 and Theorem 15.6; those results are
  proved separately.

## The model of computation

[Model.lean](../lean/Challenges/Model.lean) defines the integer machine `ICode` and its execution relation `IExec`;
[MODEL.md](../lean/MODEL.md) gives the instructions, cost rules and size measures. The machine performs exact rational
arithmetic, comparisons and Euclidean division, and holds dimensions and loop counts as natural-number indices. A
run exists only if every operation on the path taken is legal, so a run proves termination as well as legality.
[Runs and Solves](../lean/Challenges/GroupConstrainedIP/Minimizer.lean) require a successful run with no oracle calls, time at most C·(s + 2)^d and
register width at most C·(s + w + 2)^e, where s is the dimension sum of the instance (rows plus columns plus the
group order, or the analogous measure stated in each challenge) and w is the largest input register width. A
statement that runs a supplied program (Claims 9.D and 12.B, Theorem 15.1) counts the requests actually executed
with `IWithRequests` and charges the caller for moving each request and reply.

**Input and output conventions.** A group is given as a numbered addition table; labels and the target use the same
numbering. Rational data are arrays of numerators and positive denominators, and each finite interval endpoint has
its own presence bit. Replies built with [noResult and withResult](../lean/Challenges/GroupConstrainedIP/Minimizer.lean) carry the outcome in their first
bit, so the caller reads success or rejection before any payload. Integer optimization answers report
infeasibility, a minimizer, or a feasible point with an integral improving direction of label zero. In the output of
Lemma 4.6 a flag marks each zero price, so a zero price needs no numerical register.

## Reading choices

### Programs chosen before the group

The paper states polynomial running time for each fixed group G. The Lean statements choose one program before G,
read G from its addition table, and quantify over G afterwards. The time and width degrees are computable functions
of the group order; only the coefficient C depends on G (it is chosen after G, before any instance, with no
computability requirement). This holds for Theorem 1.1, Corollaries 1.2, 2.4, 5.4, 10.4 and E.4, Lemma 4.6,
Claims 4.A and 5.B, Theorems 6.1, 9.1 and 10.1 and Lemma 11.1; the other main algorithmic results choose their
program before G with degrees that may depend on G.

*Reason.* Several proofs run one program on groups other than the input group: Theorem 10.1 calls Corollary E.4 and
recurses on enlarged groups whose orders are determined by |G|; Theorem 9.1 recurses on proper subgroups; and
Proposition 15.2 removes and re-adjoins a column through Theorem 15.1 for every group. Each needs a program and degree
bounds fixed before the group is known. An additive isomorphism with a reference group G is a hypothesis only; the
program never receives it.

### The companion paper's Theorem 6.2 is used uniformly

Theorem 6.1, and Claim 5.B, which runs it, state computable degrees in the group order, with one coefficient per
group.

*Reason.* The proof of Theorem 6.1 calls the companion paper's Theorem 6.2, which the library proves as a single
program for all groups with computable degrees. Stating these results per fixed group would lose the uniformity that
Theorem 1.1 needs from its table update.

### Theorem 10.1 is stated with its promise

Theorem 10.1 assumes the prefix height bounds μ(row Hᵢ) ≤ D for every unscaled prefix, including H₀. The phrase
"does not verify the bounds" adds no further formal condition.

*Reason.* Section 10.2.2 derives bracket shrinkage, exact division and the call bound from interpolation and the
height promises. Neither that argument nor the minor bound that guarantees a multiplier in Claim 10.A specifies a
bounded execution when a prefix exceeds D. The execution checks on arbitrary lists (normalization, coefficient
bounds, bracket shrinkage, divisibility, the call cap and point verification) are introduced in Appendix G.3 and
belong to Lemma G.1, whose time and safety guarantees hold for every list and whose optimality uses the promises.

### Claim 10.A's failure behaviour lives in Lemma G.1

Claim 10.A records the pivot, unit scaling and least clearing multiplier for each successful row. Under the height
promises a failed normalization certifies integer infeasibility.

*Reason.* Without the promises the paper's argument does not bound the search for a multiplier, so a statement
about unpromised lists would not follow from Claim 10.A's proof. Lemma G.1 runs the same pivot operation under
guards and handles lists on which no multiplier in 1 through D exists.

### Theorem 5.1 is stated for TU inputs

Theorem 5.1 returns a signed tree for every TU input and says nothing about other inputs. Rejection of non-TU input
is Corollary B.2's.

*Reason.* The construction uses total unimodularity to obtain the local representations and to justify the signing
step, and its bit bound applies to TU inputs. The timeout, rejection rules and certificate checks are introduced in
the proof of Corollary B.2, which runs the construction on [Iₚ A] within the TU bound and rejects failure, an
overrun or an invalid certificate. Theorem 5.1 alone gives no rejection guarantee.

### Theorem 9.1 uses Claim 9.D's construction rather than its statement

Claim 9.D is stated for one caller that works for every solver supplied by induction, at most |L| subgroup
optimizations or one ordinary optimization per call, each charged. The proof of Theorem 9.1 uses the construction
behind Claim 9.D.

*Reason.* The model has no recursion. The uniform program of Theorem 9.1 must itself schedule the smaller-group
requests that the claim's statement only counts, so the proof unfolds the claim's construction inside one program.

### Lemma 11.1 has an indexed form and a fixed-bound form

Besides the mathematical alternative for every nonsingular B, Lemma 11.1 states two algorithms that both assume
|det B| ≤ D. For each fixed D a program is chosen before G and reads only B and the numbered group with labels and
target (dimension sum n + |G|). A single program chosen before D and G reads D as a unary index (dimension sum
n + |G| + D).

*Reason.* The machine cannot turn a register into an index, so a bound read from the data cannot drive loops. The
fixed form serves Theorems 1.4 and 1.5 (D = Δ) and Theorem 1.8 and Claim 14.A (D = 3); the indexed form covers
every D with one program.

### Theorem 15.1 chooses the enlarged program before the group

The second conjunct of Theorem 15.1 takes the base solver and chooses one enlarged program. That program then works
for every group G, every exponent a with D ≤ (p + n + 2)ᵃ, and every family of matrices and labels on which the base
solver is strongly polynomial. Each request also has a width bound polynomial in the
original dimensions, D, |G| and the input width alone, independent of earlier replies.

*Reason.* Proposition 15.2 removes the column with a large entry and adjoins it again for every group, which needs
the enlarged program fixed before G. A width bound that depended on the replies would not let a strongly polynomial
solver bound all caller registers in terms of the original data.

### Lemma B.1 uses unordered paths

`RealizesPaths` compares consecutive vertices as unordered pairs, so an edge may be traversed in either direction,
independently in different paths; connectivity is undirected. Endpoints are returned as indices.

*Reason.* The signed construction of Theorem 5.1 tests consistent orientations separately. If that test fails, it
still tests the original signed matrix before ruling out a graphic representation. Lemma B.1 therefore needs only
to realize paths up to orientation.

### Claim 4.A computes its intervals

The refined endpoints are computed by a program from explicit rational primal data and linking prices, and any
further multipliers are computed within the charged run. The refined box meets W exactly in the tilted minimizing
domain of (4.3).

*Reason.* A real existence statement alone would supply no algorithm, and refining the interval J alone would admit
integral traces absent from the table.

### Lemma A.3 fixes the construction of the tree

The encoded tree must arise from the input by exhausting separations of connectivity 0, 1 and 2 in that order, with
both representations from Lemma A.2 at each cut.

*Reason.* The final conditions on a tree would not by themselves require the stated construction. The history
also records that all columns of an earlier marker stay together.

### Claim 9.C returns branches of a common form

Every branch returned by Claim 9.C satisfies the `CellBranch` condition that Claim 9.D requires, including the pair
and radius bounds, the budget (9.3) and majority ownership of tables.

*Reason.* Independence and preservation alone do not bound the partition, so Claim 9.D could not use them.

### Claim 9.A recovers every feasible assignment

The recovery program decodes every feasible residual assignment of the target label, not only optimal replies.

*Reason.* The proof of Theorem 9.1 compares original costs after decoding all surviving candidates.

### Claim 5.A and Claim 5.B assume N ≥ 1

*Reason.* The proof disposes of instances without variables first.

### Lemma E.2 states the divisibility used by Claim 10.A

Besides (E.1) and the coordinate bound, Lemma E.2 states that on a column basis extended by the omitted support
column the signed cofactors equal a·g·f for one nonzero integer a and the gcd g of the maximal minors.

*Reason.* (E.1) and the coordinate bound alone do not give the divisibility that Claim 10.A's normalization uses.

### Claim 12.B returns a tested mask

The returned mask must be one that passed an actual charged test, among at most (p + 1)ᵏ trials.

*Reason.* The paper's search returns the mask of a successful test; a bare correctness condition on the mask
would not say that the search found it.

### Claim 13.A runs without a minor bound

For fixed h and k the enumeration runs on any integral matrix and returns all span-closed candidate pairs and the
TU-filtered ones.

*Reason.* Proposition 15.2 uses the enumeration with a bound D′ that grows with the instance.

### Claim 15.C separates the error bound from the trials

The bound on every row of every error basis holds for every correct pair, independently of the enumeration. The
step-(d) trials are actual charged runs of Lemma G.1: every returned point on a retained pair is feasible, and on
correct pairs the trials are optimal.

*Reason.* The enumeration retains some correct pair but cannot tell which, so the proof of Proposition 15.2 needs
safety on every retained pair and optimality only on correct ones.

### Affine comparisons in Claims E.A–E.C

In Claim E.C the program reaches the parameter t only through an affine comparison instruction charged as one step,
with explicit slope and intercept fractions.

*Reason.* The machine has no symbolic parameter. Making each comparison explicit lets Lemma E.1 form the breakpoint
−b/a and shift the right side in the representation Lemma 2.1 requires.

### Elementary bounds in Theorems 1.3 and 7.2

An elementary bound is stated as a computable function dominated by an exponential tower of fixed height.

*Reason.* A computable bound under a fixed-height tower is a precise reading of "elementary". The tower itself is
an admissible bound, by monotonicity in the deletion limit or threshold.

### Tables satisfy splitting directly in Theorems 6.1 and 9.1

The tables are explicit and satisfy the splitting property of Definition 4.1; no TU realization is part of the input
or the promise.

*Reason.* Splitting is the property the algorithms use. Lemma 4.2 derives it from a TU realization, so TU-realizable
tables are covered.
