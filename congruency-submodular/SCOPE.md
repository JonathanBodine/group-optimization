# Scope: Submodular Minimization under Congruence Constraints for Every Fixed Modulus

[STATEMENTS.md](../lean/Challenges/CongruencySubmodular/STATEMENTS.md) lists every numbered statement with its declaration, status and
challenge file. This file says what the formalization covers, how computation is modelled, and which
formal readings a reader might dispute.

## What the Lean proves

Every numbered item of the paper has a Lean counterpart: the theorems, propositions, corollaries,
lemmas and claims, and the twelve numbered displays. The 36 configured results (15 main results
in [Challenges/CongruencySubmodular](../lean/Challenges/CongruencySubmodular) and 21 lemmas and claims in its [Lemmas](../lean/Challenges/CongruencySubmodular/Lemmas) folder) are proved in the library and checked by the
comparator against their statement-only challenge files, with the axioms `propext`, `Quot.sound` and
`Classical.choice` only. A reader who wants to check a result needs to read its challenge file and the
definitions it uses, not the library proof.

Those definitions are the trusted part. They are in the same challenge folder, except the last two, which are one level up:
[Families.lean](../lean/Challenges/CongruencySubmodular/Families.lean) (ring families, minimizers, enumeration),
[CutData.lean](../lean/Challenges/CongruencySubmodular/CutData.lean) (directed cuts and the network of Lemma 5.2),
[PotentialData.lean](../lean/Challenges/CongruencySubmodular/PotentialData.lean) (potentials and the Lovász extension),
[TableData.lean](../lean/Challenges/CongruencySubmodular/TableData.lean) and [TableOracle.lean](../lean/Challenges/CongruencySubmodular/TableOracle.lean) (tables, uncrossing and the
joint objective), [Monomials.lean](../lean/Challenges/CongruencySubmodular/Monomials.lean) (Appendix E), and, shared with the companion paper,
[Labels.lean](../lean/Challenges/Labels.lean) and [Model.lean](../lean/Challenges/Model.lean).

Each claim is stated with the standing assumptions of the proof it belongs to. The lemmas and claims of
Appendix C (C.1, C.2, C.A, C.B) are steps of the proof of Theorem 6.1 by contradiction: their
hypotheses describe the reduced situation (proper Z, trivial stabilizer, a transversal number above
β). They are conditional statements and do not assert that such an instance exists; Theorem 6.1
shows that none does.

## What it does not prove

- **Unnumbered statements.** Remarks in the text without a number are not formalized. For example,
  the statement in the introduction that both bounds are optimal up to a constant factor for cyclic
  groups has no number and no Lean counterpart. Table 1 compares the results with earlier work and has
  no separate statement. Its exact depth ∑ᵢ (qᵢ − 1) for congruences on |X ∩ Vᵢ|, when all qᵢ are powers of
  one prime, is the case of Proposition 4.1 in which coordinate i of a label indicates membership in Vᵢ.
- **The paper's proofs line by line.** The library proves each statement, but its proofs need not
  follow the paper's steps. The displays (3.1) and (3.2) are part of the statement of
  Lemma 3.2; (3.3)–(3.5), from the proof of Lemma 3.7, are separate theorems of the library without a
  challenge file.
- **Running times on real hardware.** All time and space bounds are counts on the machine described
  below.

## Model of computation

Algorithmic statements assert that a program exists on the machine of Appendix D, defined in
[Model.lean](../lean/Challenges/Model.lean). The machine performs exact rational arithmetic and comparisons, and
may query the value oracle of the set function; programs are finite syntax trees with no place to
insert an arbitrary function. Time is the sum of the charges of all operations, each depending on
the number of words read and written; calls count oracle calls, and register width is measured in
bits. An integer extension adds Euclidean division; this paper uses it only for the input pass of
Corollary 5.1. A statement holds only if the run is legal on every path it takes, so the existence
of a run proves termination and legality as well as the bounds. Calls that return sets (the
minimization oracle on L[P,Q] and the minimum cut solver) are handled as described next.
[MODEL.md](../lean/MODEL.md) gives the encodings, cost rules and size measures in full.

## Reading choices

- **Calls that return sets must work for every legal reply.** Where an oracle or a solver may return
  any minimizer or any minimum source side (Lemma 2.2, Corollary 1.3, Lemma 5.2, Theorem 6.2,
  Proposition C.3), the statement requires correctness and the bounds for every reply the oracle may
  give, including independent tie-breaking on repeated requests. *Reason:* the paper's algorithms do
  not rely on a particular minimizer, and a deterministic reply would let a program extract
  information the paper does not assume it has.
- **The cut solver is a program, and it is charged.** In Corollary 1.3 and Lemma 5.2 the statement
  chooses a concrete minimum cut program; its cost on the constructed network enters the bounds,
  together with building the network and recovering the answer. The outer search sees only labels,
  target and membership requirements, never the weighted graph. *Reason:* the paper says the only
  optimization subroutine needed is a directed minimum cut, and the algorithm must still be strongly
  polynomial in total.
- **Lemma 2.2 returns values, not only sets.** Each enumerated pair yields its least minimizer and the
  exact minimum over the family, and the bounds cover generating the requirements. *Reason:* the algorithm
  built on the lemma uses these values, so the lemma states the run that algorithm performs.
- **Lemma 5.2 states the precise representation.** Feasible sides cost (5.1) plus the sum of the
  positive weights; every violating side costs at least c∞ = 1 + ∑ capacities + ∑ |weights|.
  *Reason:* this is the constant the paper's
  construction gives, and Corollary 1.3 relies on it.
- **Theorem 1.1: the order of quantifiers.** The absolute constant in the time exponent is chosen
  before the group; the program and the register-size polynomial may depend on G. *Reason:* the paper's
  bound (2 + |V| + |E|)^O(m) has an absolute constant inside O(m).
- **Theorem 6.2 is stated uniformly in the group.** The paper says "fixed G". The challenge asks for
  one program before G, which reads the addition table, with time and register-width degrees that are
  computable functions of (m, d). *Reason:* the proof constructs such a program, and Theorem 6.1
  of the companion paper needs the uniform form. The fixed-group form also holds.
- **Exact values in signed binary.** Proposition 5.3 and the evaluator of Proposition E.1 output
  integers in signed binary. *Reason:* a nonzero potential must be expressible even when every oracle
  answer is zero.
- **Proposition 5.3: two minimizers.** The returned minimizer need not have small span; the statement
  separately asserts that some minimizer has span at most m − 1. *Reason:* the paper states the span
  bound as the existence of such a minimizer, not as a property of the output.
- **Lower bounds are existential.** Propositions A.1 and A.2 assert that an instance exists and do not
  prescribe the paper's construction (the library uses it, with weight 17 per block). *Reason:* the
  paper's claim is the existence of a counterexample at depth five.
- **Proposition E.1 uses a different witness.** The paper's penalty counts each missing singleton; the
  proved evaluator charges once per selected monomial with a missing singleton. *Reason:* the
  proposition asserts that a representation exists; any witness proves it.
- **Graph and group encodings.** Vertices are numbered by `Fin n`, a group is given through a fixed
  numbering of its elements and its addition table, and families are given by inclusion and exclusion
  masks plus a list of distinct implications. *Reason:* the machine needs concrete input; these are
  the encodings the paper's input sizes refer to.
