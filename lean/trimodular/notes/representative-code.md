# Programs for Section 4

The mathematical proofs in `Representatives` use real spaces and integral
lattice vectors. The code here uses finite position sets, rational matrices
and the polynomial time and width judgments from Paper II. All statements
below refer to the namespace `GroupOptimization.TrimodularIP.RepresentativeCode`.
In references of the form `File.declaration`, the first name can also
denote the [source file](../TrimodularIP/RepresentativeCode).

## Standalone coloring programs

* `Initial.lean` proves `timedInitial` for Lemma 4.3(a) under
  `ColoringSetup` alone. Its inputs are the kernel matrix, the mask of
  positions and a vector of ones encoding the number of colors. The
  witness `r` occurs only in the proof. The output lists the color
  indices of a valid coloring.
* `SignList.lean` proves `timedConsistentSigns` for Lemma 4.6 on any
  supplied list of two-mark cheap circuits in the working restriction.
  The program takes the matrix of exchange readings and a vector of ones
  encoding the number of unknowns, including for an empty list. It
  returns a sign vector solving all the listed equations simultaneously.

## The recorded switches in Proposition 4.7

* `Recorded.recorded_system` (file and declaration) turns the consistency
  theorem into a solvable homogeneous system on the particular recorded
  circuits. Padded positions are allowed. A row with at most two marks
  which admits signs is zero or has two distinct nonzero entries of unit
  magnitude. The [negative-cycle argument](representatives.md) supplies
  existence. Both the standalone program and [`compute_signs`, `signsAct`](../TrimodularIP/RepresentativeCode/TimedSigns.lean)
  use the following propagation algorithm on the reading matrix M.
* [`Propagation.step`](../TrimodularIP/RepresentativeCode/Propagation.lean)
  starts from the identity table B, one column per possible root with
  initial sign +1. Keep every nonzero entry and fill the zeros with the
  corresponding signs of −Mᵀ(MB). For an unreached vertex, every
  contributing equation transmits the same sign by solvability.
  [`transmit`](../TrimodularIP/RepresentativeCode/Transmission.lean)
  and [`stable`](../TrimodularIP/RepresentativeCode/Reached.lean) justify
  propagation and stabilization after n rounds for n unknowns.
  [`Propagation.solve`, `Propagation.code`](../TrimodularIP/RepresentativeCode/PropagationSolve.lean)
  prove correctness and the SP bound for reading each vertex's sign
  from its greatest reachable root, common to its component.
  [`Propagation.spanningForest`](../TrimodularIP/RepresentativeCode/PropagationTree.lean)
  selects a transmitting parent at each first arrival. Arrival time
  decreases along parent edges until the root. The forest certifies
  the returned signs and need not be output by the machine.
  [`solve_signs`, `signsCode`](../TrimodularIP/RepresentativeCode/Signs.lean)
  give an alternative using Paper II's rational projector sign reader.
* `Components.labels_spec` and `Labels.labelsCode` compute bipartite
  component labels without enumerating positive circuits. With a rational
  equation matrix for the internal space, restrict its kernel projector
  to the chosen two colors, multiplying the second class by −1. In the
  annihilator of this signed restriction, coordinates agree across each
  edge by the positive circuit defining that edge. Conversely the exchange
  descent theorem puts every component indicator in the annihilator.
  Equal rows of the second projector thus detect precisely the components.
  The greatest equal row index names each component.
* `Switch.switch_list` proves correctness when the recorded projected
  circuits are stored by lifts. This computes exchange readings without
  explicitly constructing the descended forms. `Choice.chooseThird` and
  `Choice.chooseOther` compute the colors. `Correct.ready` supplies the
  existence condition for a list corrected except at one index.
  `Correct.correctCode` proves the SP judgment for the entire recoloring
  and proves that every recorded row is corrected. It takes as data the
  modulus, internal mask, signed row, initial coloring, lifted records
  and rational internal equations. No price, sign or graph oracle is used.

A single update does not by itself provide the initial coloring, the LP
witness, the loop or the split construction. Those parts require separate
machine proofs.

## Coordinates and the full loop

* `Image.image_project` and `Image.orth_image` interpret rational kernel
  projectors and column spaces over the reals. `Inverse.pivotBasis`
  verifies the chosen greedy coordinates. `Inverse.integralTU` and
  `Inverse.integralQ` identify their inverse columns as a TU integer
  matrix with an explicit rational formula. `Equations.equationsCode`
  computes TU equations by applying this procedure to the orthogonal
  complement. `Erase` implements projection and restriction. The
  normalized section in `Section` lifts through the original generators
  and then subtracts the internal vector matching its internal pivot
  coordinates. `liftCircuit` proves that projected circuits lift to
  circuits, and `SectionCode.liftCode` computes the integral matrix.
  `Forms.computed_spec` and `computedCode` compute all color forms.
* `Box.optimizeCode` calls the Toolkit box engine after clearing
  denominators. `Box.box_real` proves real optimality from integer
  optimality by conformal decomposition of an improving displacement.
  `Certificate.no_offense` gives the majorant using just the two
  computed decompositions of x+z and x−z. `Trial.findTrial_spec` and
  `TrialCode.findCode` cover the two branches of the search.
* `Job.witness_spec` supplies either the bound or a cheap offending
  circuit. `State` records the previous circuits by unit lifts and
  measures rank in the projected space. Each nontrivial round increases
  rank, and every later round at a halted state preserves it. Thus the
  number of actual switches is bounded by the dimension of the working
  space. `Iterate.iterate` constructs one uniform loop body covering all
  admissible intermediate states, using the counted loop from Paper II.
  `Loop.encodingWidth` bounds the persistent registers by 3 bits.
* `Loop.recolor` is the composable SP result given a valid coloring.
  `Input.switchSP` includes the initial coloring from `Toolkit.Initial`.
  `Input.timedSwitch` gives one integral program and time and width
  exponents for every `SwitchInput`. The machine receives rational
  generators for the column space, the masks I and S, the modulus,
  selected color, signed exterior row, prices, threshold and rational
  box. `SwitchInput.Returns` specifies the output coloring, selected
  integral form, bounded recoloring sequence and symmetric box bound
  after undoing denominator clearing. The path starts at
  `SwitchInput.start`, the deterministic split coloring from
  `Toolkit.initial`. The proof uses `initialCodeFor` to compute that
  exact coloring and passes it to `recolor`. The endpoint bounds the
  number of switches from that start by the real dimension of W.
  Padded loop rounds are separate from this path length.
  The character and lower price
  bound are proof data. This is the algorithmic clause of Proposition
  4.7(b).

## Proposition 4.1

The public endpoint `timedRepresentativeFromSplit` in
`RepresentativeCode/RationalSplit.lean` supplies one integer program
and uniform time and width exponents. It reads a TU equation matrix T,
the modulus p, the integral row h and rational x, y, z, a, b in that
order. The exterior budget W is used in the proof only. The same
program works for every admissible W. A positive common denominator
clears x, and the correctness argument scales y and z along with x,
so their supports remain unchanged even where they intersect.

* `SplitProgram.splitCode` assembles the program on the cleared box.
  `MinCode` solves both integral row minimizations on doubled TU
  columns, with separate nonnegative entries for each sign. For the
  first solve we cap each entry at 3 using the circuit bound on an
  independent minimum support. For the second solve, the sum of
  absolute values of the input row suffices.
* `Pieces` and `PiecesCode` compute the union of trivial components
  by naming coordinates connected through supports of fundamental
  circuits. The equality system links each coordinate of a basis
  circuit to its pivot. A mask of one component preserves the space
  by coordinate expansion, so an elementary support cannot meet two
  distinct names. Divisibility on these basis circuits suffices by
  integral reconstruction at the pivots.
* `Reduction.removedCode` proves this procedure returns the deletion
  set of the mathematical reduction. The section matrix supplies
  character values bounded in absolute value by 3, allowing the
  divisibility test by comparison with 0 and ±p. The character used
  in the mathematical descent need not be computed separately.
  `BatchCode.batchCode` combines deletion with the switch program.
* `Blocks`, `Joined`, `Expanded` and `Extract` verify the expansion
  using flat arrays and zero padding. `SlotsCode` allocates three
  signed copies per coordinate. A copy is active precisely on the
  signed support union and below the magnitude of the minimizing
  entry. The extracted form retains the congruence and the box
  bound with coefficients 3 and 36. Each corresponding cost is
  at most 30W, yielding 1170W after the final minimization.
* [`splitProjectedCode`](../TrimodularIP/RepresentativeCode/SplitProgram.lean)
  carries the mask from [`projectedExpansionCode`](../TrimodularIP/RepresentativeCode/SlotsCode.lean)
  into the final minimization. [`Slots.omittedRows`](../TrimodularIP/RepresentativeCode/Extract.lean)
  combines the internal indices and the discarded exterior positions.
  [`Minimum.projectedCode`](../TrimodularIP/RepresentativeCode/ProjectedSolve.lean)
  zeros those rows of the TU generator matrix. It solves on the projected
  space and returns a row vanishing on every omitted index. The dual
  certificate is allowed to range over the full projected box.

## Theorem 1.2

The public endpoint `timedKernelRepresentative` in
`RepresentativeCode/Timed.lean` reads T, p, h and rational x, c.
It returns an integral row congruent on the entire kernel lattice,
of cost at most 1170 times the price of x. Both public endpoints
use `Runs` with size parameter m+n. `Kernel` computes TU column
generators from the equation matrix and handles the empty dimension.

`Column.timedRepresentative` is the composable SP version on arbitrary
TU column spaces, serving the search in Section 3. `SignedLP` encodes
the signed decomposition LP with free coefficient vectors for y
and z. Its constraints bound their sum by x and impose nonnegativity.
Every recession direction vanishes in both position blocks, allowing
redundant generating columns. `SignedDual` reads the half-difference
and half-sum of the two nonnegativity multiplier blocks and proves
the signed split, cover and budget. `SignedCode` implements this
construction with rational LP certificates. The same LP works at
zero total price because the program never divides by that price.
