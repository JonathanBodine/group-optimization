# Imported Lean proofs

## Graph Minors XIII

The word-RAM results in [Theorems 8.9 and 8.10](../PAPER.md#result-8.9) use
[GraphMinor](https://github.com/mahdi-jfri/GraphMinor/tree/6b9cb9ddc400e857e358d92034f1211eb2ca7bee)
by MohammadTaghi Hajiaghayi and Mahdi JafariRaviz under the
[Apache 2.0 license](GraphMinor-LICENSE). The 3,531 modules under `GraphMinor/`
are the import dependencies of the multigraph society algorithm, including
the subwall algorithm. This snapshot excludes the upstream challenges and
build configuration. The bootstrap check pins the directory to Git tree
`cfb23afb47176bacc6c6d546d72fa8948d75382a`.

The only change to these sources is in
[Section8To13c1](GraphMinor/GM22/Section8To13c1.lean). Three parity
rewrites now match the negated hypotheses produced by Mathlib under
Lean 4.36.0-rc2. The statements and proof strategy are unchanged.

* [Section 9](GraphMinor/Compute/GM13ProgramsClosed.lean) proves
  `algorithm_9_7_proved` with the subwall output predicate from
  [Specs9](GraphMinor/Compute/Specs9.lean).
* [Section 8](GraphMinor/Compute/GM13SocietyRuralProgram.lean) proves
  `algorithm_8_6_full`. It returns a cross or the
  [decoded rural division](GraphMinor/Compute/GM13SocietyDivisionRead.lean).
  The flat case rules out a cross.

The [machine model](GraphMinor/Compute/Basic.lean) is used only for these
two cited graph algorithms. The IP challenge retains the integer machine
used in the earlier papers.

## Jordan–Schönflies in Lean

The disk proofs use [Álvaro Begué’s formalization](https://github.com/alonamaloh/schoenflies-lean/tree/05a43d29cde026618777db3d4e4316204ccca237)
under the [Apache 2.0 license](LICENSE). This directory contains the 128 source modules
reachable from `Schoenflies.JordanSchoenflies`. The upstream comparator and project
configuration are outside that import graph.

The upstream project targets Lean and Mathlib 4.32.2. For 4.36.0-rc2, 25 files have a
modification notice at the top. The changes mark definitions with noncomputable
dependencies, update restriction and set lemmas, make implicit sets and arithmetic goals
explicit, and adjust rewrites to changes in elaboration. The theorem statements and
proof strategy are preserved. The name `Graph.IsCycleBridge` replaces the upstream
`Graph.IsBridge` to avoid a collision with a new Mathlib declaration.

The bootstrap check pins the adapted `Schoenflies/` directory to Git tree
`2814c3471e0ce46a0dadc05fbfbf40511763a4f1`. The Lake build uses the same Mathlib as the other
papers. The kernel replay follows dependencies into this library.
