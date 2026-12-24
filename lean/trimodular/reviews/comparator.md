# Independent comparison review

PK-agent:algorithm-review. This is a source review. I did not run Lean,
the comparator or the replay.

**Theorem 1.1.** I compared the [paper](../../manuscripts/trimodular-ip/sections/introduction.tex#L66),
the [challenge](../challenge-trimodular.lean) and its
[definitions](../TrimodularChallenges/Main.lean). One program and both
degrees precede all dimensions and coefficients. The sole matrix promise
bounds minors of order rational rank by three. The same silent run meets
the dimension-only time bound and the width bound including input width.
The maximization alternatives include an integer feasible point and a
strictly improving integral direction for unboundedness. The challenge's
`rfl` check connects this expansion to the named proposition.

**Optional comparator.** [compare.py](../tools/compare.py) appends a
theorem hole to a disposable copy of the challenge. The
[configuration](../challenge-trimodular.json) names that theorem and the
same fully qualified theorem in [Main](../TrimodularIP/Main.lean).
The pinned Lake comparator exports the two modules separately and checks
the solution against the expected type, with only `propext`, `Quot.sound`
and `Classical.choice` permitted. The expected library is outside the
default targets. Neither proof tree imports it. Even an indirect proof
dependency on the hole would reach the forbidden `sorryAx`.

**Independent acceptance.** [audit.py](../audit.py) copies the public
challenge byte for byte into `TrimodularStandalone` and compiles it with
only its own import. A second module imports that compiled statement and
the solution, assigning the solution theorem directly to the expanded
proposition. [Replay.lean](../tools/Replay.lean) checks module ownership,
the exact acceptance type, use of the named solution and independence of
the statement's dependency closure. Full replay includes the acceptance
proof in the fresh kernel and compares reached foundational constants
against Init. The optional fixture plays no role in these checks.

I found no unintended proof dependency. As usual, the intended public
statement and the toolchain remain trust inputs. The audit checks the
current challenge and records its digest. It cannot decide whether a
replacement statement still expresses the manuscript.
