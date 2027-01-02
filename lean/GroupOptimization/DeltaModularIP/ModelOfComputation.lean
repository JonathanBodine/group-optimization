import GroupOptimization.DeltaModularIP.Defs

/-!
# Appendix A. Model of computation

`Program.Exec.whileLoop` charges each execution of the body and every test, including the
final false test.

Let `s` be the sum of the input dimensions and `w = (start input).width` the largest initial
register length. For fixed parameters, the three predicates bound the word charge of an
oracle-free execution as follows.

* `StrongRun` allows at most `(s + 2)^d`, independently of the input register lengths.
* `BitRun` allows at most `(s + w + 2)^d`.
* `OperationRun` allows at most `(work + 2)^d`. In Theorem 1.3(i), `work = n + W + B + v + p`
  and `s = n + v + p`, where `n` counts coordinates, `v` tree vertices and `p` given equations
  or basis vectors. The word charge is thus at most `(s + W + B + 2)^d`.

In all three cases, every register in that same execution has encoding length at most
`(s + w + 2)^e`, polynomial in the encoding length of the explicit input. Only the work
bound in Theorem 1.3(i) uses the numerical values of `W` and `B`.

Appendix A has no numbered results or displays.
-/
