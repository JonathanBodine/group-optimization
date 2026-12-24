# Integral coefficients in the timed decomposition

[Lemma 2.1(c)](../../manuscripts/trimodular-ip/sections/reduction.tex#L102)
and [Appendix A.1](../../manuscripts/trimodular-ip/sections/appendix.tex#L50)
allow positive integer coefficients when the input vector is integral.
[IntegralOutput.lean](../TrimodularIP/Toolkit/IntegralOutput.lean) proves
`GroupOptimization.TrimodularIP.Toolkit.timedIntegralDecomposition` using
the same `encodedAct` computation as [`timedDecomposition`](../TrimodularIP/Toolkit/Timed.lean).
The strengthened statement quantifies one program and one pair of time
and width exponents before all rational inputs. Its size parameter is
the sum of the matrix dimensions.

`IntegralDecodes` includes the original rational output specification.
Whenever the input values equal the rational image of an integer vector z,
the same returned fractions have integer values. Those integers give an
exact expansion of z. Each term has a positive coefficient and a conforming
circuit, or is a zero coefficient paired with a zero padding row.

Let D be the product of the input denominators. The cleared vector is Dz.
At each step the amount is either zero or the absolute value of a residual
coordinate. Divisibility by D therefore passes from the residual to the
amount and on to the next residual. Dividing the amounts by D proves
integrality, and cancelling D in the expansion gives the integer equality.
The program requires neither reduced fractions nor a test for integrality.
