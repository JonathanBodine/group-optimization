# Paid price queries in Lemmas 3.4 and 3.5

`TrimodularIP.FallbackCode.Fallback` exports two composable programs.

- `FallbackCode.priced` consumes `Nearby.DynamicRepresentative` and
  `RepresentativeCode.TimedRepresentative` to implement `FallbackCode.Priced`
  for either denominator. The bit-search budget K and enumeration size
  `(m+1)^K` are supplied in the input. Its price condition and 1170 cost bound refer only to tight
  rows. Both the positions and prices come as numerator and denominator
  arrays. Other input registers are specified in `Interface.lean`.
- `FallbackCode.fallback` consumes `Priced` to supply the expensive branch of
  `PriceJob.Fallback`. One machine works at every permitted price and every
  trial T, with the enumeration size included in the input. The inner label probes, the hypotheses
  creating this chart and the empty-price conclusion belong to the
  surrounding search, outside these programs.

The identity rows of the padded chart are found by scanning for unit rows.
Placing each coordinate of H on its first matching row preserves evaluation
on the entire integer image. Padding keeps circuit support inclusion and the
gcd of each image, so the circuit and ray hypotheses pass in both directions.
The program takes absolute price numerators. This preserves all tight prices
and allows arbitrary unused entries. Padded positions vanish on loose rows.
The representative's congruence and cost therefore imply precisely the
promises of the nearby procedure. The unknown dependence and witness search
are not input registers.

In the denominator-three fallback, absence of a cheap binary point implies
that doubling every price covers each charged primitive ray. The price LP
budget gives the nearby budget 2340 times the current trial T. Doubling
uses numerator addition and preserves the input denominators. This stage
requires no comparison with the unknown structural constant.

Checked by `lake build TrimodularIP.FallbackCode.Fallback` in the compact
WSL workspace.

`TrimodularIP.FallbackCode.Applied` supplies the two timed inputs
`Nearby.timedDynamic` and `RepresentativeCode.timedRepresentative`. The
resulting closed endpoints are `FallbackCode.timedPriced` and
`FallbackCode.timedFallback`.
