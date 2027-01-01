import GeneralDeltaChallenges.Paper6ArityBatch

/-! # Computing both complete local trace matrices on every output wing -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Explicit

variable {p k d n : ℕ}

/-- A matrix with columns partitioned into physical and trace coordinates
is stored in two slices of each row. The kernel matrix splits physical
columns into the private pivot and nonpivot lists as well. -/
def packed (T : Mat ℤ p n) (A : Mat ℤ d n) (e : Fin p ⊕ Fin k ≃ Fin n) : Value :=
  let K := Charts.kernel T A e
  let L := Charts.rows T A
  let row := fun i ↦ Value.pair (.integerVector (L i ∘ Sum.inl)) (.integerVector (L i ∘ Sum.inr))
  let col := fun i ↦ Value.pair (.integerVector (fun a ↦ K i (.inl (.inl a))))
    (.pair (.integerVector (fun b ↦ K i (.inl (.inr b)))) (.integerVector (K i ∘ Sum.inr)))
  .pair (.pair (PathTest.points (e ∘ Sum.inl)) (PathTest.points (e ∘ Sum.inr)))
    (.pair (.vec k col) (.pair (.vec p (row ∘ Sum.inl)) (.vec d (row ∘ Sum.inr))))

def ChartCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {v n : Ω → ℕ}
    {U : ∀ i, Wing (v i) (n i)},
    BitData src (fun i ↦ .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx (n i)) (U i).data)) →
    (∀ i, (U i).Valid) →
    ∃ (k : Ω → ℕ) (e : ∀ i, Fin (U i).p ⊕ Fin (k i) ≃ Fin (n i)),
      BitData src (fun i ↦ packed (U i).T (U i).A (e i)) ∧
      ∀ i, Charts.Ready (U i).T (U i).A (e i)

end Explicit

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
