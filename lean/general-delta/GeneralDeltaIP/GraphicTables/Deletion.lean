import GeneralDeltaIP.LaneRealization.Results
import GeneralDeltaIP.BalancedMatchings.Results

/-! # A transversal for marked lane matchings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Assembly StarRefinement GraphPorts

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A}

variable [Fintype I]

theorem total (N : Network P k A) (S : Finset A) :
    (∑ i, totals N S i) = ∑ e ∈ S, N.tag e := by
  simp_rw [totals, sum_filter]
  rw [sum_comm]
  simp

theorem preserve (shape : P.Shape (.graphic v D)) (test : P.Rule (.graphic v D) (3*(k+1)))
    {S : Finset A} (ok : (channels N D).Valid S) (zero : (∑ e ∈ S, (N.tag e).1) = 0) :
    (∑ e ∈ S, (N.tag e).2) = 0 := by
  obtain ⟨z, ker, _, req⟩ := realize_matching shape ok
  have eq := total N S
  rw [← Prod.fst_sum, ← eq, Prod.fst_sum] at zero
  rw [← Prod.snd_sum, ← eq, Prod.snd_sum]
  exact test z _ ker req zero

def Hits (N : Network P k A) (D : Graph v a) (p : ℕ) (X : Finset (Channel I k)) : Prop :=
  ∀ S, (channels N D).Valid S → ¬ (p : ℤ) ∣ (∑ e ∈ S, (N.tag e).2) →
    ∃ e ∈ S, (channels N D).first e ∈ X ∨ (channels N D).last e ∈ X

theorem deletion (q p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) → ∀ {I A : Type} [Fintype I] [Fintype A]
      {a v : ℕ} {P : Tables I a G} {D : Graph v a} (N : Network P k A),
      P.Shape (.graphic v D) → P.Rule (.graphic v D) (3*(k+1)) →
      ∃ X : Finset (Channel I k), X.card ≤ k ∧ Hits N D p X := by
  obtain ⟨k, cut⟩ := balancedMatchings q p hp
  refine ⟨k, ?_⟩
  intro G _ _ card cop I A _ _ a v P D N shape test
  let t (e) : G × ZMod p := ((N.tag e).1, (N.tag e).2)
  obtain ⟨X, bound, hit⟩ := cut card cop (channels N D) t (by
    intro S ok zero
    have val := preserve shape test ok zero
    change ∑ e ∈ S, ((N.tag e).2 : ZMod p) = 0
    rw [← Int.cast_sum, val, Int.cast_zero])
  refine ⟨X, bound, fun S ok mark ↦ hit S ok ?_⟩
  change ∑ e ∈ S, ((N.tag e).2 : ZMod p) ≠ 0
  rw [← Int.cast_sum, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact mark

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
