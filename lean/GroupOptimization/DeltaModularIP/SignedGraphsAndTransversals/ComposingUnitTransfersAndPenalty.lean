import GroupOptimization.DeltaModularIP.Shared.Flow.Partition
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ExchangePropertyHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open Shared.Flow.Tables in
private theorem composingUnitTransfersAndPenalty_aux_travel (x y : Triple) :
    penalty x y = (travel x y : ℚ) / 2 := by
  simp [penalty, travel]

open Shared.Flow.Tables in
/-- Lemma 12.3 (Composing unit transfers and an ℓ₁ penalty). Composable transfers
admit complementary entries preserving the sum of labels without increasing cost.
Adding half the ℓ₁ distance from any fixed zero-sum trace preserves exchange. -/
theorem composingUnitTransfersAndPenalty {G : Type} [AddCommGroup G] [Fintype G]
    (C : TraceTable G) (hC : C.Exchange) :
    (∀ ξ z w a₁ a₂ c₁ c₂, C.Offers (ξ + z) a₁ c₁ → C.Offers (ξ + w) a₂ c₂ →
      Transfer z → Transfer w → (z + w = 0 ∨ Transfer (z + w)) →
      ∃ a' a'' c' c'', C.Offers ξ a' c' ∧ C.Offers (ξ + z + w) a'' c'' ∧
        a' + a'' = a₁ + a₂ ∧ c' + c'' ≤ c₁ + c₂) ∧
    (∀ ξ₀ ∈ W, ∀ D : TraceTable G,
      (∀ ξ a c, D.Offers ξ a c ↔ C.Offers ξ a (c - penalty ξ₀ ξ)) → D.Exchange) ∧
    (∀ ζ ∈ W, penalty 0 ζ = ↑(Finset.univ.sup fun i ↦ (ζ i).natAbs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ξ z w a₁ a₂ c₁ c₂ hx hy hz hw hzw
    obtain ⟨m, d, a, c, hd, ha, hc, steps, sub⟩ := exchangeProperty_aux_steps hC hx hy
    have within : Ports.Within (-z) (ξ + w - (ξ + z)) := by
      intro i
      have hz' := abs_le.mp (hz.1.2 i)
      have hw' := abs_le.mp (hw.1.2 i)
      have h : |z i + w i| ≤ 1 := by
        change |(z + w) i| ≤ 1
        rcases hzw with he | ht
        · rw [he]; simp
        exact ht.1.2 i
      have := abs_le.mp h
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      omega
    have neg : -z ∈ W := by
      have h : z 0 + z 1 + z 2 = 0 := hz.1.1
      simp only [W, Set.mem_ofPred_eq, Pi.neg_apply]
      omega
    obtain ⟨J, _, hJ⟩ := Ports.subcollection (fun i _ ↦ ⟨(steps i).1,
      Ports.ConformalWithin (exchangeProperty_aux_conformal (steps i).2) (steps i).1.2⟩)
      hd neg within
    obtain ⟨b, hb, hbc⟩ := sub J
    obtain ⟨b', hb', hbc'⟩ := sub Jᶜ
    rw [hJ, add_neg_cancel_right] at hb
    have hJ' : (∑ i ∈ Jᶜ, d i) = w := by
      have h := J.sum_add_sum_compl d
      rw [hd, hJ] at h
      exact (eq_sub_of_add_eq' h).trans (by abel)
    rw [hJ'] at hb'
    refine ⟨_, _, b, b', hb, hb', ?_, ?_⟩
    · rw [add_add_add_comm, J.sum_add_sum_compl, ha]
      abel
    · linarith [J.sum_add_sum_compl c]
  · intro ξ₀ _ D hD i j
    let x := D.entry i
    let y := D.entry j
    have hx : D.Offers x.q x.h x.c := ⟨i, rfl⟩
    have hy : D.Offers y.q y.h y.c := ⟨j, rfl⟩
    obtain ⟨m, z, a, c, hz, ha, hc, step, sub⟩ := exchangeProperty_aux_steps hC
      ((hD _ _ _).1 hx) ((hD _ _ _).1 hy)
    obtain ⟨w, hw, bound⟩ := increments ξ₀ x.q
      (same_sign (fun l ↦ exchangeProperty_aux_conformal (step l).2)) Finset.univ
    rw [hz, add_sub_cancel] at hw
    refine ⟨m, z, a, fun l ↦ c l + (w l : ℚ) / 2, hz, ha, ?_, step, fun J ↦ ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Int.cast_sum, hc,
        composingUnitTransfersAndPenalty_aux_travel, composingUnitTransfersAndPenalty_aux_travel,
        hw, Int.cast_add]
      change _ = y.c - x.c
      ring
    · obtain ⟨v, hv, hv'⟩ := sub J
      let r := x.q + ∑ l ∈ J, z l
      refine ⟨v + penalty ξ₀ r, (hD _ _ _).2 ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact hv
      have h : (travel ξ₀ r : ℚ) ≤ (travel ξ₀ x.q : ℚ) + ↑(∑ l ∈ J, w l) := by
        exact_mod_cast bound J (Finset.subset_univ _)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Int.cast_sum,
        composingUnitTransfersAndPenalty_aux_travel]
      rw [composingUnitTransfersAndPenalty_aux_travel] at hv'
      change _ ≤ x.c + _
      linarith
  · intro ζ hζ
    change ζ 0 + ζ 1 + ζ 2 = 0 at hζ
    rw [composingUnitTransfersAndPenalty_aux_travel, div_eq_iff (by norm_num : (2:ℚ) ≠ 0)]
    have he : travel 0 ζ = (↑(Finset.univ.sup fun i ↦ (ζ i).natAbs) : ℤ) * 2 := by
      simp only [travel, Fin.sum_univ_three, Pi.zero_apply, sub_zero]
      rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
      simp only [Finset.sup_insert, Finset.sup_singleton, abs_eq_max_neg]
      omega
    exact_mod_cast he

end GroupOptimization.DeltaModularIP
end
