import GeneralDeltaChallenges.RepairFinish
import GeneralDeltaIP.CliqueRepair.Maximum
import GeneralDeltaIP.Pair.Cells

/-! # Reading weight and parity on the output positions -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Function
open scoped Classical

private theorem output_card {E M : Type} (A : Set (E ⊕ M)) :
    (A ∩ output E M).ncard = (Sum.inr ⁻¹' A).ncard := by
  have eq : A ∩ output E M = Sum.inr '' (Sum.inr ⁻¹' A) := by
    ext i
    constructor
    · rintro ⟨hi, m, rfl⟩
      exact ⟨m, hi, rfl⟩
    rintro ⟨m, hm, rfl⟩
    exact ⟨hm, m, rfl⟩
  rw [eq, Set.ncard_image_of_injective _ Sum.inr_injective]

theorem size_output {E M : Type} [Fintype E] [Fintype M] (x : Bits (E ⊕ M)) :
    size (output E M) x = wt (marks E M x) :=
  output_card (support x)

theorem markIdentities : MarkIdentities := by
  intro E M _ _ T
  simp only [Clean, Large, size_output]
  rfl

theorem activeIdentity : ActiveIdentity := by
  intro E M _ _ T
  exact (output_card (live T)).symm

theorem evenFlag : EvenFlag := by
  intro E M _ _ T A even two
  have supp : support (flag A) = A := by
    ext i
    by_cases hi : i ∈ A <;> simp [mem_support, flag, hi]
  have sum : ∑ i, flag A (.inr i) = 0 := by
    change ∑ i, marks E M (flag A) i = 0
    rw [Pair.sum_eq_support_card, Nat.card_coe_set_eq, ← wt, ← size_output, size, supp, two]
    decide
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    even _ hx, sum, smul_zero, add_zero]

theorem maxClean : MaxClean := by
  intro E M _ _ T
  exact Relations.maximum T

end GroupOptimization.GeneralDeltaIP.PairRepair
