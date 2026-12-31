import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaChallenges.RelationReduced

/-! # The case with no positive-dimensional clean section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

open Wing

theorem zero_pair {E M : Type} [Fintype E] [Fintype M] {T : Rel E M} {r : ℕ}
    (even : EvenMarks T) (mx : Maximum T 0 r) : PairGen T := by
  apply (pairCriterion T).mpr
  intro x el
  by_cases large : 4 ≤ wt (marks E M x)
  · let H := center T (support x)ᶜ
    have mem : x ∈ H := mem_center_iff.mpr ⟨el.1,
      fun _ h ↦ by_contra fun n ↦ h n⟩
    have clean : Clean H := by
      intro y hy ny
      obtain ⟨ht,zero⟩ := mem_center_iff.mp hy
      have sub : support y ⊆ support x :=
        fun i hi ↦ by_contra fun n ↦ hi (zero i n)
      have eq := bits_equal (Set.Subset.antisymm sub (el.2.2 y ht ny sub))
      rwa [eq]
    have h := (mx.2 H ⟨_,rfl⟩ clean).1
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h),Submodule.mem_bot] at mem
    exact False.elim (el.2.1 mem)
  unfold wt at large ⊢
  rw [← Nat.card_coe_set_eq] at large ⊢
  exact Pair.support_le_two (even x el.1) (by omega)

end GroupOptimization.GeneralDeltaIP.Relations
