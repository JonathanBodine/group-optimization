import GeneralDeltaChallenges.RegularPredict

/-! # An implication closure stays inside every side fitting the prediction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem reach_flood {X : Finset (Fin n)} {i : Fin n} :
    i ∈ flood B C X ↔ ∃ j ∈ X, Stable.CanReach (faults B C) j i := by
  simp only [flood,mem_filter,mem_univ,true_and]

theorem flood_ok : Flood := by
  intro n B C X
  refine ⟨fun i hi ↦ reach_flood.mpr ⟨i,hi,.refl⟩,?_,?_⟩
  · let S := flood B C X
    have eq : rect B S Sᶜ = rect C S Sᶜ := by
      ext i j
      change B i.val j.val = C i.val j.val
      by_contra ne
      obtain ⟨u,hu,h⟩ := reach_flood.mp i.property
      have step : (i.val,j.val) ∈ faults B C := mem_filter.mpr ⟨mem_univ _,ne⟩
      exact (mem_compl.mp j.property) (reach_flood.mpr ⟨u,hu,h.tail step⟩)
    change (rect B S Sᶜ).rank ≤ _
    rw [eq]
    exact rank_submatrix_le _ _ _
  intro S sub eq i hi
  obtain ⟨j,hj,h⟩ := reach_flood.mp hi
  clear hi
  induction h with
  | refl => exact sub hj
  | tail _ edge ih =>
    by_contra out
    exact (mem_filter.mp edge).2 (eq _ ih _ (mem_compl.mpr out))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
