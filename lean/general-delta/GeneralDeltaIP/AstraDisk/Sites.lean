import GeneralDeltaChallenges.AstraDiskSites
import GeneralDeltaIP.Paper3.SparseArrange

/-! # Specializing the separated-site construction to the given branches -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Grid Interior Paper.S3.Sparse Switch Function
open scoped Classical


lemma sitesConnected (n : ℕ) : BoxGrid.Tied (left (n := n)) right Set.univ := by
  intro f hf
  have h (i j : Fin (n+1)) : f (i,j) = f (0,0) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (hf (.inr (0,j)) trivial trivial).symm.trans ih
    | succ i ih => exact (hf (.inl (i,j)) trivial trivial).symm.trans ih
  rintro ⟨i,j⟩ _ ⟨k,l⟩ _
  exact (h i j).trans (h k l).symm

theorem switchingSites : SwitchingSites := by
  intro h _
  let c := room (2*h) (2*h)
  refine ⟨c,by unfold c room height; omega,?_⟩
  intro n S hs sep depth J _ g hg
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    have hc : c ≤ n := (depth x hx).2.1.trans' (Nat.le_add_left _ _)
    have size : Fintype.card S ≤ h := by rwa [Set.fintypeCard_eq_ncard]
    have small : Fintype.card J ≤ Fintype.card S := Fintype.card_le_of_surjective g hg
    exact mobile (h := 2*h) (t := 2*h) le_rfl le_rfl hc sep depth
      (by change Fintype.card S + Fintype.card J ≤ 2*h; omega) _ _ Subtype.val_injective (by simp)
  have empty (i : S) : False := hS ⟨i,i.property⟩
  have noneJ (j : J) : False := empty (hg j).choose
  let t := fun _ : Vertex n ↦ (none : Option J)
  refine ⟨t,fun _ ↦ ⟨t,⟨?_,?_,?_⟩,fun _ _ ↦ rfl,fun i ↦ (empty i).elim⟩⟩
  · rintro (_|j)
    · exact ⟨(0,0),rfl⟩
    · exact (noneJ j).elim
  · rintro (_|j)
    · simpa [t] using sitesConnected n
    · exact (noneJ j).elim
  · exact fun j ↦ (noneJ j).elim

end GroupOptimization.GeneralDeltaIP.Astra.Disk
