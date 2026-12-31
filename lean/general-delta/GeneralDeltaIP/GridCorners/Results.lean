import GeneralDeltaChallenges.GridCross
import GeneralDeltaIP.TangleClosure.Cut

/-! # The four corners of the deletion and pinning partitions meet the terminals

Adjoining the exterior label to the first shore increases its rank by
one but cannot increase the rank of its union with the second shore.
This gives a strict submodularity inequality for the two cut orders.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Module

variable {K E : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {T X Y P Q : Set E} {s : ℕ} {e : E}

private theorem strict_order (xp : X = insert e P) (ep : e ∉ P) (ey : e ∉ Y)
    (gain : finrank K (project U (insert e P)) = finrank K (project U P) + 1)
    (flat : finrank K (project U (insert e Y)) = finrank K (project U Y) + 0) :
    cutOrder U (X ∪ Y) + cutOrder U (X ∩ Y) < cutOrder U X + cutOrder U Y := by
  have h₁ := finrank_project_submodular U P Y
  have h₂ := finrank_project_submodular U (P ∪ Y) (insert e Y)
  have eq₁ : (P ∪ Y) ∪ insert e Y = X ∪ Y := by
    rw [xp]
    ext
    simp only [Set.mem_insert_iff, Set.mem_union]
    tauto
  have eq₂ : (P ∪ Y) ∩ insert e Y = Y := by
    ext i
    simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_union]
    grind
  have eq₃ : P ∩ Y = X ∩ Y := by
    rw [xp]
    ext i
    simp only [Set.mem_insert_iff, Set.mem_inter_iff]
    grind
  rw [eq₁, eq₂] at h₂
  rw [eq₃] at h₁
  rw [← xp] at gain
  have opp := finrank_project_submodular U Xᶜ Yᶜ
  rw [← Set.compl_inter, ← Set.compl_union] at opp
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank U Y
  have := cutOrder_add_finrank U (X ∪ Y)
  have := cutOrder_add_finrank U (X ∩ Y)
  omega

private theorem balanced_order (size : Nat.card T = 2*s) (linked : FullyLinked U T)
    (hit : Nat.card ↥(T ∩ X) = s) : s ≤ cutOrder U X := by
  have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard T X
  have test := linked X
  simp only [Nat.card_coe_set_eq] at size hit test
  omega

omit [Fintype E] in
private theorem other_side (cut : TwoSides U T s e P Q 1)
    (hx : X ∈ ({P,Q} : Set (Set E))) :
    ∃ A ∈ ({P,Q} : Set (Set E)), Xᶜ = insert e A ∧ e ∉ A := by
  have flip (L R : Set E) (sep : Disjoint L R) (all : L ∪ R = survives e) :
      Lᶜ = insert e R ∧ e ∉ R := by
    have sides (i) : (i ∈ L ∨ i ∈ R) ↔ i ≠ e := Set.ext_iff.mp all i
    refine ⟨?_, fun h ↦ (sides e).mp (.inr h) rfl⟩
    ext i
    simp only [Set.mem_compl_iff, Set.mem_insert_iff]
    have a := sides i
    have b : i ∈ L → i ∉ R := fun h ↦ Set.disjoint_left.mp sep h
    tauto
  rcases hx with rfl | hx
  · exact ⟨Q, .inr rfl, flip _ _ cut.sep cut.union⟩
  rw [Set.mem_singleton_iff] at hx
  subst X
  exact ⟨P, .inl rfl, flip _ _ cut.sep.symm ((Set.union_comm ..).trans cut.union)⟩

theorem crossCorners : CrossCorners := by
  intro K E _ _ U T s e P Q R H size linked _ first second X hx Y hy
  by_contra empty
  have sub : T ∩ Y ⊆ T ∩ Xᶜ :=
    fun i h ↦ ⟨h.1, fun hit ↦ empty ⟨i,⟨h.1,hit⟩,h.2⟩⟩
  have cx : (T ∩ Xᶜ).ncard = s := by
    have total := Set.ncard_inter_add_ncard_sdiff_eq_ncard T X
    have count := first.size X hx
    rw [Nat.card_coe_set_eq] at count size
    change (T \ X).ncard = s
    omega
  have cy := second.size Y hy
  have same : T ∩ Y = T ∩ Xᶜ :=
    Set.eq_of_subset_of_ncard_le sub (by rw [cx, ← Nat.card_coe_set_eq, cy])
  have a : T ∩ (Xᶜ ∪ Y) = T ∩ Y := by
    rw [Set.inter_union_distrib_left, ← same, Set.union_self]
  have b : T ∩ (Xᶜ ∩ Y) = T ∩ Y := by
    rw [← Set.inter_assoc, ← same, Set.inter_assoc, Set.inter_self]
  have lo := balanced_order (X := Xᶜ ∪ Y) size linked (by rw [a,cy])
  have hi := balanced_order (X := Xᶜ ∩ Y) size linked (by rw [b,cy])
  obtain ⟨A,ha,eq,ea⟩ := other_side first hx
  have ey : e ∉ Y := by
    intro he
    have hit : e ∈ R ∪ H := by
      rcases hy with rfl | hy
      · exact .inl he
      exact .inr ((show Y = H from hy) ▸ he)
    rw [second.union] at hit
    exact hit rfl
  have strict := strict_order eq ea ey (first.gain A ha) (second.gain Y hy)
  rw [cutOrder_compl, first.order X hx, second.order Y hy] at strict
  omega

end GroupOptimization.GeneralDeltaIP.Grid
