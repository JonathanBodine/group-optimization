import GeneralDeltaChallenges.GridSeries
import GeneralDeltaIP.GridPrune.Results
import GeneralDeltaIP.GridSelect.Dual
import Mathlib.Combinatorics.Pigeonhole

/-! # Trimming repeated coordinates in a restricted dual -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Module Finset
open scoped Classical

/-- Each surviving coordinate labels a linear functional on the projection.
No functional labels more than the allowed number of coordinates. -/
theorem coordinateCount : CoordinateCount := by
  intro E _ V S h
  let W := project V S
  let col (i : E) : W →ₗ[ZMod 2] ZMod 2 :=
    if hi : i ∈ S then (LinearMap.proj (⟨i,hi⟩ : S)).comp W.subtype else 0
  let _ := Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 ↦ (f : W → ZMod 2))
    DFunLike.coe_injective
  let Y := S \ thick V h
  by_contra! bad
  have size : (univ : Finset (W →ₗ[ZMod 2] ZMod 2)).card * h < Y.toFinset.card := by
    rw [card_univ,Module.card_eq_pow_finrank (K := ZMod 2) (V := W →ₗ[ZMod 2] ZMod 2),
      Module.finrank_linearMap,Module.finrank_self,mul_one,ZMod.card,mul_comm,
      Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact bad
  obtain ⟨f,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := col) (fun _ _ ↦ mem_univ _) size
  obtain ⟨e,he⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  obtain ⟨ey,eq⟩ := mem_filter.mp he
  have live : e ∈ Y := Set.mem_toFinset.mp ey
  apply live.2
  change h ≤ (copies V e).ncard
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
  refine many.le.trans (card_le_card ?_)
  intro i hi
  obtain ⟨iy,same⟩ := mem_filter.mp hi
  have inside : i ∈ Y := Set.mem_toFinset.mp iy
  have agree := same.trans eq.symm
  simp only [col,dite_eq_left inside.1,dite_eq_left live.1] at agree
  apply Set.mem_toFinset.mpr
  intro x hx
  exact DFunLike.congr_fun agree ⟨_,mem_project.mpr ⟨x,hx,rfl⟩⟩

/-- The nullity added by the free labels equals their dual rank after
pinning everything outside the two sets. -/
theorem projectedNullity : ProjectedNullity := by
  intro E _ U A S dis
  have full := nullity_add_dual_rank U (A ∪ S)
  have base := nullity_add_dual_rank U A
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have dualPin := Outside.pin_rank (dual U) (A ∪ S)ᶜ S
  have eq : S ∪ (A ∪ S)ᶜ = Aᶜ := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    simp only [Set.mem_union,Set.mem_compl_iff]
    tauto
  rw [eq] at dualPin
  have := Capacity.card U A
  have := Capacity.card U (A ∪ S)
  unfold nullity at base full ⊢
  rw [Set.ncard_union_eq dis] at full
  omega

theorem nullity_loss {E : Type} [Fintype E] (U : Space E) {A S Y : Set E}
    (dis : Disjoint A S) (sub : Y ⊆ S) :
    nullity (center U A) S = nullity (center U A) Y +
      rk (center (dual U) (A ∪ S)ᶜ) (S \ Y) := by
  rw [projectedNullity U A S dis,projectedNullity U A Y (dis.mono_right sub)]
  have outside : (A ∪ Y)ᶜ = (A ∪ S)ᶜ ∪ (S \ Y) := by
    ext i
    have : i ∈ A → i ∈ S → False := fun a s ↦ Set.disjoint_left.mp dis a s
    have le : i ∈ Y → i ∈ S := fun iy ↦ sub iy
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_sdiff]
    tauto
  rw [outside,center_union,Outside.pin_rank _ (S \ Y) Y,Set.union_sdiff_cancel sub]

theorem trimming : Trimming := by
  intro E _ U d h thin A S dis
  let V := center (dual U) (A ∪ S)ᶜ
  let Y := S \ thick V h
  have sub : Y ⊆ S := Set.sdiff_subset
  refine ⟨Y,sub,?_,?_⟩
  · rw [projectedNullity U A S dis]
    exact coordinateCount V S h
  rw [nullity_loss U dis sub]
  have small : S \ Y ⊆ thick V h := by
    rintro i ⟨hi,off⟩
    by_contra short
    exact off ⟨hi,short⟩
  exact Nat.add_le_add_left ((Linking.mono V small).trans (thin _)) _

end GroupOptimization.GeneralDeltaIP.Grid
