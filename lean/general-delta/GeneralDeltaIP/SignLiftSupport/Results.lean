import GeneralDeltaChallenges.SignLift
import GeneralDeltaIP.Binary.Metric

/-! # A nowhere-zero potential for signed incidence equations -/

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Module Subdivision Binary

variable {E V : Type} {a z : E → V} {W : (V → ℚ) →ₗ[ℚ] (E → ℚ)}

/-- A kernel vector of maximal support has no nonzero kernel vector
supported entirely outside it. -/
private theorem maximal [Fintype V] (U : Submodule ℚ (V → ℚ)) :
    ∃ c ∈ U, ∀ y ∈ U, (∀ v, c v * y v = 0) → y = 0 := by
  let supports := Function.support '' (U : Set (V → ℚ))
  have nonempty : supports.Nonempty := ⟨_,0,U.zero_mem,rfl⟩
  obtain ⟨_,⟨c,hc,rfl⟩,best⟩ := Set.exists_max_image supports Set.ncard supports.toFinite nonempty
  refine ⟨c,hc,?_⟩
  intro y hy dis
  have sub : Function.support c ⊆ Function.support (c+y) := by
    intro v hv
    have zero := (mul_eq_zero.mp (dis v)).resolve_left hv
    change c v + y v ≠ 0
    rwa [zero,add_zero]
  have eq := Set.eq_of_subset_of_ncard_le sub (best _ ⟨_,U.add_mem hc hy,rfl⟩)
  funext v
  by_contra ne
  have zero := (mul_eq_zero.mp (dis v)).resolve_right ne
  have live : v ∈ Function.support (c+y) := by
    change c v + y v ≠ 0
    rwa [zero,zero_add]
  exact (show v ∈ Function.support c from eq.symm ▸ live) zero

private theorem product (pair : unitPair a z W) {c y : V → ℚ}
    (hc : c ∈ LinearMap.ker W) (hy : y ∈ LinearMap.ker W) (e : E) :
    c (z e) * y (z e) = c (a e) * y (a e) := by
  obtain ⟨α,β,sa,sb,row⟩ := pair e
  have rel (w : V → ℚ) (hw : w ∈ LinearMap.ker W) : α * w (z e) = β * w (a e) :=
    sub_eq_zero.mp ((row w).symm.trans (congrFun (LinearMap.mem_ker.mp hw) e))
  have eq := congrArg₂ (· * ·) (rel c hc) (rel y hy)
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> simpa using eq

theorem fullSupport : FullSupport := by
  intro E V _ _ a z W pair bound
  obtain ⟨c,hc,maximality⟩ := maximal (LinearMap.ker W)
  let M : (V → ℚ) →ₗ[ℚ] (V → ℚ) := {
    toFun := fun y v ↦ c v * y v
    map_add' := by intro x y; funext v; exact mul_add _ _ _
    map_smul' := by intro b x; funext v; exact mul_left_comm _ _ _ }
  have zero : LinearMap.ker W ⊓ LinearMap.ker M = ⊥ := by
    apply bot_unique
    rintro y ⟨hy,hm⟩
    rw [Submodule.mem_bot]
    exact maximality y hy (fun v ↦ congrFun (LinearMap.mem_ker.mp hm) v)
  have sub : (LinearMap.ker W).map M ≤ LinearMap.ker (diff ℚ a z) := by
    rintro _ ⟨y,hy,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun e ↦ sub_eq_zero.mpr (product pair hc hy e))
  have eq : (LinearMap.ker W).map M = LinearMap.ker (diff ℚ a z) := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have rank := finrank_map_add_finrank_inf_ker (LinearMap.ker W) M
    rw [zero,finrank_bot,add_zero] at rank
    have signed := W.finrank_range_add_finrank_ker
    have plain := (diff ℚ a z).finrank_range_add_finrank_ker
    unfold tension at bound
    omega
  have one : (1 : V → ℚ) ∈ LinearMap.ker (diff ℚ a z) :=
    LinearMap.mem_ker.mpr (funext fun _ ↦ sub_self (1 : ℚ))
  obtain ⟨y,_,hy⟩ := eq.ge one
  refine ⟨c,hc,?_⟩
  intro v hv
  have val : c v * y v = 1 := congrFun hy v
  simp [hv] at val

end GroupOptimization.GeneralDeltaIP.SignLift
