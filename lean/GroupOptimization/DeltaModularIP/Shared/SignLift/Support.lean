import GroupOptimization.DeltaModularIP.Shared.RationalWall.Signs

/-! # Lifting a graphic binary projection at cap one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

def unitPair (a z : E → V) (W : (V → ℚ) →ₗ[ℚ] (E → ℚ)) :=
  ∀ e, ∃ α β : ℚ, (α = 1 ∨ α = -1) ∧ (β = 1 ∨ β = -1) ∧
    ∀ u, W u e = α * u (z e) - β * u (a e)

end GroupOptimization.DeltaModularIP.Shared.SignLift

end

/-! # A nowhere-zero potential for signed incidence equations -/

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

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

theorem fullSupport :
    open Finset Matrix Function Cap Saturation in
    open scoped Classical in
    open Relations Replication in
    ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (W : (V → ℚ) →ₗ[ℚ] (E → ℚ)),
      unitPair a z W → finrank ℚ (LinearMap.range W) ≤ finrank ℚ (tension ℚ a z) →
      ∃ u ∈ LinearMap.ker W, ∀ v, u v ≠ 0 := by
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

end GroupOptimization.DeltaModularIP.Shared.SignLift

/-! # Combining lifts of the vertex stars -/

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Finset Subdivision
open scoped Classical

theorem stars :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Replication in
    ∀ {E V : Type} [Fintype V] (a z : E → V) (L : Submodule ℚ (E → ℚ)),
      (∀ y ∈ tension (ZMod 2) a z, ∃ x ∈ L, ∀ e, if y e = 0 then x e = 0 else x e = 1 ∨ x e = -1) →
      ∃ W, unitPair a z W ∧ LinearMap.range W ≤ L := by
  intro E V _ a z L lift
  choose R mem entry using fun v : V ↦
    lift (diff (ZMod 2) a z (Pi.single v 1)) ⟨_,rfl⟩
  let W : (V → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun u ↦ ∑ v, u v • R v
      map_add' := by intro u t; simp [add_smul,sum_add_distrib]
      map_smul' := by intro c u; simp [smul_sum,mul_smul] }
  have eval (u : V → ℚ) (e : E) : W u e = ∑ v, u v * R v e := by
    change (∑ v, u v • R v) e = _
    simp
  refine ⟨W,?_,?_⟩
  · intro e
    have test (v) := entry v e
    change ∀ v, if (Pi.single v 1 : V → ZMod 2) (z e) - (Pi.single v 1 : V → ZMod 2) (a e) = 0
      then R v e = 0 else R v e = 1 ∨ R v e = -1 at test
    by_cases eq : z e = a e
    · have zero (v) : R v e = 0 := by simpa [eq] using test v
      exact ⟨1,1,Or.inl rfl,Or.inl rfl,fun u ↦ by simp [eval,zero,eq]⟩
    have right : R (z e) e = 1 ∨ R (z e) e = -1 := by
      simpa [Ne.symm eq] using test (z e)
    have left : R (a e) e = 1 ∨ R (a e) e = -1 := by
      simpa [eq] using test (a e)
    refine ⟨R (z e) e,-R (a e) e,right,?_,?_⟩
    · rcases left with pos|neg
      · exact Or.inr (congrArg Neg.neg pos)
      exact Or.inl (by rw [neg,neg_neg])
    intro u
    rw [eval,← sum_subset (subset_univ ({z e,a e} : Finset V)) ?_,sum_pair eq]
    · ring
    intro v _ out
    simp only [mem_insert,mem_singleton,not_or] at out
    have zero : R v e = 0 := by simpa [Ne.symm out.1,Ne.symm out.2] using test v
    rw [zero,mul_zero]
  rintro _ ⟨u,rfl⟩
  exact L.sum_mem fun v _ ↦ L.smul_mem (u v) (mem v)

end GroupOptimization.DeltaModularIP.Shared.SignLift
