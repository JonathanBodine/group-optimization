import GeneralDeltaChallenges.FlowEqualityWedge
import GeneralDeltaIP.FlowEquality.Plane

/-! # Wedges after projection to a quotient -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {U K : Type} [Field K] [Fintype U]
  {W Q : Submodule K (U → K)} {x y a b : U → K}

omit [Fintype U] in
theorem Independent.out (h : Independent W x y) : x ∉ W ⊔ Submodule.span K {y} := by
  intro m
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact one_ne_zero (h 1 (-c) (by simpa)).1

theorem Independent.dim (h : Independent W x y) :
    finrank K (W ⊔ plane K x y : Submodule K (U → K)) = finrank K W + 2 := by
  have d := Submodule.finrank_sup_span_singleton h.swap.out
  rw [plane,← Set.singleton_union,Submodule.span_union,← sup_assoc,d,
    Submodule.finrank_sup_span_singleton h.left]

theorem separates (out : x ∉ W) : ∃ u, Kills W u ∧ x ⬝ᵥ u ≠ 0 := by
  obtain ⟨g,live,ker⟩ := Submodule.exists_le_ker_of_notMem out
  let u := fun i ↦ g (Pi.single i 1)
  have value (v) : v ⬝ᵥ u = g v := by
    have eq : v = ∑ i, v i • Pi.single i (1 : K) := by
      ext
      simp [Finset.sum_apply,Pi.single_apply]
    exact Eq.trans (show v ⬝ᵥ u = g (∑ i, v i • Pi.single i (1 : K)) by
      simp [map_sum,dotProduct,u]) (congrArg g eq.symm)
  exact ⟨u,fun v hv ↦ (value v).trans (LinearMap.mem_ker.mp (ker hv)),by rwa [value]⟩

theorem Independent.dual (h : Independent W x y) :
    ∃ u, Kills W u ∧ x ⬝ᵥ u ≠ 0 ∧ y ⬝ᵥ u = 0 := by
  obtain ⟨u,k,l⟩ := separates h.out
  exact ⟨u,fun _ m ↦ k _ (Submodule.mem_sup_left m),l,
    k _ (Submodule.mem_sup_right (Submodule.subset_span (by simp)))⟩

theorem wedge_action (x y u : U → K) :
    wedge x y *ᵥ u = (y ⬝ᵥ u) • x - (x ⬝ᵥ u) • y := by
  rw [wedge,sub_mulVec]
  ext i
  simp only [Pi.sub_apply,mulVec,dotProduct,vecMulVec_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem wedge_in (x y u : U → K) : wedge x y *ᵥ u ∈ plane K x y := by
  rw [wedge_action]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ plane_left)
    (Submodule.smul_mem _ _ plane_right)

omit [Fintype U] in
theorem smul_out {c : K} (nc : c ≠ 0) (h : c • x ∈ W) : x ∈ W := by
  simpa [smul_smul,nc] using W.smul_mem c⁻¹ h

theorem wedgePlane : WedgePlane := by
  intro K U _ _ W s x y a b ns rule h
  let Q := W ⊔ plane K a b
  have ok (u) (hu : Kills W u) : wedge x y *ᵥ u ∈ Q := by
    have hit := rule u hu
    rw [sub_mulVec,smul_mulVec] at hit
    exact smul_out ns ((Submodule.sub_mem_iff_left _
      (Submodule.mem_sup_right (wedge_in a b u))).mp (Submodule.mem_sup_left hit))
  obtain ⟨u,k,m,n⟩ := h.dual
  obtain ⟨v,l,r,t⟩ := h.swap.dual
  have left := ok v l
  have right := ok u k
  rw [wedge_action,t,zero_smul,sub_zero] at left
  rw [wedge_action,n,zero_smul,zero_sub] at right
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le le_sup_left (plane_le (smul_out r left)
      (smul_out m (Q.neg_mem_iff.mp right)))
  rw [h.dim]
  exact (dim_sum _ _).trans (Nat.add_le_add_left (dim_plane _ _) _)

theorem wedgeProduct : WedgeProduct := by
  intro K U _ _ W s x y a b rule h c d ha hb
  obtain ⟨u,k,m,n⟩ := h.swap.dual
  have ax := k _ ha
  have by' := k _ hb
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,n,mul_zero,sub_zero,
    sub_eq_zero] at ax by'
  have val := rule u k
  rw [sub_mulVec,smul_mulVec,wedge_action,wedge_action,n,ax,by',zero_smul,sub_zero,
    zero_smul,sub_zero] at val
  have res := W.add_mem val (W.smul_mem (d * (y ⬝ᵥ u)) ha)
  rw [smul_sub,sub_add_sub_cancel,smul_smul,smul_smul,← sub_smul] at res
  have eq := (h _ 0 (by simpa using res)).1
  apply mul_right_cancel₀ m
  linear_combination -eq

end GroupOptimization.GeneralDeltaIP.Flow.Equality
