import GeneralDeltaChallenges.FlowEqualityPlane

/-! # Two columns modulo a subspace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {K U I : Type} [Field K] {W Q : Submodule K (U → K)}
  {x y z : U → K}

theorem Independent.swap (h : Independent W x y) : Independent W y x :=
  fun a b m ↦ (h b a (by rwa [add_comm])).symm

theorem Independent.left (h : Independent W x y) : x ∉ W := fun m ↦
  one_ne_zero (h 1 0 (by simpa)).1

theorem Independent.mono (h : Independent Q x y) (le : W ≤ Q) : Independent W x y :=
  fun a b m ↦ h a b (le m)

theorem plane_mem : z ∈ plane K x y ↔ ∃ a b : K, a • x + b • y = z :=
  Submodule.mem_span_pair

theorem plane_left : x ∈ plane K x y := Submodule.subset_span (by simp)
theorem plane_right : y ∈ plane K x y := Submodule.subset_span (by simp)

theorem plane_le (a : x ∈ W) (b : y ∈ W) : plane K x y ≤ W :=
  Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨a,Set.singleton_subset_iff.mpr b⟩)

theorem solve_mem {c d : K} (m : c • x + d • y ∈ W) (nc : c ≠ 0) (my : y ∈ W) :
    x ∈ W := by
  have h := W.smul_mem c⁻¹ (W.sub_mem m (W.smul_mem d my))
  simpa [smul_smul,nc] using h

theorem dependent (h : ¬ Independent W x y) :
    ∃ Q : Submodule K (U → K), W ≤ Q ∧ x ∈ Q ∧ y ∈ Q ∧
      ∃ u : U → K, Q = W ⊔ Submodule.span K {u} := by
  unfold Independent at h
  push Not at h
  obtain ⟨a,b,m,ne⟩ := h
  by_cases ha : a = 0
  · let Q := W ⊔ Submodule.span K {x}
    have hx : x ∈ Q := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    exact ⟨Q,le_sup_left,hx,solve_mem (W := Q) (Submodule.mem_sup_left
      (by rw [add_comm]; exact m)) (ne ha) hx,x,rfl⟩
  let Q := W ⊔ Submodule.span K {y}
  have hy : y ∈ Q := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  exact ⟨Q,le_sup_left,solve_mem (Submodule.mem_sup_left m) ha hy,hy,y,rfl⟩

theorem col_mem [Fintype I] (A : Matrix U I K) (i : I) : A.col i ∈ space A :=
  ⟨Pi.single i 1,by ext; simp⟩

theorem space_le [Fintype I] (A : Matrix U I K) (h : ∀ i, A.col i ∈ W) : space A ≤ W := by
  rintro _ ⟨v,rfl⟩
  have eq : A.mulVecLin v = ∑ i, v i • A.col i := by
    ext
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ W.smul_mem _ (h i)

theorem finrank_span_singleton_le (x : U → K) : finrank K (Submodule.span K {x}) ≤ 1 := by
  by_cases h : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr h]; simp
  exact (finrank_span_singleton h).le

variable [Fintype U]

theorem dim_sum (W Q : Submodule K (U → K)) :
    finrank K (W ⊔ Q : Submodule K (U → K)) ≤ finrank K W + finrank K Q :=
  (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le

theorem dim_plane (x y : U → K) : finrank K (plane K x y) ≤ 2 := by
  rw [plane,← Set.singleton_union,Submodule.span_union]
  exact (dim_sum _ _).trans (Nat.add_le_add (finrank_span_singleton_le _)
    (finrank_span_singleton_le _))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
