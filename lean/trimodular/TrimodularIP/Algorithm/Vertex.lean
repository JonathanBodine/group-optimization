import TrimodularIP.Algorithm.Lattice

/-!
# Tight rows at a vertex of a unit box

A nonzero direction annihilating all tight rows would allow a small
symmetric displacement. The proof includes zero fixed rows and repeated
constraints without changing the row index type.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Filter Topology
open scoped Classical

variable {ι : Type} {n : ℕ} {X : UnitBox ι n} {v d : Fin n → ℝ}

theorem tight_sign (X : UnitBox ι n) (v : Fin n → ℝ) (i : X.Tight v) :
    realMat (X.tightMatrix v) i =
      if X.slack v i.val = 0 then realMat X.Q i.val else -realMat X.Q i.val := by
  split <;> rename_i he <;> ext j <;> simp [tightMatrix,realMat,he]

theorem tight_selection (X : UnitBox ι n) (v : Fin n → ℝ) :
    SignedRows (realMat X.Q) (realMat (X.tightMatrix v)) := by
  intro i
  rw [X.tight_sign v i]
  split
  · exact ⟨i.val,1,abs_one,by simp⟩
  · exact ⟨i.val,-1,by norm_num,by simp⟩

theorem tight_integer (X : UnitBox ι n) (v : Fin n → ℝ) (i : X.Tight v) :
    ∃ z : ℤ, realVec ((X.tightMatrix v) i) ⬝ᵥ v = z := by
  change ∃ z : ℤ, realMat (X.tightMatrix v) i ⬝ᵥ v = z
  rw [X.tight_sign v i]
  rcases i.property with hi|hi
  · refine ⟨-X.a i.val,?_⟩
    rw [ite_eq_left hi,Int.cast_neg]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 0 at hi
    linarith
  · refine ⟨X.a i.val - 1,?_⟩
    rw [ite_eq_right (by rw [hi]; norm_num),neg_dotProduct,Int.cast_sub,Int.cast_one]
    change (X.a i.val : ℝ) + realMat X.Q i.val ⬝ᵥ v = 1 at hi
    linarith

theorem slack_step (X : UnitBox ι n) (v d : Fin n → ℝ) (i : ι) (a : ℝ) :
    X.slack (v + a • d) i = X.slack v i + a * (realMat X.Q *ᵥ d) i := by
  simp only [slack,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]

theorem zero_step (hd : realMat (X.tightMatrix v) *ᵥ d = 0)
    (i : ι) (hi : X.slack v i = 0 ∨ X.slack v i = 1) (a : ℝ) :
    X.slack (v + a • d) i = X.slack v i := by
  have h : realMat (X.tightMatrix v) ⟨i,hi⟩ ⬝ᵥ d = 0 := congrFun hd _
  rw [X.tight_sign] at h
  rw [X.slack_step, add_eq_left]
  apply mul_eq_zero_of_right
  split at h
  · exact h
  · rw [neg_dotProduct,neg_eq_zero] at h
    exact h

variable [Fintype ι]

theorem small_step (hf : X.Feasible v) (hd : realMat (X.tightMatrix v) *ᵥ d = 0) :
    ∀ᶠ a : ℝ in 𝓝 0, X.Feasible (v + a • d) := by
  have step (i : ι) : ∀ᶠ a : ℝ in 𝓝 0,
      0 ≤ X.slack (v + a • d) i ∧ X.slack (v + a • d) i ≤ 1 := by
    by_cases hi : X.slack v i = 0 ∨ X.slack v i = 1
    · exact Eventually.of_forall fun a ↦ by rw [zero_step hd i hi]; exact hf.1 i
    push Not at hi
    let f := fun a : ℝ ↦ X.slack v i + a * (realMat X.Q *ᵥ d) i
    have ht : Tendsto f (𝓝 0) (𝓝 (X.slack v i)) := by
      have h : Continuous f := by unfold f; fun_prop
      simpa [ContinuousAt,f] using h.continuousAt (x := 0)
    have h₀ := lt_of_le_of_ne (hf.1 i).1 (Ne.symm hi.1)
    have h₁ := lt_of_le_of_ne (hf.1 i).2 hi.2
    filter_upwards [ht (Ioo_mem_nhds h₀ h₁)] with a ha
    rw [slack_step]
    exact ⟨ha.1.le,ha.2.le⟩
  filter_upwards [Filter.eventually_all.mpr step] with a ha
  exact ⟨ha, fun i hi ↦ (zero_step hd i (.inl (hf.2 i hi)) a).trans (hf.2 i hi)⟩

theorem Vertex.full (hv : X.Vertex v) : Full (X.tightMatrix v) := by
  rw [Full,← mulVec_injective_iff]
  intro x y he
  have hd : realMat (X.tightMatrix v) *ᵥ (x - y) = 0 := by rw [mulVec_sub,he,sub_self]
  have hn : realMat (X.tightMatrix v) *ᵥ -(x - y) = 0 := by rw [mulVec_neg,hd,neg_zero]
  have he' : ∀ᶠ a : ℝ in 𝓝[>] 0,
      X.Feasible (v + a • (x - y)) ∧ X.Feasible (v + a • -(x - y)) :=
    ((small_step hv.1 hd).and (small_step hv.1 hn)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,⟨ha,hb⟩,ha'⟩ := (he'.and self_mem_nhdsWithin).exists
  rw [smul_neg,← sub_eq_add_neg] at hb
  exact sub_eq_zero.mp ((smul_eq_zero.mp (hv.2 _ ha hb)).resolve_left
    (show 0 < a from ha').ne')

theorem Vertex.basis_exists (hv : X.Vertex v) : ∃ b, (X.basis v b).det ≠ 0 :=
  full_iff.mp hv.full

end GroupOptimization.TrimodularIP.UnitBox
