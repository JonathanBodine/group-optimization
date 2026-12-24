import TrimodularIP.Linkage.RayExtension

/-! # Cone fiber and minimizing-face specializations of the slice description -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ}
  {x y z d e : Fin n → ℝ} {V : Submodule ℝ (Fin n → ℝ)}
  {S : Finset τ} {L : τ → Set (Fin n → ℝ)}

variable {I J : Finset ι} {c : Form n}

omit [Fintype ι] in
theorem slice_on_fiber (hz : z ∈ fiber D I J) :
    Slice D (kernel D I) z y ↔ y ∈ fiber D I J := by
  refine ⟨fun hy ↦ ⟨hy.2,fun i hi ↦ ?_⟩,fun hy ↦ ⟨mem_kernel.mpr fun i hi ↦ ?_,hy.1⟩⟩
  · have he := mem_kernel.mp hy.1 i hi
    rwa [mulVec_sub,Pi.sub_apply,hz.2 i hi,sub_eq_zero] at he
  rw [mulVec_sub,Pi.sub_apply,hz.2 i hi,hy.2 i hi,sub_self]

omit [Fintype ι] in
theorem slice_on_level (hz : z ∈ fiber D I J) :
    Slice D (kernel D I ⊓ LinearMap.ker c) z y ↔ y ∈ fiber D I J ∧ c y = c z := by
  rw [← slice_on_fiber hz]
  simp only [Slice,Submodule.mem_inf,LinearMap.mem_ker,map_sub,sub_eq_zero]
  tauto

omit [Fintype ι] in
theorem recedes_on_level :
    Recedes D (kernel D I ⊓ LinearMap.ker c) e ↔ e ∈ fiber D I ∅ ∧ c e = 0 := by
  have h : e ∈ kernel D I ↔ ∀ i ∈ I, (realMat D *ᵥ e) i = bit ∅ i := by
    simp [mem_kernel,bit]
  simp only [Recedes,Submodule.mem_inf,h,LinearMap.mem_ker,fiber,Set.mem_ofPred_eq]
  tauto

omit [Fintype ι] in
theorem HullSum.of_level (hz : z ∈ fiber D I J)
    (h : ∀ y, y ∈ fiber D I J ∧ c y = c z ↔
      ∃ v, (v ∈ fiber D I ∅ ∧ c v = 0) ∧ ∃ u : τ → Fin n → ℝ,
        (∀ j ∈ S, u j ∈ convexHull ℝ (L j)) ∧ y = v + ∑ j ∈ S, u j) :
    HullSum D (kernel D I ⊓ LinearMap.ker c) z S L := by
  intro y
  simp only [slice_on_level hz,recedes_on_level]
  exact h y

theorem HullSum.of_noMulti (hz : z ∈ fiber D I J)
    (h : LocalData D F γ I) (hj : J ⊆ I) (hn : NoMulti D I J) :
    HullSum D (kernel D I) z J (Lifts D I) := by
  have he (v) : Recedes D (kernel D I) v ↔ v ∈ fiber D I ∅ := by
    simpa using (recedes_on_level (D := D) (I := I) (e := v) (c := 0))
  intro y
  rw [slice_on_fiber hz,minkowski h hj hn]
  simp only [he,eq_comm (a := y)]


end GroupOptimization.TrimodularIP.Linkage
