import GeneralDeltaIP.PortDetection.Results
import GeneralDeltaIP.PortSplice.Results

/-! # Varying one side of a normalized crossing circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

omit [Fintype ι] in
theorem atom.scale {x : ι → ℚ} (hx : atom K x) {a : ℚ} (ha : a ≠ 0) :
    atom K (a • x) := by
  refine ⟨K.smul_mem a hx.1,smul_ne_zero ha hx.2.1,?_⟩
  intro z hz sub
  obtain ⟨b,rfl⟩ := hx.2.2 z hz fun i hi h ↦ (sub hi) (by simp [show x i = 0 from h])
  exact ⟨b/a,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩

def clip (S : Set ι) : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun := S.indicator
  map_add' _ _ := Set.indicator_add' _ _ _
  map_smul' a x := by ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem vary {x : ι → ℚ} (lk : linked K) (sub : H < K)
    (dim : finrank ℚ K = finrank ℚ H + 1) (ax : atom K x) (nx : x ∉ H)
    (bad : ¬ ∀ z ∈ H, X.indicator z ∈ R) :
    ∃ y, atom K y ∧ y - x ∈ H ∧ X.indicator (y-x) ∉ R := by
  by_contra! ok
  let A := H ⊓ R.comap (clip X)
  have cover : K ≤ A ⊔ Submodule.span ℚ {x} := by
    apply detection lk sub
    intro y ay ny
    obtain ⟨a,ha⟩ := normalize sub.le dim ax.1 nx ay.1
    have nz : a ≠ 0 := by rintro rfl; exact ny (by simpa using ha)
    have mem : a⁻¹ • y - x ∈ H := by
      simpa [smul_sub,inv_smul_smul₀ nz] using H.smul_mem a⁻¹ ha
    have c : a⁻¹ • y - x ∈ A := ⟨mem,ok _ (ay.scale (inv_ne_zero nz)) mem⟩
    have d : y - a • x ∈ A := by
      simpa [smul_sub,smul_inv_smul₀ nz] using A.smul_mem a c
    exact Submodule.mem_sup.mpr ⟨_,d,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      sub_add_cancel _ _⟩
  apply bad
  intro z hz
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp (cover (sub.le hz))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have m : c • x ∈ H := by rw [eq_sub_of_add_eq' e]; exact H.sub_mem hz hu.1
  have zero : c = 0 := by
    by_contra ne
    exact nx (by simpa [inv_smul_smul₀ ne] using H.smul_mem c⁻¹ m)
  rw [zero,zero_smul,add_zero] at e
  subst z
  exact hu.2

end GroupOptimization.GeneralDeltaIP.PortSign
