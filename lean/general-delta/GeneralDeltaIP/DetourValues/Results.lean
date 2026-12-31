import GeneralDeltaIP.DetourValues.Chart
import GeneralDeltaIP.Display.Ratios
import GeneralDeltaIP.Saturation.Chart
import GeneralDeltaIP.Cap.Descent

/-! # Bounded observations in a two-dimensional section -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Binary Cap Matrix Module Saturation
open scoped Classical

namespace Observations

def terms (d : ℕ) : Set ℚ := {x | x = 0 ∨ |x| ∈ Display.ratio d}

theorem finite (d : ℕ) : (terms d).Finite := by
  have h := Display.ratio_finite d
  refine ((h.union (h.image (fun x ↦ -x))).insert 0).subset ?_
  rintro x (rfl|hx)
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  rcases le_total 0 x with pos|neg
  · exact .inl (abs_of_nonneg pos ▸ hx)
  exact .inr ⟨|x|,hx,by simp [abs_of_nonpos neg]⟩

/-- Complete a one-entry minor using the other identity columns. -/
theorem entry {E : Type} [Fintype E] {n d : ℕ} {J : Fin n → E} {A : Matrix (Fin n) E ℚ}
    (one : A.submatrix id J = 1) (cap : rho (Display.space A) ≤ d)
    (i : Fin n) (j : E) : A i j ∈ terms d := by
  by_cases zero : A i j = 0
  · exact .inl zero
  obtain ⟨I,eq⟩ := exists_full_minor_eq_of_identity one (fun _ : Fin 1 ↦ i)
    (fun _ ↦ j) (Function.injective_of_subsingleton _)
  rw [Matrix.det_fin_one] at eq
  have unit : 1 ∈ Schur.magnitudes A := ⟨one_ne_zero,J,by rw [one,det_one,abs_one]⟩
  exact .inr (Display.magnitudes_subset_ratio unit (rho_le_iff.mp cap)
    ⟨abs_ne_zero.mpr zero,I,congrArg abs eq⟩)

theorem scaled {d : ℕ} {c x : ℚ} (hc : small c) (hx : x ∈ terms d) :
    c * x ∈ terms d := by
  rcases hc with rfl|rfl|rfl
  · exact .inl (zero_mul _)
  · rwa [one_mul]
  simp only [terms,Set.mem_ofPred_eq,neg_mul,one_mul,neg_eq_zero,abs_neg]
  exact hx

theorem two_terms {d n : ℕ} (hn : n ≤ 2) (x : Fin n → ℚ) (hx : ∀ i, x i ∈ terms d) :
    (∑ i, x i) ∈ Set.image2 (· + ·) (terms d) (terms d) := by
  have zero : 0 ∈ terms d := .inl rfl
  interval_cases n
  · exact ⟨0,zero,0,zero,by simp⟩
  · exact ⟨x 0,hx 0,0,zero,by simp⟩
  exact ⟨x 0,hx 0,x 1,hx 1,(Fin.sum_univ_two x).symm⟩

end Observations

open Observations

theorem values : Values := by
  intro d
  refine ⟨_,(finite d).image2 (· + ·) (finite d),?_⟩
  intro E _ L P cap dim sep x hx obs j
  obtain ⟨n,J,A,count,sub,one,eq,recover⟩ := chart L P sep
  rw [← eq] at cap
  have sum : x j = ∑ i, x (J i) * A i j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row] using congrFun (recover x hx) j
  rw [sum]
  exact two_terms (count.trans dim) _ fun i ↦ scaled (obs _ (sub i)) (entry one cap i j)

/-- Pinned coordinates contribute only zero. On the complement the cap
cannot increase, and the surviving observations still separate the section. -/
theorem pinValues : PinValues := by
  intro d
  obtain ⟨A,fin,vals⟩ := values d
  refine ⟨insert 0 A,fin.insert _,?_⟩
  intro E _ L P S cap dim sep x hx obs j
  by_cases hit : j ∈ S
  · exact .inl (congrFun (LinearMap.mem_ker.mp hx.2) ⟨j,hit⟩)
  have rank : finrank ℚ (sectionSpace L Sᶜ) ≤ 2 := by
    rw [finrank_sectionSpace_eq_finrank_inf_ker,compl_compl]
    exact dim
  let Q := (Subtype.val : ↥(Sᶜ) → E) ⁻¹' P
  have separate (y) (hy : y ∈ sectionSpace L Sᶜ) (off : ∀ i ∈ Q, y i = 0) : y = 0 := by
    obtain ⟨z,hz,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [compl_compl] at zero
    have vanish : z = 0 := by
      apply sep _ hz
      intro i hi
      by_cases inside : i ∈ S
      · exact congrFun zero ⟨i,inside⟩
      exact off ⟨i,inside⟩ hi
    rw [vanish,map_zero]
  have mem : restrictCoords ℚ Sᶜ x ∈ sectionSpace L Sᶜ :=
    mem_sectionSpace.mpr ⟨x,hx.1,by rw [compl_compl]; exact LinearMap.mem_ker.mp hx.2,rfl⟩
  exact .inr (vals _ Q ((rho_section_le L Sᶜ).trans cap) rank separate _ mem
    (fun i hi ↦ obs i hi) ⟨j,hit⟩)

end GroupOptimization.GeneralDeltaIP.Detour
