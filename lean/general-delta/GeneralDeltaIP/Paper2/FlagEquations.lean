import GeneralDeltaIP.Paper2.FlagExtension

/-! # Surjective short equations on the larger lattice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open Binary

variable {W : Matrix (Fin r) (Fin n) ℤ}

theorem cast_vec (W : Matrix (Fin r) (Fin n) ℤ) (z : Fin n → ℤ) :
    overQ W *ᵥ intVec ℚ z = intVec ℚ (W *ᵥ z) := by
  ext; simp [overQ,intVec,mulVec,dotProduct]

theorem equations (sub : X ≤ Y) (a : Extends (dual Y) (dual X) W) : Equations X Y W := by
  let b := finBasis ℤ (integralPoints (dual Y))
  obtain ⟨B,hb,hw⟩ := a.2.2 b
  have ann {y : Fin n → ℚ} : y ∈ X ↔ ∀ i, intVec ℚ (B i).val ⬝ᵥ y = 0 :=
    (show y ∈ X ↔ y ∈ dual (dual X) by rw [dual_dual]).trans (dot_basis B y)
  have annY {y : Fin n → ℚ} : y ∈ Y ↔ ∀ i, intVec ℚ (b i).val ⬝ᵥ y = 0 :=
    (show y ∈ Y ↔ y ∈ dual (dual Y) by rw [dual_dual]).trans (dot_basis b y)
  have ker (y) (hy : y ∈ Y) : y ∈ X ↔ overQ W *ᵥ y = 0 := by
    constructor
    · intro hx
      ext i
      have h := ann.mp hx (.inr i)
      rw [hw] at h
      exact h
    · intro he
      apply ann.mpr
      rintro (i|j)
      · rw [hb]; exact annY.mp hy i
      · rw [hw]; exact congrFun he j
  have onto (v : Fin r → ℤ) : ∃ y ∈ integralPoints Y, W *ᵥ y = v := by
    obtain ⟨z,h⟩ := prescribe B (Sum.elim (fun _ ↦ 0) v)
    refine ⟨z,annY.mpr ?_,?_⟩
    · intro i
      have e : (b i).val ⬝ᵥ z = 0 := (hb i) ▸ h (.inl i)
      change intVec ℚ (b i).val ⬝ᵥ intVec ℚ z = 0
      simpa [intVec,dotProduct] using congrArg (Int.cast : ℤ → ℚ) e
    · ext i
      have e := h (.inr i)
      rw [hw] at e
      exact e
  refine ⟨by simpa only [rho_dual] using a.1,ker,onto,?_⟩
  intro x u S hy _
  constructor
  · rintro ⟨z,hz,w,he⟩
    exact ⟨W *ᵥ w, by rw [he,mulVec_add,(ker z (sub hz)).mp hz,zero_add,mulVec_smul,cast_vec]⟩
  · rintro ⟨v,hv⟩
    obtain ⟨y,hY,wy⟩ := onto v
    refine ⟨x-u-(S : ℚ) • intVec ℚ y,?_,y,by abel⟩
    apply (ker (x-u-(S : ℚ) • intVec ℚ y) (Y.sub_mem hy (Y.smul_mem _ (mem_integralPoints.mp hY)))).mpr
    rw [mulVec_sub,hv,mulVec_smul,cast_vec,wy,sub_self]

theorem dual_difference (_h : X ≤ Y) :
    finrank ℚ (dual X) - finrank ℚ (dual Y) = finrank ℚ Y - finrank ℚ X := by
  have := finrank_add_finrank_dual X
  have := finrank_add_finrank_dual Y
  omega

theorem surjection : Surjection := by
  intro n X Y sub
  obtain ⟨W,h⟩ := extension (dual Y) (dual X) (dual_antitone sub)
  rw [← dual_difference sub]
  exact ⟨W,equations sub h⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
