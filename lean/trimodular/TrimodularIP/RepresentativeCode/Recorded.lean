import TrimodularIP.RepresentativeCode.Signs
import TrimodularIP.Representatives.RankSwitch

/-! # Constructing and solving the sign equations of a finite list -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


theorem twoTerms (hex : ∃ σ, SignedSolution M σ) (hm : ∀ i, ∑ j, |M i j| ≤ 2) :
    TwoTerms M := by
  obtain ⟨σ,hs,he⟩ := hex
  intro i
  by_cases h0 : ∀ j, M i j = 0
  · exact .inl h0
  push Not at h0
  obtain ⟨a,ha⟩ := h0
  have ex : ∃ b, a ≠ b ∧ M i b ≠ 0 := by
    by_contra! hn
    have hh := congrFun he i
    change ∑ j, M i j * σ j = 0 at hh
    rw [sum_eq_single_of_mem a (mem_univ _) (fun j _ h ↦ by rw [hn _ h.symm,zero_mul])] at hh
    exact (mul_ne_zero ha (hs a).ne) hh
  obtain ⟨b,hab,hb⟩ := ex
  have hs (T : Finset (Fin n)) : ∑ j ∈ T, |M i j| ≤ 2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)) (hm i)
  have hh := hs {a,b}
  rw [sum_pair hab] at hh
  have h₁ := abs_pos.mpr ha
  have h₂ := abs_pos.mpr hb
  have h₃ := abs_le.mp (show |M i a| ≤ 1 by omega)
  have h₄ := abs_le.mp (show |M i b| ≤ 1 by omega)
  refine .inr ⟨a,b,hab,by unfold IsSign;omega,by unfold IsSign;omega,fun j hj hj' ↦ ?_⟩
  have hle := hs {j,a,b}
  simp [hj,hj',hab] at hle
  exact abs_eq_zero.mp (by have := abs_nonneg (M i j);omega)

variable {V : Submodule ℝ (Fin n → ℝ)} {F : Mat ℤ n n} {Q : Mat ℤ m n}
    {g : Fin n → ℤ} {c : (Fin n → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}

def readings (F : Mat ℤ n n) (Q : Mat ℤ m n) : Mat ℤ m n := Q * Fᵀ

theorem readings_apply (F : Mat ℤ n n) (Q : Mat ℤ m n) (i : Fin m) (j : Fin n) :
    readings F Q i j = F j ⬝ᵥ Q i := by
  rw [dotProduct_comm]
  rfl

def Recorded (V : Submodule ℝ (Fin n → ℝ)) (p : ℕ) (g : Fin n → ℤ)
    (c : (Fin n → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (Q : Mat ℤ m n) :=
  ∀ i, Q i = 0 ∨ Cheap V c δ (Q i) ∧ (p = 3 → g ⬝ᵥ Q i = 0)

theorem recorded_system (hv : Sites.UnitSpace V) (hw : Working V p g)
    (hc : ExchangeControl V F p g) (hpr : Prices V p g c δ β) (hQ : Recorded V p g c δ Q) :
    (∃ σ, SignedSolution (readings F Q) σ) ∧ TwoTerms (readings F Q) := by
  obtain ⟨σ,hs,he⟩ := hc.cancel hv hw hpr
  have ex : ∃ σ, SignedSolution (readings F Q) σ := by
    refine ⟨σ,hs,?_⟩
    ext i
    change ∑ j, readings F Q i j * σ j = 0
    rw [sum_congr rfl (fun j _ ↦ by rw [readings_apply,mul_comm])]
    rcases hQ i with e|⟨h,hz⟩
    · simp [e]
    exact he _ h hz
  refine ⟨ex,twoTerms ex fun i ↦ ?_⟩
  simp only [readings_apply]
  rcases hQ i with e|⟨h,_⟩
  · simp [e]
  exact hc.neutral_bound h.circuit (hpr.neutral h)

theorem readingsCode {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {F : ∀ u, Mat ℤ (n u) (n u)} {Q : ∀ u, Mat ℤ (m u) (n u)}
    (hF : SP E (fun u ↦ .integerMatrix (F u))) (hQ : SP E (fun u ↦ .integerMatrix (Q u))) :
    SP E (fun u ↦ .integerMatrix (readings (F u) (Q u))) := by
  have hf : SP E (fun u ↦ .mat (overQ (F u))) := hF
  have hq : SP E (fun u ↦ .mat (overQ (Q u))) := hQ
  refine (hq.matrixMul (hf.transposed hF.len) hF.len).congr fun u ↦ congrArg Value.mat ?_
  ext i j
  simp [readings,overQ,Matrix.mul_apply]

end GroupOptimization.TrimodularIP.RepresentativeCode
