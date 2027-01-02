import TrimodularIP.RepresentativeCode.Recorded
import TrimodularIP.RepresentativeCode.PropagationSolve
import TrimodularIP.Program

/-! # Polynomial arithmetic and integral machine interfaces for Lemma 4.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


variable {Ω : Type*} {E : Env Ω} {m n p : Ω → ℕ}
    {F : ∀ u, Mat ℤ (n u) (n u)} {Q : ∀ u, Mat ℤ (m u) (n u)}
    {V : ∀ u, Submodule ℝ (Fin (n u) → ℝ)} {g : ∀ u, Fin (n u) → ℤ}
    {c : ∀ u, (Fin (n u) → ℝ) →ₗ[ℝ] ℝ} {δ β : Ω → ℝ}

theorem compute_signs (hM : SP E (fun u ↦ .integerMatrix (F u)))
    (hQ : SP E (fun u ↦ .integerMatrix (Q u)))
    (hv : ∀ u, Sites.UnitSpace (V u)) (hw : ∀ u, Working (V u) (p u) (g u))
    (hc : ∀ u, ExchangeControl (V u) (F u) (p u) (g u))
    (hpr : ∀ u, Prices (V u) (p u) (g u) (c u) (δ u) (β u))
    (hr : ∀ u, Recorded (V u) (p u) (g u) (c u) (δ u) (Q u)) :
    ∃ σ : ∀ u, Fin (n u) → ℤ, SP E (fun u ↦ .integerVector (σ u)) ∧
      ∀ u, SignedSolution (readings (F u) (Q u)) (σ u) := by
  have hs (u) := recorded_system (hv u) (hw u) (hc u) (hpr u) (hr u)
  exact ⟨_,Propagation.code (readingsCode hM hQ) hM.len,
    fun u ↦ Propagation.solve (hs u).1 (hs u).2⟩

theorem signsAct (u : Act E (fun _ ↦ Seed.seed true))
    (hM : Act E (fun u ↦ .integerMatrix (F u))) (hQ : Act E (fun u ↦ .integerMatrix (Q u)))
    (hv : ∀ u, Sites.UnitSpace (V u)) (hw : ∀ u, Working (V u) (p u) (g u))
    (hc : ∀ u, ExchangeControl (V u) (F u) (p u) (g u))
    (hpr : ∀ u, Prices (V u) (p u) (g u) (c u) (δ u) (β u))
    (hr : ∀ u, Recorded (V u) (p u) (g u) (c u) (δ u) (Q u)) :
    ∃ σ : ∀ u, Fin (n u) → ℤ, Act E (fun u ↦ .integerVector (σ u)) ∧
      ∀ u, SignedSolution (readings (F u) (Q u)) (σ u) := by
  have hs (i) := recorded_system (hv i) (hw i) (hc i) (hpr i) (hr i)
  refine ⟨_,?_,fun i ↦ Propagation.solve (hs i).1 (hs i).2⟩
  apply Program.mapAct u (hM.pair hQ)
  intro D h
  exact Propagation.code (readingsCode (F := F) (Q := Q) h.fst h.snd) h.fst.len

end GroupOptimization.TrimodularIP.RepresentativeCode
