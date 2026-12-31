import GeneralDeltaChallenges.Potential
import GeneralDeltaIP.ThinTransport.Results
import GeneralDeltaIP.Replication.Spectrum

/-! # The potential description depends only on the equation space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {q k : ℕ}

theorem Wiring.Represents.change {U : Matrix (Fin k) (Fin N) ℤ}
    (rep : D.Represents T B) (eq : rowSpace T = rowSpace U) : D.Represents U B := by
  have same : rowSpace (restrictCols B T) = rowSpace (restrictCols B U) := by
    have f (s : ℕ) (R : Matrix (Fin s) (Fin N) ℤ) : rowSpace (restrictCols B R) =
        Replication.copies (rowSpace R) (B.orderEmbOfFin rfl) := Replication.span_read _ _
    rw [f,f,eq]
  have ker (x : Fin N → ℝ) : realMatrix U *ᵥ x = 0 ↔ realMatrix T *ᵥ x = 0 :=
    ⟨real_kernel_mono eq.le,real_kernel_mono eq.ge⟩
  refine ⟨rep.1,by rw [Fits, ← same]; exact rep.2.1,fun x ↦ ?_⟩
  simp only [ker]
  exact rep.2.2 x

theorem Wired.fit (h : Wired T q A) : Fits (Potential q A) T := ⟨_,T,rfl,h⟩

theorem Wired.any (h : Wired T q A) : Fits (AnyRadius q) T := ⟨A,h.fit⟩

theorem wired_of_fit (fit : Fits (Potential q A) T) : Wired T q A := by
  obtain ⟨_,U,eq,V,t,D,B,rep,gr,pack⟩ := fit
  exact ⟨V,t,D,B,rep.change eq,gr,pack⟩

theorem wired_of_any (fit : Fits (AnyRadius q) T) : ∃ A, Wired T q A := by
  obtain ⟨A,h⟩ := fit
  exact ⟨A,wired_of_fit h⟩

end GroupOptimization.GeneralDeltaIP.Gain
