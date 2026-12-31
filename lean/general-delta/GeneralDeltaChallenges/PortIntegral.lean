import GeneralDeltaChallenges.PortSubstitute
import GeneralDeltaChallenges.PortTriangle

/-! # Substitution data for zero, one or two independent port rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}
abbrev rat (T : Matrix (Fin p) E ℤ) := T.map (Int.castRingHom ℚ)

def inject (a b : E → ℤ) (u v : Fin t → ℚ) : Matrix (Fin t) E ℚ :=
  Matrix.of fun i j ↦ u i * (a j : ℚ) + v i * (b j : ℚ)

inductive Given (T : Matrix (Fin p) E ℤ) : (E → ℤ) → (E → ℤ) → (Fin t → ℚ) → (Fin t → ℚ) → Prop
  | none (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (rat T).row) :
    Given T 0 0 0 0
  | edge (a : E → ℤ) (u : Fin t → ℚ) (tu : (PortSign.append T a).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (PortSign.append T a)).row) :
    Given T a 0 u 0
  | pair (a b : E → ℤ) (u v : Fin t → ℚ) (tu : (layout T a b).IsTotallyUnimodular)
      (full : LinearIndependent ℚ (rat (twin T a b)).row) :
    Given T a b u v

def Integral : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} {T : Matrix (Fin p) E ℤ} {a b : E → ℤ}
    {u v : Fin t → ℚ}, Given T a b u v → linked (dual (Cap.rowSpace T)) →
    Channels (rat T) (inject a b u v) u v (observe a) (observe b)

end GroupOptimization.GeneralDeltaIP.PortMinor
