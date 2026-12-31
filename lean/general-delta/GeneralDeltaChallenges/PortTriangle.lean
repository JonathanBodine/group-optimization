import GeneralDeltaChallenges.PortTU
import GeneralDeltaChallenges.PortRigidity

/-! # Two readings and the three columns of a triangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

variable {r : ℕ}
def twin (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) := append (append T b) a

def portColumns (r : ℕ) : Matrix (Fin (r+2)) (Fin 3) ℤ :=
  Matrix.of (Fin.cons ![1,0,1] (Fin.cons ![0,1,1] (fun _ : Fin r ↦ 0)))

def layout (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) :=
  (twin T a b).fromCols (portColumns r)

def ReadTriangle : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ),
    (layout T a b).IsTotallyUnimodular →
    triangle (dual (Cap.rowSpace T)) (observe a) (observe b)

def ReadPair : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ),
    dual (Cap.rowSpace (twin T a b)) = silent (dual (Cap.rowSpace T)) (observe a) (observe b)

end GroupOptimization.GeneralDeltaIP.PortSign
