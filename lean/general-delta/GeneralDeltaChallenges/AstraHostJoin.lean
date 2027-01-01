import GeneralDeltaChallenges.AstraHostBoard

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Contiguous column and row blocks -/
variable {p n q : ℕ} {R : Type}

def cjoin (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin p) (Fin (n+q)) R := fun i ↦ Fin.append (A i) (B i)

def rjoin (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin q) (Fin p) R) :
    Matrix (Fin (n+q)) (Fin p) R := Fin.append A B

def grid {r : ℕ} (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin n) (Fin r) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin r) R) :=
  rjoin (cjoin A B) (cjoin C D)

def pad {n : ℕ} (q : ℕ) (x : Fin n → ℚ) := Fin.append x (0 : Fin q → ℚ)

end GroupOptimization.GeneralDeltaIP.Astra.Host
