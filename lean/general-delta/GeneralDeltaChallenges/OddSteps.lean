import GeneralDeltaChallenges.OddPivot

/-! # Deterministic pivot search and its fixed value table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {r n D : ℕ} {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    {i : Fin r} {j : Fin n}

def values (D : ℕ) : Finset ℚ :=
  ((Icc (-(D : ℤ)) D) ×ˢ range (D+1)).image (fun t ↦ (t.1 : ℚ) / t.2)

def options (A : Matrix (Fin r) (Fin n) ℚ) (i : Fin r) : Finset (Fin n) :=
  {j | bad (A i j)}

def rows (A : Matrix (Fin r) (Fin n) ℚ) : Finset (Fin r) :=
  {i | (options A i).Nonempty}

def advance (A : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n) (i : Fin r) :=
  if i ∈ StarCode.step ∅ (rows A) then ForestCode.prefer (I i) (options A i) else I i

def search (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) : ℕ → Fin r → Fin n
  | 0 => I
  | t+1 => let J := search H I t; advance (chart H J) J

def Values : Prop :=
  ∀ {r n D : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
    rho (Cap.rowSpace H) ≤ D → ∀ i j, chart H I i j ∈ values D

def Progress : Prop :=
  ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
    ∀ t, let J := search H I t
    valid H J ∧ (ready (chart H J) ∨ cost H J + t ≤ cost H I ∧ 0 < cost H J)

def Search : Prop :=
  ∀ {r n D : ℕ} (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n), valid H I →
    rho (Cap.rowSpace H) ≤ D →
    let J := search H I (Nat.log 2 D)
    valid H J ∧ ready (chart H J)

end GroupOptimization.GeneralDeltaIP.OddPivot
