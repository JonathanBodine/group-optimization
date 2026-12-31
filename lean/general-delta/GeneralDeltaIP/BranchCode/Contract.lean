import GeneralDeltaChallenges.Panels
import GeneralDeltaIP.FiberCode.Branch

/-! # Independent interfaces inside the enumeration of branch equations -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP

/-- Clipping makes the branch legal even if it has no feasible word. -/
def Reads (D : Panel) (M : ℕ) (v : Fin D.j → ℤ) (f : Fin D.J.h → ℤ) (t : Fin D.J.r → ℤ) :
    Prop :=
  (∀ a, |t a| ≤ ((D.J.n * M : ℕ) : ℤ)) ∧
    ∀ x : Fin D.J.n → ℤ, D.H *ᵥ x = D.b → D.P *ᵥ x = v →
      (∀ i, x i = 0 ∨ x i = 1) → D.J.T *ᵥ x = f ∧ D.J.W *ᵥ x = t

/-- The candidate tag indicates whether this position offers a word. -/
def Candidate {n : ℕ} (v : Value) : Prop :=
  v = noResult ∨ ∃ x : Fin n → ℤ, v = withResult (.integerVector x)

def Best {n l : ℕ} (c : Fin n → ℤ) (v : Fin l → Value) (out : Value) : Prop :=
  (out = noResult ∧ ∀ i, v i = noResult) ∨
  ∃ (x : Fin n → ℤ) (i : Fin l), out = withResult (.integerVector x) ∧ v i = out ∧
    ∀ (j : Fin l) (y : Fin n → ℤ), v j = withResult (.integerVector y) → c ⬝ᵥ x ≤ c ⬝ᵥ y

end GroupOptimization.GeneralDeltaIP.Gain.Panel
