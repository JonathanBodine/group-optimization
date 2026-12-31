import GeneralDeltaChallenges.WireContraction
import GeneralDeltaChallenges.GroundModel

/-!
# Splitting and small lifts for signed potential spaces

The regular summand is specified on an arbitrary subset of coordinates.
The other summand consists of all odd potential readings on a grounded
literal graph. The distance parameter counts the last step to ground.
In particular a unary at every vertex gives distance one.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

def Wired {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (q A : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (D : Wiring V N) (B : Finset (Fin N)),
    D.Represents T B ∧ D.Grounded A ∧ D.graph.Pack univ q

def Potential (q A : ℕ) : Family := fun N X ↦
  ∃ h : ℕ, ∃ T : Matrix (Fin h) (Fin N) ℤ, Cap.rowSpace T = X ∧ Wired T q A

def AnyRadius (q : ℕ) : Family := fun N X ↦ ∃ A, Potential q A N X

def PotentialRestriction : Prop := ∀ q A, RestrictClosed (Potential q A)

def PotentialShort : Prop :=
  ∀ {N h q A K : ℕ} {V : Type} [Fintype V] (D : Wiring V N)
    (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)),
    D.Represents T B → D.Grounded A → D.graph.Pack univ (q+1) → D.graph.Short univ K →
      ∃ S : Finset (Fin N), S.card ≤ K ∧ Wired (restrictCols (univ \ S) T) q A

def PotentialSheets : Prop := ∀ q A d, HasSheets (Potential (q+1) A) (Potential q A) d

def PotentialStep : Prop :=
  ∀ q A a d, 0 < d → ClassSplitting (AnyRadius (q+1)) a d →
    ClassLift (Potential q A) a d → ClassLift (Potential (q+1) A) a d

def PotentialRegular : Prop :=
  ∀ {N h A : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Wired T 0 A → Fits TUFamily T

def PotentialCopies : Prop := ∀ q, CopyClosed (AnyRadius q)

def PotentialPinning : Prop :=
  ∀ q c, ∃ A, Pinned (AnyRadius (q+1)) (Potential q A) c

def PotentialReduction : Prop :=
  PotentialRegular → PotentialCopies → PotentialPinning →
    ∀ q a d, 0 < d → ClassSplitting (AnyRadius q) a d ∧ ∀ A, ClassLift (Potential q A) a d

def PotentialSplitting : Prop :=
  ∀ q a d, 0 < d → ClassSplitting (AnyRadius q) a d

def PotentialLift : Prop :=
  ∀ q A a d, 0 < d → ClassLift (Potential q A) a d

end GroupOptimization.GeneralDeltaIP.Gain
