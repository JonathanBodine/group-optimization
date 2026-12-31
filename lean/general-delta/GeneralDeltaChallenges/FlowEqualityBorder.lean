import GeneralDeltaChallenges.FlowEqualityMatch

/-! # Bordering an invertible skew matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {U V K : Type} [Field K] [Fintype V] {w : ℕ}

def border (T : Matrix V V K) (D : U → V → K) : U ⊕ V → U ⊕ V → K
  | .inl _, .inl _ => 0
  | .inl u, .inr y => -D u y
  | .inr x, .inl v => D v x
  | .inr x, .inr y => T x y

def BorderSchur : Prop :=
  ∀ {U V K : Type} [Field K] [CharZero K] [Fintype V] [DecidableEq V] (T : Matrix V V K)
    (D : U → V → K) (L : List V), Tᵀ = -T → IsUnit T.det → (∀ x, x ∈ L) →
    ∀ M : List U, pf (border T D) (M.map Sum.inl ++ L.map Sum.inr) =
      pf (fun u v ↦ D u ⬝ᵥ T⁻¹ *ᵥ D v) M * pf (fun x y ↦ T x y) L

def hole (τ : Terminals V w) (z : Port w) := mate (τ z)

def plugs (τ : Terminals V w) (u : Probe w K) : State V → K :=
  ∑ i, u.2 i • Pi.single (hole τ (u.1,i)) 1

def block (R : Matrix (Port w) (Port w) K) (x y : Probe w K) : K :=
  x.2 ⬝ᵥ R.submatrix (Prod.mk x.1) (Prod.mk y.1) *ᵥ y.2

end GroupOptimization.GeneralDeltaIP.Flow.Equality
