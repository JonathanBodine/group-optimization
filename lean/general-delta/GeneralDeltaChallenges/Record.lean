import GeneralDeltaChallenges.Panel

/-! # Bounded public records of a private panel

Each nonzero coordinate left by eliminating a private basis occurs in
absolute value as a full minor of the joined display. This bounds the
set of possible records independently of the private rank or label set
in the finite replacement argument of c9bda9ed600fb6d0.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

variable {X : Type} {t : ℕ}

def Bounded (P : Panel X t) (D : ℕ) : Prop :=
  Schur.unitFull P.A ∧ ∀ S ∈ Schur.records P.A P.B, ∀ v ∈ S, ∀ i,
    v i ≠ 0 → |v i| ∈ Display.ratio D

def RecordBound : Prop :=
  (∀ {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} (P : Panel X t) (Q : Panel Y t)
    {D : ℕ}, Q.Exterior → Cap.AtMost (Display.space P.A) 1 →
    Cap.AtMost (P.join Q) D → P.Bounded D) ∧
  (∀ D t : ℕ, {R : Set (Set (Fin t → ℚ)) |
    ∃ (X : Type) (P : Panel X t), P.Bounded D ∧ Schur.records P.A P.B = R}.Finite)

end GroupOptimization.GeneralDeltaIP.Panel
