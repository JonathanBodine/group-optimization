import GeneralDeltaChallenges.GridRobust
import GeneralDeltaChallenges.Trace

/-! # Binary cut profiles for preserving linkage and a fixed minor exclusion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K X Y Z I : Type} [Field K]

def BoundarySplit : Prop :=
  ∀ {K X Y : Type} [Field K] [Fintype X] [Fintype Y] (U : Submodule K (X ⊕ Y → K))
    (t : ℕ), cutOrder U (Set.range Sum.inl) = t →
    ∃ (A : Trace.Side K X (Fin t)) (B : Trace.Side K Y (Fin t)), U = Trace.glue A B

def localized (A : Trace.Side K X Z) (P : Set X) : Submodule K (Z → K) :=
  (A.space ⊓ LinearMap.ker (restrictCoords K Pᶜ)).map A.trace

def interaction (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (P : Set X) (Q : Set Y) :=
  finrank K ↥(localized A P ⊓ localized B Q)

def BoundaryOrder : Prop :=
  ∀ {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (S : Set (X ⊕ Y)),
    let P := Sum.inl ⁻¹' S
    let Q := Sum.inr ⁻¹' S
    cutOrder (Trace.glue A B) S + interaction A B P Q + interaction A B Pᶜ Qᶜ =
      cutOrder A.privateSpace P + cutOrder B.privateSpace Q + Nat.card Z

def pinRead (U : Submodule K (X → K)) (P : Set X) (f : I → X) :=
  Replication.copies (U ⊓ LinearMap.ker (restrictCoords K P)) f

def ReadMinor : Prop :=
  ∀ {K X I : Type} [Field K] (U : Submodule K (X → K)) (V : Submodule K (I → K)),
    HasMinor U V ↔ ∃ (P : Set X) (f : I → X),
      Injective f ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = V

def outputs (A : Trace.Side K X Z) (P : Set X) (f : I → X) :
    Set ((I → K) × (Z → K)) :=
  {w | ∃ x ∈ A.space, (∀ i ∈ P, x i = 0) ∧ x ∘ f = w.1 ∧ A.trace x = w.2}

def minorData (I : Type) (A : Trace.Side K X Z) (H : Set I) :
    Set (Set ((H → K) × (Z → K))) :=
  {W | ∃ (P : Set X) (f : H → X), Injective f ∧ (∀ i, f i ∉ P) ∧ outputs A P f = W}

def cutData [Fintype Z] (A : Trace.Side K X Z) :
    Set (Set (Z → K) × Set (Z → K) × Fin (Nat.card Z + 1)) :=
  {d | ∃ P : Set X, ↑(localized A P) = d.1 ∧ ↑(localized A Pᶜ) = d.2.1 ∧
    cutOrder A.privateSpace P = d.2.2.val}

end GroupOptimization.GeneralDeltaIP.Grid
