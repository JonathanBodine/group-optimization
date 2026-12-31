import GeneralDeltaChallenges.GridLinks

/-! # Critical exterior labels and the two crossing partitions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K E : Type} [Field K]

def survives (e : E) : Set E := {e}ᶜ

def residual (T : Set E) (e : E) : Set ↥(survives e) := Subtype.val ⁻¹' T

def Essential (U : Submodule K (E → K)) (T : Set E) (e : E) : Prop :=
  ¬ FullyLinked (project U (survives e)) (residual T e) ∧
  ¬ FullyLinked (sectionSpace U (survives e)) (residual T e)

structure TwoSides (U : Submodule K (E → K)) (T : Set E) (s : ℕ) (e : E)
    (P Q : Set E) (d : ℕ) : Prop where
  sep : Disjoint P Q
  union : P ∪ Q = survives e
  size : ∀ A ∈ ({P,Q} : Set (Set E)), Nat.card ↥(T ∩ A) = s
  order : ∀ A ∈ ({P,Q} : Set (Set E)), cutOrder U A = s
  gain : ∀ A ∈ ({P,Q} : Set (Set E)),
    finrank K (project U (insert e A)) = finrank K (project U A) + d

def Interlaced (T P Q R H : Set E) : Prop :=
  ∀ A ∈ ({P,Q} : Set (Set E)), ∀ B ∈ ({R,H} : Set (Set E)), (T ∩ A ∩ B).Nonempty

def BothCuts : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E) (s : ℕ)
    (e : E), Nat.card T = 2*s → FullyLinked U T → e ∉ T → Essential U T e →
      ∃ P Q R H, TwoSides U T s e P Q 1 ∧ TwoSides U T s e R H 0

def CrossCorners : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E) (s : ℕ)
    (e : E) (P Q R H : Set E), Nat.card T = 2*s → FullyLinked U T → e ∉ T →
    TwoSides U T s e P Q 1 → TwoSides U T s e R H 0 → Interlaced T P Q R H

def Crossing : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (T : Set E) (s : ℕ),
    Nat.card T = 2*s → Critical U T → ∀ e ∉ T, Essential U T e ∧
      ∃ P Q R H, TwoSides U T s e P Q 1 ∧ TwoSides U T s e R H 0 ∧ Interlaced T P Q R H

end GroupOptimization.GeneralDeltaIP.Grid
