import GeneralDeltaChallenges.TrackPull

/-! # Switching sites or internal vertices without moving their neighbors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {D : E → ℕ}

def Touch (a z : E → V) (D : E → ℕ) (e : E) (x : Nodes V D) :=
  x = Sum.inl (a e) ∨ x = Sum.inl (z e) ∨ ∃ j : Fin (D e), x = Sum.inr ⟨e,j⟩

def Isolated (a z : E → V) (D : E → ℕ) (x : R → Nodes V D) :=
  (∀ e, a e ≠ z e) ∧ ∀ e i j, Touch a z D e (x i) → Touch a z D e (x j) → i = j

def MatchEnds (a z : E → V) (D : E → ℕ) (x : R → Nodes V D)
    (q : (R → Bool) → V → W) (l : R → Bool → W) :=
  (∀ b v, Sum.inl v ∉ Set.range x → q b v = q (fun _ ↦ false) v) ∧
  (∀ b i v, x i = Sum.inl v → q b v = l i (b i)) ∧
  ∀ b i e (j : Fin (D e)), x i = Sum.inr ⟨e,j⟩ →
    (q b (a e) = l i false ∧ q b (z e) = l i true) ∨
    (q b (a e) = l i true ∧ q b (z e) = l i false)

def PathChoices : Prop :=
  ∀ {E V W R : Type} (a z : E → V) (D : E → ℕ) (x : R → Nodes V D)
    (q : (R → Bool) → V → W) (l : R → Bool → W),
    Isolated a z D x → MatchEnds a z D x q l →
    ∃ c : (R → Bool) → (e : E) → Fin (D e + 1),
      (∀ b v, v ∉ Set.range x → q b (pull a z D (c b) v) =
        q (fun _ ↦ false) (pull a z D (c (fun _ ↦ false)) v)) ∧
      ∀ b i, q b (pull a z D (c b) (x i)) = l i (b i)

end GroupOptimization.GeneralDeltaIP.Tracks
