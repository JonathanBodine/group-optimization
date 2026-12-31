import GeneralDeltaChallenges.TrackFringe

/-! # Contraction to a simple graph outside a single ground cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {x : R → Mark D} {T : Set (Mark D)}

variable {F : Type} {l r' : F → W} {q : V → W} {S : Set V} {o : W}

def QuotientGraph (a z : E → V) (q : V → W) (l r : F → W) :=
  Distinct l r ∧
  (∀ i, ∃ e, (q (a e) = l i ∧ q (z e) = r i) ∨ (q (a e) = r i ∧ q (z e) = l i)) ∧
  ∀ e, q (a e) ≠ q (z e) →
    ∃ i, (q (a e) = l i ∧ q (z e) = r i) ∨ (q (a e) = r i ∧ q (z e) = l i)

def Simplify : Prop :=
  ∀ {E V W : Type} [Fintype E] (a z : E → V) (q : V → W),
    ∃ (F : Type) (_ : Fintype F) (l r : F → W), QuotientGraph a z q l r

def Shrink (q : V → W) (S : Set V) (o : W) :=
  Surjective q ∧ (∀ v, q v = o ↔ v ∈ S) ∧ Fixed q Sᶜ

def DropStar : Prop :=
  ∀ {E V F W J : Type} (a z : E → V) (q : V → W) (l r : F → W) (t : W → Option J),
    Surjective q → QuotientGraph a z q l r → Star a z (t ∘ q) → Star l r t

def DropGuard : Prop :=
  ∀ {E V F W : Type} (a z : E → V) (q : V → W) (l r : F → W) (X S : Set V) (o : W)
    (h : ℕ), Shrink q S o → QuotientGraph a z q l r → Disjoint X S →
    Guard a z X S h → Mobile l r (q '' X) h

end GroupOptimization.GeneralDeltaIP.Tracks
