import GeneralDeltaChallenges.TrackPaint

/-! # Lifting a paired strip partition through arbitrarily long paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

variable {F : Type} {D : E → ℕ} {S : Set V} {x : PairIndex J → Nodes V D}

def PullEdges : Prop :=
  ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (e : Steps D),
    let p := pull a z D c
    p (source a D e) = p (target z D e) ∨
      (p (source a D e) = a e.1 ∧ p (target z D e) = z e.1)

def PullPaint : Prop :=
  ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (S : Set V)
    (t : V → Option (PairIndex J)), Paint a z S t →
      Paint (source a D) (target z D) (pull a z D c ⁻¹' S) (t ∘ pull a z D c)

def covers (a z : E → V) (D : E → ℕ) (S : Set V) (v : Nodes V D) : Prop :=
  Sum.elim (fun P ↦ P ∈ S) (fun e ↦ a e.1 ∈ S ∧ z e.1 ∈ S) v

def SitePaint (a z : E → V) (D : E → ℕ) (S : Set V) (x : PairIndex J → Nodes V D) :=
  (∀ i, covers a z D S (x i)) ∧
  ∃ c : (PairIndex J → Bool) → V → Option (PairIndex J),
    (∀ b, Paint a z S (c b)) ∧
    MatchEnds a z D x c (fun i b ↦ if b then some i else none)

def LiftPaint : Prop :=
  ∀ {E V J : Type} (a z : E → V) (D : E → ℕ) (S : Set V) (x : PairIndex J → Nodes V D),
    Isolated a z D x → SitePaint a z D S x →
    ∃ c : (e : E) → Fin (D e + 1), Painted (source a D) (target z D) (pull a z D c ⁻¹' S) x

end GroupOptimization.GeneralDeltaIP.Tracks
