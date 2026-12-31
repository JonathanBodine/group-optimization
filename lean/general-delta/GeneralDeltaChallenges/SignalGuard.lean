import GeneralDeltaChallenges.SignalRoute

/-! # Adding checks at both boundaries of a route -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def guarded [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D E : Set C) (F : Rule R T) : Rule R T :=
  fun x z a b ↦ (∀ c ∈ D, value P o x z a c = 0) ∧ (∀ c ∈ E, value P o x z b c = 0) ∧
    F x z a b

def Guard : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D E : Set C) (F : Rule R T) (r : Bool), D.Finite → E.Finite → realizes P o F r →
    realizes P o (guarded P o D E F) r

def joinEnds (D E : Set (Fin n)) (p q : Fin k → Fin (n+1)) : Rule (Fin (n+1)) T :=
  fun _ _ a b ↦ (∀ i ∈ D, a i.castSucc = a i.succ) ∧ (∀ i ∈ E, b i.castSucc = b i.succ) ∧
    ∀ u, a (p u) = b (q u)

def GuardRoute : Prop :=
  ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin (n+1)) C S T)
    (o : Offset (Fin (n+1)) T) (D E : Set (Fin n)) (p q : Fin k → Fin (n+1)),
    along P o → k < n+1 → StrictMono p → StrictMono q →
    realizes P o (joinEnds D E p q) true

end GroupOptimization.GeneralDeltaIP.Signal
