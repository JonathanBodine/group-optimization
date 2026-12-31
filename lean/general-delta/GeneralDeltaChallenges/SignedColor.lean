import GeneralDeltaChallenges.SignedEars

/-! # Switching potentials on simple paths and extending over ears -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.fixed (G : Net V) (p : V → ZMod 2) : Net V where
  adj u v b := G.adj u v b ∧ b = p u + p v
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2.trans (add_comm ..)⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def ColorPath : Prop :=
  ∀ {V : Type} (G : Net V) (p : V → ZMod 2) (B : Set V) (x y : V) b S,
    Path G x y b S → S ∩ B ⊆ {x,y} → b = p x + p y →
    ∃ q : V → ZMod 2, Set.EqOn q p B ∧ q x = p x ∧ q y = p y ∧ Path (G.fixed q) x y b S

def Balanced (G : Net V) (B : Set V) (p : V → ZMod 2) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b, G.adj x y b → b = p x + p y

def Colored (G : Net V) (T B : Set V) (p : V → ZMod 2) :=
  T ⊆ B ∧ (∀ t ∈ T, p t = 0) ∧ Anchored (G.fixed p) T B

def EarColor : Prop :=
  ∀ {V : Type} (G : Net V) (D T B : Set V) (p : V → ZMod 2),
    (∀ S ⊆ D, ¬ Odd G T S) → B ⊆ D → Colored G T B p →
    ∀ x y b S, Ear G B x y b S → S ⊆ D → b = p x + p y

def BalancedPart : Prop :=
  ∀ {V : Type} [Fintype V] (G : Net V) (D T : Set V), T ⊆ D →
    (∀ S ⊆ D, ¬ Odd G T S) →
      ∃ B ⊆ D, ∃ p, Colored G T B p ∧ Closed G D B ∧ Balanced G B p

end GroupOptimization.GeneralDeltaIP.Signed
