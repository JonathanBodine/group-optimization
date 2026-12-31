import GeneralDeltaChallenges.SignedPaths

/-! # Reachability and paths joining distinct old vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.clean (G : Net V) : Net V where
  adj u v b := G.adj u v b ∧ b = 0
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def Net.shift (G : Net V) (p : V → ZMod 2) : Net V where
  adj u v b := G.adj u v (p u + b + p v)
  symm := by
    intro x y b h
    rw [show p y + b + p x = p x + b + p y by ac_rfl]
    exact G.symm h
  ne := fun _ _ _ h ↦ G.ne h

def Net.Sub (G H : Net V) := ∀ ⦃x y b⦄, G.adj x y b → H.adj x y b

def Joins (G : Net V) (A B : Set V) (b : ZMod 2) :=
  ∃ x ∈ A, ∃ y ∈ B, G.adj x y b

def Reaches (G : Net V) (D : Set V) :=
  Relation.ReflTransGen (fun u v ↦ (∃ b, G.adj u v b) ∧ v ∈ D)

def Route : Prop :=
  ∀ {V : Type} (G : Net V) (D : Set V) (x y : V), x ∈ D →
    (Reaches G D x y ↔ Joined G D x y)

def Ear (G : Net V) (B : Set V) (x y : V) (b : ZMod 2) (S : Set V) :=
  Path G x y b S ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ S ∩ B ⊆ {x,y}

def Closed (G : Net V) (D B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ b S, Path G x y b S → S ⊆ D → S ⊆ B

def EarCriterion : Prop :=
  ∀ {V : Type} (G : Net V) (D B : Set V),
    Closed G D B ↔ ∀ x y b S, Ear G B x y b S → S ⊆ D → S ⊆ B

def Anchored (G : Net V) (T B : Set V) :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ (u v : V) (a b : ZMod 2) (L R : Set V),
    u ∈ T ∧ v ∈ T ∧ Path G x u a L ∧ Path G y v b R ∧ L ⊆ B ∧ R ⊆ B ∧ Disjoint L R

def EarExtension : Prop :=
  ∀ {V : Type} (G : Net V) (T B : Set V), Anchored G T B →
    ∀ x y b S, Ear G B x y b S → Anchored G T (B ∪ S)

end GroupOptimization.GeneralDeltaIP.Signed
