import GeneralDeltaChallenges.SignedAlternative

/-! # Vertex separations and terminal branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

structure Cut (G : Net V) (A B : Set V) : Prop where
  cover : ∀ x, x ∈ A ∨ x ∈ B
  edge : ∀ ⦃x y b⦄, G.adj x y b → x ∈ A → x ∉ B → y ∈ A

def Misses (C : I → Set V) (A : Set V) := ∃ i, Disjoint (C i) A

def Encloses (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Cut G A B ∧ Z ⊆ A ∧ Misses C A

def Free (G : Net V) (C : I → Set V) (Z : Set V) :=
  ∀ A B, Encloses G C Z A B → Z.ncard ≤ (A ∩ B).ncard

def Tight (G : Net V) (C : I → Set V) (Z A B : Set V) :=
  Encloses G C Z A B ∧ (A ∩ B).ncard = Z.ncard

def Covers (D : Set V) (G : Net V) (C : I → Set V) (Z : Set V) :=
  Z ⊆ D ∧ (∀ i, C i ⊆ D) ∧ ∀ ⦃x y b⦄, G.adj x y b → x ∈ D

/-- An intermediate branch may split into pieces provided each piece
has a terminal. Untouched branches still have all their adjacencies. -/
structure Ready (G : Net V) (C : I → Set V) (Z : Set V) : Prop where
  active : ∀ i, (C i).Nonempty
  apart : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  branch : ∀ i, Connected G (C i) ∨ ∀ x ∈ C i, ∃ z ∈ Z, Joined G (C i) x z
  link : ∀ i, Disjoint (C i) Z → ∀ j, i ≠ j → ∃ b, Joins G (C i) (C j) b
  free : Free G C Z

def Routed (G : Net V) (Z : Set V) (t : ℕ) :=
  ∃ L : (Z ⊕ Fin t) → Set V, Full G L ∧ ∀ z : Z, z.val ∈ L (.inl z)

def Eligible (C : I → Set V) (Z : Set V) (u v : V) :=
  v ∉ Z ∧ ∀ i j, u ∈ C i → v ∈ C j → i = j

def Finish : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z : Set V) (t : ℕ), Ready G C Z → 2*Z.ncard + t ≤ Fintype.card I →
    (∀ u v b, G.adj u v b → ¬ Eligible C Z u v) → Routed G Z t

def mask (G : Net V) (B : Set V) : Net V where
  adj u v b := G.adj u v b ∧ u ∈ B ∧ v ∈ B
  symm := fun _ _ _ h ↦ ⟨G.symm h.1,h.2.2,h.2.1⟩
  ne := fun _ _ _ h ↦ G.ne h.1

def sink (u v x : V) := if x = v then u else x

def Contract : Prop :=
  ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z D : Set V)
    (u v : V) (b : ZMod 2), Ready G C Z → Covers D G C Z → G.adj u v b →
    Eligible C Z u v →
    (∃ A B, Tight G C Z A B ∧ u ∈ A ∩ B ∧ v ∈ A ∩ B) ∨
      let H := G.image (sink u v)
      let L := fun i ↦ sink u v '' C i
      Ready H L Z ∧ Covers (D ∩ {v}ᶜ) H L Z ∧ (∀ t, Routed H Z t → Routed G Z t)

def Restrict : Prop :=
  ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z D A B : Set V),
    Ready G C Z → Covers D G C Z → Tight G C Z A B →
    Ready (mask G B) (fun i ↦ C i ∩ B) (A ∩ B) ∧
      Covers (D ∩ B) (mask G B) (fun i ↦ C i ∩ B) (A ∩ B)

def CrossCut : Prop :=
  ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z A B : Set V),
    Free G C Z → Tight G C Z A B →
    ∃ (e : Z ≃ ↥(A ∩ B)) (L : Z → Set V),
      Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
      ∀ z : Z, Connected G (L z) ∧ z.val ∈ L z ∧ L z ⊆ A ∧ L z ∩ B = {(e z).val}

def Reroot : Prop :=
  ∀ {V I : Type} [Fintype V] (G : Net V) (C : I → Set V) (Z A B : Set V),
    Free G C Z → Tight G C Z A B → ∀ t, Routed (mask G B) (A ∩ B) t → Routed G Z t

def RouteAll : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z : Set V) (t : ℕ), Full G C → Free G C Z →
    2*Z.ncard + t ≤ Fintype.card I → Routed G Z t

end GroupOptimization.GeneralDeltaIP.Routing
