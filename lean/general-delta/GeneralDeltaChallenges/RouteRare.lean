import GeneralDeltaChallenges.RouteOrdinary

/-! # Separating rare terminal types and keeping frequent ones outside -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}
    {K J : Type} {M : K → Set V} {F : Set K} {a r d : ℕ}

def outside (G : Net V) (A : Set V) : Net V where
  adj x y b := G.adj x y b ∧ ¬ (x ∈ A ∧ y ∈ A)
  symm := fun _ _ _ e ↦ ⟨G.symm e.1,fun h ↦ e.2 ⟨h.2,h.1⟩⟩
  ne := fun _ _ _ e ↦ G.ne e.1

abbrev Safe (C : I → Set V) (A : Set V) := {i // Disjoint (C i) A}

def safe (C : I → Set V) (A : Set V) (i : Safe C A) := C i.val

def marks (M : K → Set V) (F : Set K) := ⋃ k ∈ F, M k

def budget (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 5*budget d n + 5*d + 5

def Rare : Prop :=
  ∀ {V I K : Type} [Fintype V] [Fintype I] [Fintype K]
    (G : Net V) (C : I → Set V) (M : K → Set V) (d : ℕ),
    Full G C → Fintype.card K ≤ d → budget d d < Fintype.card I →
    ∃ (F : Set K) (a : ℕ), a ≤ budget d d ∧ Low G C (marks M Fᶜ) a ∧
      ∀ k ∈ F, ¬ Low G C (M k) (4*a+5*d+5)

def OutsideModel : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z A B : Set V), Full G C → Least G C Z A B →
    Full (outside G A) (safe C A) ∧ Fintype.card I ≤ (A ∩ B).ncard + Fintype.card (Safe C A) ∧
    Free (outside G A) (safe C A) (A ∩ B) ∧
    ∀ T r, Low (outside G A) (safe C A) T r → Low G C (T ∪ A) (r+(A ∩ B).ncard)

def ChooseTags : Prop :=
  ∀ {V I K J : Type} [Fintype V] [Fintype I] [Fintype K]
    (G : Net V) (C : I → Set V) (Z : Set V) (P : J → Set V) (offers : K → J → Prop)
    (F : Set K) (a d : ℕ),
    Full G C → Free G C Z → Z.ncard ≤ a → Fintype.card K ≤ d →
    2*a+5*d+1 < Fintype.card I → (∀ j, (P j).ncard ≤ 3) →
    (∀ k ∈ F, ¬ Low G C (⋃ j, ⋃ _ : offers k j, P j) (a+4*d)) →
    ∃ (q : F → J) (r : F → V), Injective q ∧ Injective r ∧ Disjoint (Set.range r) Z ∧
      (∀ k, offers k.val (q k) ∧ r k ∈ P (q k)) ∧ Free G C (Z ∪ Set.range r)

end GroupOptimization.GeneralDeltaIP.Routing
