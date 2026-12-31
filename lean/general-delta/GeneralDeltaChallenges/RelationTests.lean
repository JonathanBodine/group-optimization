import GeneralDeltaChallenges.RelationCut

/-! # Physical tests with arbitrary mark adjustments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M]

/-- Z pins exterior positions. D pins proper readings with their specified types. -/
def tests (T : Rel E M) (D Z : Set E) (P : E → Set M) : Space M where
  carrier := {z | ∃ x ∈ pinned T Z, ∀ d ∈ D, residual d (P d) x = parity (P d) z}
  zero_mem' := ⟨0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,fun d hd ↦ by rw [map_add,map_add,ex d hd,ey d hd]⟩
  smul_mem' := by
    rintro a u ⟨x,hx,ex⟩
    exact ⟨a • x,Submodule.smul_mem _ a hx,fun d hd ↦ by rw [map_smul,map_smul,ex d hd]⟩

def Valid (L : Rel E M) (g : M → I) (D Z : Set E) (P : E → Set M) :=
  Z ⊆ rest L ∧ ∀ d ∈ D, ∃ i, Literal L g d i (P d)

def Paired (g : M → I) (D : Set E) (P : E → Set M) :=
  ∀ d ∈ D, ∀ i, proper g i (P d) → ∃ e ∈ D, P e = fiber g i \ P d

variable [Fintype I]

def Smaller (T : Rel E M) (s r : ℕ) (C : Space I) (n : ℕ) :=
  ∀ L g, Grouped T L s r g C → active L = Set.univ →
    ∀ D Z P, Valid L g D Z P → D.ncard < n → Generated (tests T D Z P)

def ZeroUnpaired : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Smaller T s r C D.ncard → ¬Generated (tests T D Z P) →
    ∀ d ∈ D, ∀ i, proper g i (P d) → (¬ ∃ e ∈ D, P e = fiber g i \ P d) →
      ∀ x ∈ pinned T Z, residual d (P d) x = 0

def RemoveUnpaired : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Smaller T s r C D.ncard → ¬Generated (tests T D Z P) → Paired g D P

def PairedTests : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Smaller T s r C D.ncard → Paired g D P → Generated (tests T D Z P)

def AllTests : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (T L : Rel E M) (s r : ℕ) (g : M → I) (C : Space I) (D Z : Set E)
    (P : E → Set M), EvenMarks T → Maximum T s r → Grouped T L s r g C →
    active L = Set.univ → Valid L g D Z P →
    Generated (tests T D Z P)

end GroupOptimization.GeneralDeltaIP.Relations
