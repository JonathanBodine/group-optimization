import GeneralDeltaChallenges.TableEdit

/-! # Reconciling finitely many partial edits by grouping equal error rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

def Denied (p : I → E) (onCols : J → Set E) (tag : J → E → C) (j : J) (i : I) (e : E) :=
  e ∈ onCols j ∧ tag j (p i) ≠ tag j e

def Obeys (p : I → E) (onCols : J → Set E) (tag : J → E → C) (f : Chart I E) :=
  ∀ j i e, Denied p onCols tag j i e → entry f i e = 0

/-- On a group of rows with the same error for each test, select
a common correction from at most two to the number of tests choices. -/
def Uniform : Prop :=
  ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
    (tag : J → E → C) (rows : I → Bits E) (err : J → Bits E) (X : Set I),
    (∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → rows i e = err j e) →
      ∃ c : I → Bits E, (c '' X).ncard ≤ 2 ^ Fintype.card J ∧
        ∀ i ∈ X, ∀ j e, Denied p onCols tag j i e → c i e = rows i e

def FewErrors : Prop :=
  ∀ {E I J : Type} [Fintype I] [Fintype J] (g : J → Chart I E) (k : ℕ),
    (∀ j, finrank (ZMod 2) (LinearMap.range (g j)) ≤ k) →
      (Set.range (fun i j ↦ entry (g j) i)).ncard ≤ (2 ^ k) ^ Fintype.card J

def RowMap : Prop :=
  ∀ {E I : Type} [Fintype I] (c : I → Bits E),
    ∃ f : Chart I E, (∀ i, entry f i = c i) ∧
      finrank (ZMod 2) (LinearMap.range f) ≤ (Set.range c).ncard

def mergeBudget (k n : ℕ) := (2 ^ k) ^ n * 2 ^ n

def Corrections : Prop :=
  ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
    (tag : J → E → C) (f : Chart I E) (k : ℕ),
    (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
      ∃ c : I → Bits E, (Set.range c).ncard ≤ mergeBudget k (Fintype.card J) ∧
        ∀ i j e, Denied p onCols tag j i e → c i e = entry f i e

def Merge : Prop :=
  ∀ {E I C J : Type} [Fintype I] [Fintype J] (p : I → E) (onCols : J → Set E)
    (tag : J → E → C) (f : Chart I E) (k : ℕ), Identity p f →
    (∀ j, ∃ g, loss f g ≤ k ∧ ∀ i e, Denied p onCols tag j i e → entry g i e = 0) →
      ∃ h, Identity p h ∧ Obeys p onCols tag h ∧ loss f h ≤ mergeBudget k (Fintype.card J)

end GroupOptimization.GeneralDeltaIP.TableEdit
