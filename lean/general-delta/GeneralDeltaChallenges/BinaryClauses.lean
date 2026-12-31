import GeneralDeltaChallenges.LabelledStable

/-! # Binary signed constraints and their packing promise -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Clause

open GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- The two truth values at a variable. -/
abbrev Literal (V : Type) := V × Bool

structure System (V : Type) where
  allowed : Literal V → Prop
  ban : Literal V → Literal V → Prop
  symm : ∀ {x y}, ban x y → ban y x
  diff : ∀ {x y}, ban x y → x.1 ≠ y.1

variable {V : Type} (C : System V)

def Fits (b : V → Bool) :=
  (∀ i, C.allowed (i,b i)) ∧ ∀ i j, ¬ C.ban (i,b i) (j,b j)

def Balanced (B : Finset V) :=
  ∃ c : V → Bool, ∀ x y : Literal V, x.1 ∈ B → y.1 ∈ B → C.ban x y →
    (c x.1 == x.2) ≠ (c y.1 == y.2)

def Packing (r : ℕ) : Prop :=
  ∀ {m : ℕ} (B : Fin m → Finset V), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, ¬ Balanced C (B i)) → m ≤ r

abbrev Point (V : Type) := V ⊕ (V × Literal V)

def ref (x y : Literal V) : Point V :=
  if x.2 then .inl x.1 else .inr (x.1,y)

def link : Point V → Point V → Prop
  | .inl i, .inr (j,_) => i = j
  | .inr (j,_), .inl i => i = j
  | _, _ => False

def adjacent (u v : Point V) :=
  link u v ∨ ∃ x y, C.ban x y ∧ u = ref x y ∧ v = ref y x

def graph : Graph (Point V) where
  adj := adjacent C
  sym := by
    rintro u v (h|⟨x,y,ban,rfl,rfl⟩)
    · left
      cases u <;> cases v <;> exact h
    exact .inr ⟨y,x,C.symm ban,rfl,rfl⟩

def literal : Point V → Literal V
  | .inl i => (i,true)
  | .inr (i,_) => (i,false)

variable [Fintype V]

def active : Finset (Point V) := univ.filter fun u ↦ C.allowed (literal u)

def select (b : V → Bool) : Finset (Point V) :=
  univ.filter fun u ↦ b (literal u).1 = (literal u).2

def read (S : Finset (Point V)) (i : V) := decide (Sum.inl i ∈ S)

def Complete (S : Finset (Point V)) :=
  ∀ i y, Sum.inl i ∈ S ∨ Sum.inr (i,y) ∈ S

def Preserve : Prop :=
  ∀ {V : Type} [Fintype V] (C : System V) (r : ℕ),
    Packing C r → Pack (graph C) (active C) r

def Equivalence : Prop :=
  ∀ {V : Type} [Fintype V] (C : System V) (b : V → Bool),
    Fits C b ↔ select b ⊆ active C ∧ Independent (graph C) (select b)

end Clause

end GroupOptimization.GeneralDeltaIP.Stable
