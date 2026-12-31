import GeneralDeltaChallenges.OddCenters

/-! # Price intervals and peeling a shortest odd walk -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

/-- The common radius is (g+t+1/2)/4. A center marks a vertex
when the distance to this radius is at most its absolute price. -/
def stripe (g d : ℕ) (p : ℤ) (t : ℕ) : Prop :=
  4*(d : ℤ) - 4*|p| ≤ (g : ℤ) + t ∧ (g : ℤ) + t < 4*(d : ℤ) + 4*|p|

/-- Simultaneous marks at opposite prices do not contribute. -/
def charge (p q : ℤ) (x y : Prop) : Prop :=
  (0 ≤ p ∧ x ∧ (0 ≤ q ∨ ¬ y)) ∨ (0 ≤ q ∧ y ∧ (0 ≤ p ∨ ¬ x))

def StripeCount : Prop :=
  ∀ (g d e : ℕ) (p q : ℤ), 0 ≤ p + q → (d : ℤ) ≤ e + (p+q) →
    (e : ℤ) ≤ d + (p+q) →
      ((range g).filter fun t ↦ charge p q (stripe g d p t) (stripe g e q t)).card ≤
        8*(p+q).toNat

namespace Roads

variable (R : Roads G A a g) (C : Finset V)

def marked (t : ℕ) (x : V) : Prop := ∃ z ∈ C, stripe g (R.dist z x) (a x) t

def balls (t : ℕ) (x : V) : Finset V := C.filter fun z ↦ 4*R.dist z x ≤ g + t

def costs (x y : V) (t : ℕ) : Prop :=
  charge (a x) (a y) (R.marked C t x) (R.marked C t y)

end Roads

def MarkCount : Prop :=
  ∀ {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ} (R : Roads G A a g)
    (C : Finset V), C ⊆ A → C.card ≤ 4 → Nonneg G A a →
    ∀ x ∈ A, ∀ y ∈ A, G.adj x y →
      ((range g).filter (R.costs C x y)).card ≤ 32*length a x y

/-- The part selected in this step is nonadjacent to the remaining
vertices. All incident edges outside the charged set are covered,
except for edges entirely within the remainder. -/
structure Peeling (G : Graph V) (A B S : Finset V) (bad : V → V → Prop) : Prop where
  sub : B ⊆ A
  inside : S ⊆ A
  independent : Independent G S
  clear : ∀ x ∈ S, ∀ y ∈ B, ¬ G.adj x y
  covers : ∀ x ∈ A, ∀ y ∈ A, G.adj x y → ¬ bad x y →
    (x ∈ B ∧ y ∈ B) ∨ x ∈ S ∨ y ∈ S

def Wave : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V), C ⊆ A → Nonneg G A a →
      ∀ t < g, ∃ B S, Peeling G A B S (fun x y ↦ R.costs C x y t) ∧
        ∀ x ∈ B, ∀ z ∈ C, g < 4*R.dist z x

end GroupOptimization.GeneralDeltaIP.Stable
