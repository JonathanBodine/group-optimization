import GeneralDeltaChallenges.TreeLaws
import GeneralDeltaChallenges.CircuitIntervals
import GeneralDeltaChallenges.SignedIntervals
import GeneralDeltaChallenges.FlexScheme

/-! # Testing a potential by local differences of signed heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

/-- A comparison is local to a block, and its two endpoint heights
differ by a ternary linear function of the block coordinates.
Fixed vertices of the involution have height zero. -/
structure Atlas (n : ℕ) where
  I : Type
  J : Type
  V : Type
  [finite : Fintype V]
  G : Mirror V
  owner : Fin n → I
  block : J → I
  left : J → V
  right : J → V
  z : J → Fin n → ℤ
  sites : I → V → Prop

attribute [instance] Atlas.finite

namespace Atlas

variable (D : Atlas n)

def Odd (p : D.V → ℝ) := ∀ v, p (D.G.rev v) = -p v

def value (j : D.J) (p : D.V → ℝ) := p (D.left j) - p (D.right j)

def reads (j : D.J) (x : Fin n → ℝ) := realGain (D.z j) ⬝ᵥ x

def Realizes (x : Fin n → ℝ) (p : D.V → ℝ) :=
  D.Odd p ∧ ∀ j, D.reads j x = D.value j p

def Passes (l u : Fin n → ℝ) (p : D.V → ℝ) :=
  ∀ j, ∃ x, Inside l u x ∧ D.reads j x = D.value j p

def Integral (p : D.V → ℝ) := ∀ v, ∃ a : ℤ, p v = a

structure Local : Prop where
  unit : ∀ j i, |D.z j i| ≤ 1
  support : ∀ j i, D.z j i ≠ 0 → D.owner i = D.block j
  ends : ∀ j, D.sites (D.block j) (D.left j) ∧ D.sites (D.block j) (D.right j)
  link : ∀ j, D.G.rev (D.left j) ≠ D.left j → D.G.rev (D.right j) ≠ D.right j →
    D.left j = D.right j ∨ D.G.adj (D.left j) (D.right j)
  clique : ∀ i v w, D.sites i v → D.sites i w → D.G.rev v ≠ v → D.G.rev w ≠ w →
    v = w ∨ v = D.G.rev w ∨ D.G.adj v w ∨ D.G.adj v (D.G.rev w)

structure Valid : Prop extends D.Local where
  unique : ∀ x p q, D.Realizes x p → D.Realizes x q → p = q
  lift : ∀ l u p, (∀ i, l i ≤ u i) → D.Odd p → D.Passes l u p →
    ∃ x, Inside l u x ∧ D.Realizes x p
  lattice : ∀ (l u : Fin n → ℤ) p, (∀ i, l i ≤ u i) → D.Odd p → D.Integral p →
    D.Passes (realGain l) (realGain u) p →
    ∃ x : Fin n → ℤ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ D.Realizes (realGain x) p

def Presents (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n)) :=
  ∀ x, On F x → (realMatrix U *ᵥ x = 0 ↔ ∃ p, D.Realizes x p)

def Bounded (F : Finset (Fin n)) (H : ℕ) :=
  ∀ x p, On F x → (∀ i, |x i| ≤ 1) → D.Realizes x p → ∀ v, |p v| ≤ H

end Atlas

def views (q : ℕ) (h : Option ℕ) : Gain.Family := fun n X ↦
  ∃ (k : ℕ) (U : Matrix (Fin k) (Fin n) ℤ) (D : Atlas n),
    Cap.rowSpace U = X ∧ D.Valid ∧ D.Presents U univ ∧ D.G.Pack univ q ∧
      ∀ H, h = some H → D.Bounded univ H

def Copies : Prop := ∀ q, CopyClosed (views q none)
def Restriction : Prop := ∀ q, RestrictClosed (views q none)
def Sign : Prop := ∀ q H, SignedClosed (views q (some H))
def Heights : Prop := ∀ q c, ∃ H, Pass (views q none) (views q (some H)) c
def Choices : Prop := ∀ q H d, HasScheme (views q (some H)) q d

def Display : Prop :=
  ∀ {q n : ℕ} (F : Terminals.Frame n), F.Valid q →
    views q none n (Binary.dual F.space)

end GroupOptimization.GeneralDeltaIP.Terrain
