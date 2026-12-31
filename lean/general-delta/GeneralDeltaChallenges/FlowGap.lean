import GeneralDeltaChallenges.FlowAnchor

/-! # Positive-gap instances after fixing an uncolored optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

structure Instance (G : Type) where
  n : ℕ
  s : ℕ
  A : Fin s → Path n
  T : Fin s → Menu G
  x : Pick T
  q : Quote n s
  a : G

namespace Instance

variable (J : Instance G)

abbrev Word := Pick J.T

def keys (y : J.Word) : Value := .vec J.s fun i ↦ .idx (y i).val

def input (e : Fin g ≃ G) : Value :=
  .pair (.pair (paths J.A) (menus J.T e))
    (.pair (J.keys J.x) (.pair J.q.encode (.groupIndex e J.a)))

def move (i : Fin J.s) (j : Fin (J.T i).size) :=
  (J.T i).q j - (J.T i).q (J.x i)

def contrib (i : Fin J.s) (j : Fin (J.T i).size) := emit (J.A i) (J.move i j)

def weight (i : Fin J.s) (j : Fin (J.T i).size) :=
  J.q.scale * ((J.T i).c j - (J.T i).c (J.x i)) -
    J.q.price ⬝ᵥ J.contrib i j + 2 * J.q.loss i

def excess (y : J.Word) := J.q.scale * (cost J.T y - cost J.T J.x)

def home (i : Fin J.s) := univ.filter fun j ↦
  (J.T i).q j = (J.T i).q (J.x i) ∧ (J.T i).c j = (J.T i).c (J.x i)

def shift (i : Fin J.s) (j : Fin (J.T i).size) := (J.T i).h j - (J.T i).h (J.x i)

def feasible (y : J.Word) := total J.A J.T y = total J.A J.T J.x ∧ mark J.T y = J.a

def optimal (y : J.Word) := J.feasible y ∧ ∀ z, J.feasible z → cost J.T y ≤ cost J.T z

structure Ready (r : ℕ) : Prop where
  valid : Valid J.A J.T r
  quoted : Quoted J.A J.T (total J.A J.T J.x) J.x J.q
  gap : ∀ y, J.feasible y → 0 < J.excess y

end Instance

def GapPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → (∀ i, (J i).Ready r) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, answer (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).a (yes i) (y i)

def FromGap : Prop := FlowGlue → MarkPrice →
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G),
    GapPrice r e → FixedPrice r e

end GroupOptimization.GeneralDeltaIP.Flow.Tables
