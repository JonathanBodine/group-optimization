import GeneralDeltaChallenges.AstraAbsorb

/-! # Claim 10.B. Splitting a branch chart into its connected components. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Center

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Boundary

variable {I J C Z : Type} {P : J → Type} {X Q : I → Type}

def cutAt {A : Type} (a : A → Z × Z) (z : Bits Z) : Bits A :=
  fun i ↦ z (a i).1 + z (a i).2

/-- The post-absorption chart in Step 3, over the binary field.
Each component i belongs to branch parent i. Its selected port edges
are parallel copies in the same graph. The rows of T and A below are
their reductions modulo two. The port coefficients are in a basis of
the port image. -/
structure Charts (C Z : Type) (X Q : I → Type) (P : J → Type) where
  parent : I → J
  edge : C → Z × Z
  port : ∀ j, P j → Z × Z
  f : ∀ i, Q i → P (parent i)
  t : I → ℕ
  a : I → ℕ
  T : ∀ i, Matrix (Fin (t i)) (X i) (ZMod 2)
  A : ∀ i, Matrix (Fin (a i)) (X i) (ZMod 2)
  M : ∀ i, Matrix (Fin (a i)) (Q i) (ZMod 2)
  coeff : ∀ i, Bits Z → Bits (Fin (a i))
  copies : ∀ i z, coeff i z ᵥ* M i = cutAt (port (parent i) ∘ f i) z
  onto : ∀ i u, ∃ z, coeff i z = u
  portBasis : ∀ i, Function.Injective (fun u ↦ u ᵥ* M i)
  independent : ∀ i b b' u u', b ᵥ* T i + u ᵥ* A i = b' ᵥ* T i + u' ᵥ* A i → u = u'
  /-- No nonzero reading of a branch is invisible on all its
  components. This is the branch chart rank condition. -/
  detect : ∀ j z, (∀ i, parent i = j → coeff i z = 0) → cutAt (port j) z = 0
  /-- The center has no reading supported on a single remaining port set. -/
  reduced : ∀ j z, cutAt edge z = 0 → (∀ l, l ≠ j → cutAt (port l) z = 0) →
    cutAt (port j) z = 0

namespace Charts

variable (S : Charts C Z X Q P)

/-- Physical vectors in the parent chart after restricting T and A to
components. The same potential is used throughout the branch. -/
def original (c : Bits C) (x : ∀ i, Bits (X i)) :=
  ∃ z, cutAt S.edge z = c ∧ ∀ i, ∃ b, x i = b ᵥ* S.T i + S.coeff i z ᵥ* S.A i

def localWord (i : I) (v : Bits (X i)) (p : Bits (Q i)) :=
  ∃ b u, v = b ᵥ* S.T i + u ᵥ* S.A i ∧ u ᵥ* S.M i = p

def compatible (z : Bits Z) (x : ∀ i, Bits (X i)) :=
  ∀ i, S.localWord i (x i) (cutAt (S.port (S.parent i) ∘ S.f i) z)

def result : Prop :=
  (∀ c x, S.original c x ↔ ∃ z, cutAt S.edge z = c ∧ S.compatible z x) ∧
  (∀ z, ∃ x, S.compatible z x) ∧
  (∀ i v, ((∃ x, S.original 0 x ∧ x i = v ∧ ∀ l, l ≠ i → x l = 0) ↔
       ∃ b, v = b ᵥ* S.T i) ∧
    ((∃ c x, S.original c x ∧ x i = v) ↔ ∃ b u, v = b ᵥ* S.T i + u ᵥ* S.A i)) ∧
  ∀ i v p q, S.localWord i v p → S.localWord i v q → p = q

end Charts

def Components : Prop :=
  ∀ {I J C Z : Type} {P : J → Type} {X Q : I → Type} (S : Charts C Z X Q P), S.result

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Center
