import GeneralDeltaChallenges.RuralInduct
import GeneralDeltaChallenges.Surface

/-! # A finite dual witness on a disk with one ordered boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

def rim (p : Fin n → V) (x : Bits V) (s : Bits (Fin n)) : ZMod 2 :=
  ∑ i, (x (p i) + x (p (finRotate n i))) * s i

def cycle [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V)
    (z : Bits E) (s : Bits (Fin n)) :=
  ∀ x : Bits V, Surface.word a b H x ⬝ᵥ z + rim p x s = 0

def sides (c d : E → F) (H : Set E) (q : Fin n → F)
    (z : Bits E) (s : Bits (Fin n)) :=
  ∃ f : Bits F, (∀ e ∈ H, f (c e) + f (d e) = z e) ∧ f ∘ q = s

def adjacent (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) :=
  ∀ (v : V) (f : Bits F), (∀ e ∈ H, incident a b v e → f (c e) = f (d e)) →
    ∃ z, (∀ e ∈ H, incident a b v e → f (c e) = z ∧ f (d e) = z) ∧
      ∀ i, p i = v ∨ p (finRotate n i) = v → f (q i) = z

structure Witness [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V)
    (c d : E → F) (q : Fin n → F) : Prop where
  law : ∀ z s, cycle a b H p z s ↔ sides c d H q z s
  around : adjacent a b H p c d q

def Disk [Fintype E] (a b : E → V) (H : Set E) (p : Fin n → V) :=
  ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (c d : E → F) (q : Fin n → F),
    Witness a b H p c d q

def Blank : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
    (p : Fin n → V), Injective p → Disk a b ∅ p

def Turn : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
    (p : Fin (n+1) → V) (H : Set E) (i : Fin (n+1)), Disk a b H (rot p i) → Disk a b H p

def Extra : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
    (p : Fin n → V) (H : Set E) (e : E), e ∉ H →
    (a e = b e ∨ Adj a b H (a e) (b e)) → Disk a b H p → Disk a b (insert e H) p

def Isolated : Prop :=
  ∀ {E V : Type} [Fintype E] {n : ℕ} (a b : E → V)
    (p : Fin n → V) (H : Set E) (s : V),
    s ∉ vertices a b H → s ∉ Set.range p → Disk a b H p → Disk a b H (Fin.cons s p)

end GroupOptimization.GeneralDeltaIP.Faces
