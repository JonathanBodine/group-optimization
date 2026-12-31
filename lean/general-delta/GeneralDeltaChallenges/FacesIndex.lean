import GeneralDeltaChallenges.Faces

/-! # Following the gaps when a path replaces one rim edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

def first (n : ℕ) (i : Fin (m+1)) : Fin (m+2+n) := i.castSucc.castAdd n

def rest (m : ℕ) (j : Fin (n+1)) : Fin (m+2+n) :=
  Fin.cons (α := fun _ : Fin (n+1) ↦ Fin (m+2+n)) ((Fin.last (m+1)).castAdd n) (Fin.natAdd (m+2)) j

def concat (s : Fin (m+1) → F) (t : Fin (n+1) → F) : Fin (m+2+n) → F :=
  Fin.append (Fin.snoc s (t 0)) (Fin.tail t)

def Positions : Prop :=
  ∀ (m n : ℕ),
    (∀ {F : Type} (s : Fin (m+1) → F) (t : Fin (n+1) → F),
      (∀ i, concat s t (first n i) = s i) ∧ (∀ j, concat s t (rest m j) = t j)) ∧
    (∀ x : Fin (m+2+n), (∃ i : Fin (m+1), first n i = x) ∨
      ∃ j : Fin (n+1), rest m j = x) ∧
    ∀ f : Bits (Fin (m+2+n)), ∑ i, f i =
      (∑ i : Fin (m+1), f (first n i)) + ∑ j : Fin (n+1), f (rest m j)

def Ends : Prop :=
  ∀ {V : Type} {m n : ℕ} (p : Fin (m+2) → V) (w : Fin n → V),
    let u := Fin.append p w
    let r := ring (p 0) (p (Fin.last (m+1))) w
    (∀ i : Fin (m+1), u (first n i) = p i.castSucc ∧
      u (finRotate _ (first n i)) = p i.succ) ∧
    (∀ j : Fin (n+1), u (rest m j) = r j.succ ∧
      u (finRotate _ (rest m j)) = r (finRotate _ j.succ))

def insertBits (e : Fin (m+1) → E) (z : Bits E) (s : Bits (Fin (n+2))) :=
  concat (fun i ↦ z (e i) + s 0) (Fin.tail s)

def RimSum : Prop :=
  ∀ {E V : Type} {m n : ℕ} (p : Fin (m+2) → V) (w : Fin n → V)
    (e : Fin (m+1) → E) (x : Bits V) (z : Bits E) (s : Bits (Fin (n+2))),
    rim (Fin.append p w) x (insertBits e z s) =
      rim (ring (p 0) (p (Fin.last (m+1))) w) x s +
        ∑ i, (x (p i.castSucc) + x (p i.succ)) * z (e i)

end GroupOptimization.GeneralDeltaIP.Faces
