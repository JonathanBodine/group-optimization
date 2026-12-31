import GeneralDeltaChallenges.FacesIndex

/-! # The new face and the dual endpoints of the restored edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

structure Return (a b : E → V) (H : Set E) (p : Fin (m+2) → V) (e : Fin (m+1) → E)
    (c d : E → F) (q : Fin (m+2+n) → F) (l r : E → Option F) : Prop where
  old : ∀ i ∈ shed a b H p, l i = some (c i) ∧ r i = some (d i)
  fresh : ∀ i, l (e i) = none ∧ r (e i) = some (q (first n i))

def frame (m : ℕ) (q : Fin (m+2+n) → F) : Fin (n+2) → Option F :=
  Fin.cons none (some ∘ q ∘ rest m)

def Build : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
    {e : Fin (m+1) → E}, Rural.Strip a b H p e →
    ∀ (c d : E → F) (q : Fin (m+2+n) → F), ∃ l r, Return a b H p e c d q l r

def Reattach : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
    {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
    Rural.Strip a b H p e → Return a b H p e c d q l r →
    ∀ z s, sides l r H (frame (n := n) m q) z s ↔
      sides c d (shed a b H p) q z (insertBits e z s)

def Around : Prop :=
  ∀ {E V F : Type} {m n : ℕ} {a b : E → V} {H : Set E} {p : Fin (m+2) → V}
    {e : Fin (m+1) → E} {c d : E → F} {q : Fin (m+2+n) → F} {l r : E → Option F},
    Rural.Strip a b H p e → Return a b H p e c d q l r →
    ∀ w : Fin n → V, adjacent a b (shed a b H p) (Fin.append p w) c d q →
      adjacent a b H (ring (p 0) (p (Fin.last (m+1))) w) l r (frame m q)

def Stitch : Prop :=
  ∀ {E V : Type} [Fintype E] {m n : ℕ} (a b : E → V)
    (p : Fin (m+2) → V) (w : Fin n → V) (H : Set E) (e : Fin (m+1) → E),
    Rural.Strip a b H p e → Disk a b (shed a b H p) (Fin.append p w) →
    Disk a b H (ring (p 0) (p (Fin.last (m+1))) w)

def Plane : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {n : ℕ} (a b : E → V) (H : Set E)
    (A : Set V) (p : Fin n → V), Fit a b H A p → Disk a b H p

end GroupOptimization.GeneralDeltaIP.Faces
