import GeneralDeltaChallenges.InteriorOpp

/-! # Local extra edges and a chosen set of crossings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

structure Box (n m : ℕ) where
  row : ℕ
  col : ℕ
  fitRow : row + m ≤ n
  fitCol : col + m ≤ n

def Box.closed (B : Box n m) (v : Vertex n) :=
  B.row ≤ v.1.val ∧ v.1.val ≤ B.row + m ∧ B.col ≤ v.2.val ∧ v.2.val ≤ B.col + m

def Box.between (B : Box n m) (v : Vertex n) :=
  B.row < v.1.val ∧ v.1.val < B.row + m ∧ B.col < v.2.val ∧ v.2.val < B.col + m

def near (v w : Vertex n) :=
  v.1.val ≤ w.1.val + 1 ∧ w.1.val ≤ v.1.val + 1 ∧
  v.2.val ≤ w.2.val + 1 ∧ w.2.val ≤ v.2.val + 1

def Local (a z : E → Vertex n) (B : Box n m) :=
  ∀ e, B.between (a e) ∨ B.between (z e) → near (a e) (z e)

def Quiet (f : I → Edge n) (x : Bits (Vertex n)) :=
  ∀ e ∉ Set.range f, difference n x e = 0

def Cheap (f : I → Edge n) (v w : Vertex n) :=
  (∀ x, Quiet f x → x v = x w) ∨
    ∃ i, ∀ x, Quiet f x → x v + x w = difference n x (f i)

def InteriorLines (B : Box n m) (f : I → Edge n) :=
  (∀ i j, Sum.inl (i,j) ∈ Set.range f → B.col < j.val ∧ j.val < B.col + m) ∧
  (∀ i j, Sum.inr (i,j) ∈ Set.range f → B.row < i.val ∧ i.val < B.row + m)

def Sparse (f : I → Edge n) := ∀ i j, ¬ sides i j ⊆ Set.range f

def Exterior : Prop :=
  ∀ {I : Type} {n m : ℕ} (B : Box n m) (f : I → Edge n), InteriorLines B f →
    ∀ x, Quiet f x → ∀ v, ¬ B.between v → x v = x (0,0)

def Short : Prop :=
  ∀ {I : Type} {n : ℕ} (f : I → Edge n), Sparse f →
    ∀ v w, near v w → Cheap f v w

def AllCheap : Prop :=
  ∀ {E I : Type} {n m : ℕ} (a z : E → Vertex n) (B : Box n m) (f : I → Edge n),
    Local a z B → InteriorLines B f → Sparse f → ∀ e, Cheap f (a e) (z e)

def CheapSeries : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] {n : ℕ} (a z : E → Vertex n)
    (l : Edge n → E) (f : I → Edge n),
    Injective l → (∀ e, join a z (l e) (left e) (right e)) → Injective f →
    (∀ e, Cheap f (a e) (z e)) →
    Series (dual (LinearMap.range (Clique.cuts a z))) (copies (dual (gradient n)) f)

end GroupOptimization.GeneralDeltaIP.BoxGrid
