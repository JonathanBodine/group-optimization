import GeneralDeltaIP.AstraDisk.Portions

/-! # Changing a pair of adjacent blocks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Wall Tracks BoxGrid Subdivision
open scoped Classical

namespace Switching

variable {r n c l u b t x y : ℕ} {P Q : Site r} {X Y : Set (Site r)}
    {i j k : Grid.Vertex n}

def lower (r : ℕ) (i j : Grid.Vertex n) (f : Site r → Prop) :=
  {P ∈ cell r i ∪ cell r j | f P}

def upper (r : ℕ) (i j : Grid.Vertex n) (f : Site r → Prop) :=
  {P ∈ cell r i ∪ cell r j | ¬ f P}

structure GoodPair (r : ℕ) (i j : Grid.Vertex n) (f : Site r → Prop) : Prop where
  first : Portion r i j (lower r i j f)
  second : Portion r j i (upper r i j f)
  connected1 : joined (lower r i j f)
  connected2 : joined (upper r i j f)
  link : contact (lower r i j f) (upper r i j f)

structure PairSwitch (P : Site r) (i j : Grid.Vertex n) (f : Bool → Site r → Prop) : Prop where
  adj : near i j
  home : P ∈ cell r i ∪ cell r j
  ok : ∀ a, GoodPair r i j (f a)
  flip : ¬(f true P ↔ f false P)
  preserve : ∀ Q, Q ≠ P → (f true Q ↔ f false Q)

def cut (x : ℕ) (a : Bool) := if a then x else x-1

lemma cut.bounds (x : ℕ) (a : Bool) : x-1 ≤ cut x a ∧ cut x a ≤ x := by
  unfold cut
  split <;> omega

lemma cut.preserve (P Q : Site r) (n : Q ≠ P) (e : row Q = row P) :
    col Q ≤ cut (col P) true ↔ col Q ≤ cut (col P) false := by
  have ne : col Q ≠ col P := fun v ↦ n ((wallPoints r).2.2 Q P v e)
  simp only [cut,Bool.false_eq_true,↓reduceIte]
  omega

lemma across.span (h : across i j) (good : Proper r n) :
    cell r i ∪ cell r j = rect r (west i) (east r j) (south i) (north r i) := by
  have := h.ends r
  have := good.coord i
  have := good.coord j
  ext P
  simp only [cell,rect,Perimeter.box,mem_union,mem_ofPred_eq]
  omega

lemma above.span (h : above i j) (good : Proper r n) :
    cell r i ∪ cell r j = rect r (west i) (east r i) (south i) (north r j) := by
  have := h.ends r
  have := good.coord i
  have := good.coord j
  ext P
  simp only [cell,rect,Perimeter.box,mem_union,mem_ofPred_eq]
  omega

end Switching

end GroupOptimization.GeneralDeltaIP.Astra.Disk
