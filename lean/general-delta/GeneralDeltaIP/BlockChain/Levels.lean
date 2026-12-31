import GeneralDeltaIP.BlockTable.Indicators
import GeneralDeltaIP.Flags.Grade

/-! # The flag read from a staircase of exterior entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block.Chain

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {T : Finset C} {f : Bits ι T} {I D : Set ι}
variable {E : (↥T → ZMod 2) →ₗ[ZMod 2] (outside p T I → ZMod 2)}
  {n : ℕ} {a : Fin n → ↥T} {b : Fin n → outside p T I} {r : outside p T I}

/-- Adjoin one word that reads one on every exterior slot except the
private basis. Pinning the final reference subtracts the same bit
from all the chosen exterior labels. -/
def extra (p : ι → C) (T : Finset C) (I : Set ι) : ι → ZMod 2 :=
  (outside p T I).indicator (fun _ ↦ 1)

theorem extra_out (i : outside p T I) : extra p T I i = 1 :=
  Set.indicator_of_mem i.property _

theorem extra_in {i : ι} (hi : i ∈ region p T) : extra p T I i = 0 :=
  Set.indicator_of_notMem (show i ∉ outside p T I from fun h ↦ h.1 hi) _

theorem extra_pin {i : ι} (hi : i ∈ I) : extra p T I i = 0 :=
  Set.indicator_of_notMem (show i ∉ outside p T I from fun h ↦ h.2 hi) _

def level (a : Fin n → ↥T) (b : Fin n → outside p T I)
    (r : outside p T I) (k : ℕ) : Set ι :=
  {i | i ∈ I ∨ i = r.val ∨
    (i ∈ region p T ∧ ∀ j : Fin n, k ≤ j.val → p i ≠ (a j).val) ∨
    ∃ j : Fin n, j.val < k ∧ (b j).val = i}

theorem monotone (a : Fin n → ↥T) (b : Fin n → outside p T I) (r : outside p T I) :
    Monotone (level a b r) := by
  rintro k l h i (hi | hi | ⟨hi,hs⟩ | ⟨j,hj,he⟩)
  · exact Or.inl hi
  · exact Or.inr (.inl hi)
  · exact Or.inr (.inr (.inl ⟨hi,fun j hj ↦ hs j (h.trans hj)⟩))
  exact Or.inr (.inr (.inr ⟨j,hj.trans_le h,he⟩))

theorem enters (hs : Stair E a b r) (j : Fin n) :
    (b j).val ∈ level a b r (j.val+1) \ level a b r j.val := by
  refine ⟨Or.inr (.inr (.inr ⟨j,Nat.lt_succ_self _,rfl⟩)),?_⟩
  rintro (hi | hi | ⟨hi,_⟩ | ⟨i,hi,he⟩)
  · exact (b j).property.2 hi
  · exact hs.last j (Subtype.ext hi)
  · exact (b j).property.1 hi
  exact (ne_of_lt hi) (congrArg Fin.val (hs.cols (Subtype.ext he)))

theorem fiber_enters (ht : Table U p T f I E) (hs : Stair E a b r) (j : Fin n)
    {i : ι} (hi : i ∈ fiber p (a j).val) :
    i ∈ level a b r (j.val+1) \ level a b r j.val := by
  have hm : i ∈ region p T := by
    change p i ∈ T
    rw [show p i = (a j).val from hi]
    exact (a j).property
  refine ⟨Or.inr (.inr (.inl ⟨hm,?_⟩)),?_⟩
  · intro l hl he
    have hj : j = l := hs.rows (Subtype.ext ((Eq.symm hi).trans he))
    omega
  rintro (hx | rfl | ⟨_,h⟩ | ⟨k,_,rfl⟩)
  · exact ht.ext hx hm
  · exact r.property.1 hm
  · exact h j le_rfl hi
  exact (b k).property.1 hm

def reading (ht : Table U p T f I E) (hs : Stair E a b r) (j : Fin n) :
    ↥(fiber p (a j).val) ⊕ Unit → ↥(level a b r (j.val+1) \ level a b r j.val)
  | .inl i => ⟨i.val,fiber_enters ht hs j i.property⟩
  | .inr _ => ⟨(b j).val,enters hs j⟩

end GroupOptimization.GeneralDeltaIP.Block.Chain
