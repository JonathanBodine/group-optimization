module

public import GroupOptimization.Local.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A nonadditive label table

Paper I, Proposition C.5. We check conservation of labels directly on the four patterns. The obstruction to an
additive realization is proved on an arbitrary ring family, allowing extra
ground elements and even general modular valuations.
-/

@[expose] public section

namespace GroupOptimization.Positive.Local.Flow

open Finset

/-- Entry of the zero-price table. -/
def labels : Bool → Bool → Finset (ZMod 3)
  | false, false => {0, 1}
  | false, true => {0}
  | true, false => {0, 2}
  | true, true => {0, 1}

/-- With zero arc costs and zero penalties, uncrossing needs only label conservation. -/
theorem uncross : ∀ x y z t : Bool, ∀ a ∈ labels x y, ∀ b ∈ labels z t,
    ∃ c ∈ labels (x && z) (y && t), ∃ d ∈ labels (x || z) (y || t), c + d = a + b := by
  decide

/-- A relation includes both the restriction on all attainable labels and
the existence of a realization of each advertised entry. -/
def Realizes {V : Type*} [DecidableEq V] (L : Finset (Finset V)) (x y : V)
    (a : Finset V → ZMod 3) : Prop :=
  ∀ i j g, g ∈ labels i j ↔ ∃ X ∈ L, decide (x ∈ X) = i ∧ decide (y ∈ X) = j ∧ a X = g

private def other (a : ZMod 3) := if a = 0 then (0 : ZMod 3) else 1

private theorem meet_entry : ∀ i ∈ labels true false, ∀ u ∈ labels false false,
    ∀ v ∈ labels true true, u + v = i + 0 → u = other i := by
  decide

private theorem excluded : ∀ i ∈ labels true false, ∀ j ∈ labels true false,
    ∀ t ∈ labels true false, i + j = 0 + 2 → other i + t ≠ i + other j := by
  decide

variable {V : Type*} [DecidableEq V] {L : Finset (Finset V)} {x y : V}
variable {a : Finset V → ZMod 3}

private theorem entry (h : Realizes L x y a) {X} (hx : X ∈ L) :
    a X ∈ labels (decide (x ∈ X)) (decide (y ∈ X)) :=
  (h _ _ _).mpr ⟨X, hx, rfl, rfl, rfl⟩

/-- No auxiliary ground elements, offsets or modular labels on a ring family
can realize this table additively. -/
theorem obstruction (hL : UnionInterClosed L) (ha : Modular L a) : ¬ Realizes L x y a := by
  intro h
  obtain ⟨A, hA, hAx, hAy, ha0⟩ := (h true false 0).mp (by decide)
  obtain ⟨C, hC, hCx, hCy, hc2⟩ := (h true false 2).mp (by decide)
  obtain ⟨B, hB, hBx, hBy, hb0⟩ := (h false true 0).mp (by decide)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hAx hAy hCx hCy hBx hBy
  let U := A ∩ C
  let W := A ∪ C
  have hu : U ∈ L := hL.inter hA hC
  have hw : W ∈ L := hL.union hA hC
  have comp : U ⊆ W := inter_subset_left.trans subset_union_left
  have sum : a U + a W = 0 + 2 := by rw [ha hA hC, ha0, hc2]
  have split {X} (hx : X ∈ L) (h₁ : x ∈ X) (h₂ : y ∉ X) :
      a X ∈ labels true false ∧ a (X ∩ B) = other (a X) := by
    have hi : a X ∈ labels true false := by simpa [h₁, h₂] using entry h hx
    refine ⟨hi, meet_entry _ hi _ ?_ (a (X ∪ B)) ?_ ?_⟩
    · simpa [hBx, h₂] using entry h (hL.inter hx hB)
    · simpa [h₁, hBy] using entry h (hL.union hx hB)
    · rw [ha hx hB, hb0]
  have hxU : x ∈ U := mem_inter.mpr ⟨hAx, hCx⟩
  have hyW : y ∉ W := by simp [W, hAy, hCy]
  obtain ⟨iu, eu⟩ := split hu hxU (fun hy ↦ hyW (comp hy))
  obtain ⟨iw, ew⟩ := split hw (comp hxU) hyW
  have hz := hL.inter hw hB
  have it : a (U ∪ (W ∩ B)) ∈ labels true false := by
    have hyU : y ∉ U := fun hy ↦ hyW (comp hy)
    simpa [hxU, hyW, hyU] using entry h (hL.union hu hz)
  apply excluded _ iu _ iw _ it sum
  have he := ha hu hz
  rw [← inter_assoc, inter_eq_left.mpr comp, eu, ew] at he
  exact he

theorem no_additive (hL : UnionInterClosed L) (x y : V) (offset : ZMod 3) (weight : V → ZMod 3) :
    ¬ Realizes L x y (fun X ↦ offset + ∑ v ∈ X, weight v) :=
  obstruction hL (offset_modular L offset weight)

end GroupOptimization.Positive.Local.Flow
