module

public import GroupOptimization.Minimization.Levels

/-!
# A single-layer inequality

For each j the new level after inserting X is the union of the old level
and the part of X present at level j−1. Submodularity telescopes over j.
Consequently even an unordered collection of layers realizes a potential
whose objective is no larger than the sum of the displayed layer charges.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

open Finset

private theorem telescope (g : ℤ → ℚ) {a b : ℤ} (h : a < b) :
    (∑ j ∈ Ioc a b, (g (j - 1) - g j)) = g a - g b := by
  have h1 : (∑ j ∈ Ioc a b, g (j - 1)) = ∑ j ∈ insert a (Ioc a (b - 1)), g j := by
    apply sum_equiv (Equiv.subRight 1)
    · intro j
      simp only [mem_Ioc, mem_insert, Equiv.subRight_apply]
      omega
    · exact fun _ _ ↦ rfl
  have h2 : Ioc a b = insert b (Ioc a (b - 1)) := by
    ext j
    simp only [mem_Ioc, mem_insert]
    omega
  rw [sum_sub_distrib, h1, h2, sum_insert (by simp), sum_insert (by simp)]
  abel

variable {V ι : Type*} [DecidableEq V] [Fintype V]
variable {A : List (V × V)} {X : Finset V} {o : V}
variable {f : Finset V → ℚ} {z w : V → ℤ} {lo hi : ℤ}

omit [Fintype V] [DecidableEq V] in
theorem Respects.add (hz : Respects A z) (hw : Respects A w) : Respects A (z + w) :=
  fun a ha ↦ add_le_add (hz a ha) (hw a ha)

theorem level_add (z : V → ℤ) (X : Finset V) (j : ℤ) :
    level (z + ind X) j = level z j ∪ (X ∩ level z (j - 1)) := by
  ext v
  by_cases h : v ∈ X <;> simp [ind, h]
  omega

theorem cost_step (hf : SubmodularOn (domain A).family f) (hz : Respects A z)
    (hx : X ∈ (domain A).family) (o : V) (j : ℤ) :
    charge o f (level (z + ind X) j) ≤ charge o f (level z j) +
      (charge o f (X ∩ level z (j - 1)) - charge o f (X ∩ level z j)) := by
  have h := charge_submodular o hf (hz.level_mem j)
    ((domain A).ring.inter hx (hz.level_mem (j - 1)))
  have he : level z j ∩ (X ∩ level z (j - 1)) = X ∩ level z j := by
    ext v
    simp only [mem_inter, mem_level]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by omega⟩⟩
  rw [he] at h
  rw [level_add]
  linarith

theorem cost_insert (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    (hz : Respects A z) (hx : X ∈ (domain A).family) (o : V) :
    cost o f (z + ind X) ≤ cost o f z + charge o f X := by
  obtain ⟨a, b, hb⟩ := bounds o z
  have hs : Bounds (z + ind X) a (b + 1) := by
    intro v
    have := hb v
    by_cases h : v ∈ X <;> simp only [Pi.add_apply, ind, h] <;> split_ifs <;> omega
  have hz' : Bounds z a (b + 1) := fun v ↦ ⟨(hb v).1, by have := hb v; omega⟩
  rw [hs.cost_sum o h0, hz'.cost_sum o h0]
  apply le_trans (sum_le_sum (s := Ioc a (b + 1)) (fun j _ ↦ cost_step hf hz hx o j))
  rw [sum_add_distrib]
  have ht := telescope (fun j ↦ charge o f (X ∩ level z j))
    (show a < b + 1 by have := hb o; omega)
  rw [ht, hb.low le_rfl, hb.high (show b < b + 1 by omega), inter_univ, inter_empty,
    charge_empty o h0, sub_zero]

/-- Subtracting the anchor coordinate shifts all levels without affecting the sum. -/
theorem cost_add_layer (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    (hz : Respects A z) (hx : X ∈ (domain A).family) (o : V) :
    cost o f (z + layer o X) ≤ cost o f z + charge o f X := by
  have he : z + layer o X = fun v ↦ (z + ind X) v - ind X o := by
    funext v
    simp [layer, add_sub_assoc]
  rw [he, constant_shift]
  exact cost_insert hf h0 hz hx o

variable {s : Finset ι} {xs : ι → Finset V}

/-- Realize arbitrary, possibly overlapping closed sets as a single potential. -/
def realize (o : V) (s : Finset ι) (xs : ι → Finset V) :=
  ∑ i ∈ s, layer o (xs i)

omit [Fintype V] in
@[simp] theorem realize_anchor (o : V) (s : Finset ι) (xs : ι → Finset V) :
    realize o s xs o = 0 := by
  rw [realize, Finset.sum_apply]
  simp

theorem realize_respects (h : ∀ i ∈ s, xs i ∈ (domain A).family) (o : V) :
    Respects A (realize o s xs) := by
  intro a ha
  rw [realize, Finset.sum_apply, Finset.sum_apply]
  exact sum_le_sum fun i hi ↦ layer_respects o (h i hi) a ha

/-- Range at most k, written pairwise to avoid a choice of maximizing vertices. -/
def Span (z : V → ℤ) (k : ℕ) : Prop := ∀ u v, z u - z v ≤ k

omit [Fintype V] in
theorem realize_span (o : V) (s : Finset ι) (xs : ι → Finset V) :
    Span (realize o s xs) s.card := by
  intro u v
  rw [realize, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℤ) := by
      apply sum_le_sum
      intro i _
      simp only [layer, ind]
      split_ifs <;> omega
    _ = _ := by simp

theorem cost_realize (hf : SubmodularOn (domain A).family f) (h0 : f ∅ = 0)
    (h : ∀ i ∈ s, xs i ∈ (domain A).family) (o : V) :
    cost o f (realize o s xs) ≤ ∑ i ∈ s, charge o f (xs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realize, cost_zero o h0]
  | @insert i s hi ih =>
    have ht : ∀ j ∈ s, xs j ∈ (domain A).family := fun _ hj ↦ h _ (mem_insert_of_mem hj)
    have hx := h i (mem_insert_self ..)
    rw [realize, sum_insert hi, add_comm, sum_insert hi, add_comm (charge o f (xs i))]
    exact (cost_add_layer hf h0 (realize_respects ht o) hx o).trans (add_le_add_left (ih ht) _)

end GroupOptimization.GroupSFM.Height
