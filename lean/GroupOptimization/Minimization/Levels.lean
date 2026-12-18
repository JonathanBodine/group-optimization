module

public import GroupOptimization.Minimization.Implications
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Int.Interval

/-!
# Integer potentials as sums of anchored layers

Paper I, §5 and Appendix B. Subtracting the indicator of the anchor
times f(V) makes the level cost zero at both constant level sets. Thus
the level sum is translation invariant. At an anchored potential this
is the Lovász extension in the manuscript, including the term at level zero.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {A : List (V × V)} {X Y : Finset V} {o : V}
variable {f : Finset V → ℚ} {z : V → ℤ} {lo hi : ℤ}

/-- The implications alone impose no requirements on individual vertices. -/
def domain (A : List (V × V)) : Presentation V := ⟨false, ∅, ∅, A⟩

@[simp] theorem mem_domain :
    X ∈ (domain A).family ↔ ∀ a ∈ A, a.1 ∈ X → a.2 ∈ X := by
  simp [domain, Presentation.Closed]

@[simp] theorem empty_mem (A : List (V × V)) : ∅ ∈ (domain A).family := by
  rw [mem_domain]; simp

@[simp] theorem univ_mem (A : List (V × V)) : univ ∈ (domain A).family := by
  rw [mem_domain]; simp

def Respects (A : List (V × V)) (z : V → ℤ) : Prop :=
  ∀ a ∈ A, z a.1 ≤ z a.2

def level (z : V → ℤ) (j : ℤ) := univ.filter fun v ↦ j ≤ z v

omit [DecidableEq V] in
@[simp] theorem mem_level {j : ℤ} {v : V} : v ∈ level z j ↔ j ≤ z v := by simp [level]

theorem Respects.level_mem (h : Respects A z) (j : ℤ) : level z j ∈ (domain A).family :=
  mem_domain.mpr fun a ha hv ↦ mem_level.mpr ((mem_level.mp hv).trans (h a ha))

def ind (X : Finset V) (v : V) : ℤ := if v ∈ X then 1 else 0

def layer (o : V) (X : Finset V) : V → ℤ := fun v ↦ ind X v - ind X o

omit [Fintype V] in
@[simp] theorem anchored (o : V) (X) : layer o X o = 0 := by simp [layer]

theorem layer_respects (o : V) (hx : X ∈ (domain A).family) : Respects A (layer o X) := by
  intro a ha
  unfold layer
  apply sub_le_sub_right
  by_cases h : a.1 ∈ X
  · simp [ind, h, mem_domain.mp hx a ha h]
  · simp [ind, h]; split <;> decide

/-- Normalize each level by the anchor. -/
def charge (o : V) (f : Finset V → ℚ) (X : Finset V) :=
  f X - if o ∈ X then f univ else 0

@[simp] theorem charge_univ (o : V) (f : Finset V → ℚ) : charge o f univ = 0 := by
  simp [charge]

@[simp] theorem charge_empty (o : V) (h0 : f ∅ = 0) : charge o f ∅ = 0 := by
  simp [charge, h0]

theorem charge_submodular (o : V) {L : Finset (Finset V)} (hf : SubmodularOn L f) :
    SubmodularOn L (charge o f) := by
  intro X Y hx hy
  have h := hf hx hy
  by_cases ha : o ∈ X <;> by_cases hb : o ∈ Y <;> simp [charge, ha, hb] <;> linarith

/-- The two cases distinguish strictly positive from nonpositive levels. -/
noncomputable def extension (f : Finset V → ℚ) (z : V → ℤ) :=
  ∑ᶠ j : ℤ, if 0 < j then f (level z j) else f (level z j) - f univ

noncomputable def cost (o : V) (f : Finset V → ℚ) (z : V → ℤ) :=
  ∑ᶠ j : ℤ, charge o f (level z j)

theorem cost_eq (h : z o = 0) (f : Finset V → ℚ) : cost o f z = extension f z := by
  unfold cost extension
  congr 1
  funext j
  by_cases hj : 0 < j
  · simp [charge, h, hj, not_le_of_gt hj]
  · simp [charge, h, hj, le_of_not_gt hj]

theorem constant_shift (o : V) (f : Finset V → ℚ) (z : V → ℤ) (c : ℤ) :
    cost o f (fun v ↦ z v - c) = cost o f z := by
  have he (j : ℤ) : level (fun v ↦ z v - c) j = level z (j + c) := by
    ext v
    simp [le_sub_iff_add_le]
  simp only [cost, he]
  exact finsum_comp_equiv (Equiv.addRight c) (f := fun j ↦ charge o f (level z j))

/-- A common interval covering the heights, including the anchor. -/
def Bounds (z : V → ℤ) (lo hi : ℤ) : Prop := ∀ v, lo ≤ z v ∧ z v ≤ hi

omit [DecidableEq V] in
theorem bounds (o : V) (z : V → ℤ) : ∃ lo hi, Bounds z lo hi := by
  have hn : (univ : Finset V).Nonempty := ⟨o, mem_univ _⟩
  obtain ⟨i, _, hl⟩ := univ.exists_min_image z hn
  obtain ⟨j, _, hu⟩ := univ.exists_max_image z hn
  exact ⟨z i, z j, fun v ↦ ⟨hl _ (mem_univ _), hu _ (mem_univ _)⟩⟩

omit [DecidableEq V] in
theorem Bounds.low (h : Bounds z lo hi) {j : ℤ} (hj : j ≤ lo) : level z j = univ :=
  eq_univ_of_forall fun v ↦ mem_level.mpr (hj.trans (h v).1)

omit [DecidableEq V] in
theorem Bounds.high (h : Bounds z lo hi) {j : ℤ} (hj : hi < j) : level z j = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun v hv ↦ hj.not_ge ((mem_level.mp hv).trans (h v).2)

theorem Bounds.cost_sum (h : Bounds z lo hi) (o : V) (h0 : f ∅ = 0) :
    cost o f z = ∑ j ∈ Ioc lo hi, charge o f (level z j) := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  apply mem_Ioc.mpr
  change charge o f (level z j) ≠ 0 at hj
  constructor
  · exact lt_of_not_ge fun hu ↦ hj (by rw [h.low hu, charge_univ])
  · exact le_of_not_gt fun hl ↦ hj (by rw [h.high hl, charge_empty o h0])

theorem cost_zero (o : V) (h0 : f ∅ = 0) : cost o f 0 = 0 := by
  have h : Bounds (0 : V → ℤ) 0 0 := fun _ ↦ ⟨le_rfl, le_rfl⟩
  simp [h.cost_sum o h0]

theorem Bounds.count (h : Bounds z lo hi) (v : V) :
    (∑ j ∈ Ioc lo hi, if v ∈ level z j then (1 : ℤ) else 0) = z v - lo := by
  have he : (Ioc lo hi).filter (fun j ↦ v ∈ level z j) = Ioc lo (z v) := by
    ext j
    simp only [mem_filter, mem_Ioc, mem_level]
    have := h v
    omega
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc_of_le _ _ (h v).1]

theorem Bounds.layers (h : Bounds z lo hi) (ho : z o = 0) :
    (∑ j ∈ Ioc lo hi, layer o (level z j)) = z := by
  funext v
  rw [Finset.sum_apply]
  simp only [layer, ind, sum_sub_distrib, h.count, ho]
  omega

end GroupOptimization.GroupSFM.Height
