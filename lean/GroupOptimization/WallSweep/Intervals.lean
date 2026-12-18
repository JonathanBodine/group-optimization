module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Choose

/-!
# Scanning least contact times in Paper II, Lemma C.2

A row has distinct marks in different columns. End the current interval
as soon as over 2r columns have marks on u rows in it, processing ties
together. At most z columns can qualify at the last value. After d steps
either all d intervals have enough columns or all marks are covered.
-/

@[expose] public section

namespace GroupOptimization.WallBridge.Sweep

open Finset

variable {z n d : ℕ}

/-- The row marks of a column lying in the interval (a,b]. -/
def rows (f : Fin z → Fin n → ℤ) (j : Fin n) (a b : ℤ) :=
  univ.filter fun i ↦ a < f i j ∧ f i j ≤ b

def qualified (f : Fin z → Fin n → ℤ) (u : ℕ) (a b : ℤ) :=
  univ.filter fun j ↦ u ≤ (rows f j a b).card

theorem mem_rows {f : Fin z → Fin n → ℤ} {i : Fin z} {j : Fin n} {a b : ℤ} :
    i ∈ rows f j a b ↔ a < f i j ∧ f i j ≤ b := by simp [rows]

theorem mem_qualified {f : Fin z → Fin n → ℤ} {u : ℕ} {j : Fin n} {a b : ℤ} :
    j ∈ qualified f u a b ↔ u ≤ (rows f j a b).card := by simp [qualified]

/-- At the last value b at most one new column per row can qualify. -/
theorem last_value (f : Fin z → Fin n → ℤ) (inj : ∀ i, Function.Injective (f i))
    (u : ℕ) (a b : ℤ) :
    (qualified f u a b).card ≤ (qualified f u a (b-1)).card + z := by
  let G (i : Fin z) := univ.filter fun j ↦ f i j = b
  have small i : (G i).card ≤ 1 := card_le_one.mpr fun _ hx _ hy ↦
    inj i (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
  have sz : (univ.biUnion G).card ≤ z := by
    simpa using card_biUnion_le_card_mul univ G 1 (fun i _ ↦ small i)
  refine (card_le_card ?_).trans ((card_union_le ..).trans (Nat.add_le_add_left sz _))
  intro j hj
  by_cases h : j ∈ univ.biUnion G
  · exact mem_union_right _ h
  refine mem_union_left _ (mem_qualified.mpr ((mem_qualified.mp hj).trans (card_le_card ?_)))
  intro i hi
  have ne : f i j ≠ b := fun e ↦ h (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  obtain ⟨lt,le⟩ := mem_rows.mp hi
  exact mem_rows.mpr ⟨lt,by omega⟩

private theorem next (f : Fin z → Fin n → ℤ) (inj : ∀ i, Function.Injective (f i))
    (u r : ℕ) (hu : 0 < u) (a m : ℤ) (ha : a ≤ m) :
    ∃ b : ℤ, a ≤ b ∧ b ≤ m ∧ (qualified f u a b).card ≤ 2*r+z ∧
      (2*r < (qualified f u a b).card ∨ b = m) := by
  let C := (Icc a m).filter fun b ↦ 2*r < (qualified f u a b).card
  by_cases h : C.Nonempty
  · let b := C.min' h
    obtain ⟨hb,hc⟩ := mem_filter.mp (show b ∈ C from C.min'_mem _)
    obtain ⟨ge,le⟩ := mem_Icc.mp hb
    refine ⟨b,ge,le,?_,.inl hc⟩
    by_cases eq : b = a
    · have e (j) : rows f j a b = ∅ := by
        ext i
        rw [mem_rows]
        simp [eq]
      have hq : qualified f u a b = ∅ := by
        ext j
        simp [mem_qualified,e,hu.ne']
      rw [hq,card_empty]
      exact Nat.zero_le _
    apply (last_value f inj u a b).trans
    refine Nat.add_le_add_right (le_of_not_gt ?_) _
    exact fun gt ↦ (show b ≤ b-1 from C.min'_le _
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,gt⟩)) |>.not_gt (by omega)
  refine ⟨m,ha,le_rfl,?_,.inr rfl⟩
  exact le_trans (le_of_not_gt fun gt ↦
    h ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,le_rfl⟩,gt⟩⟩) (Nat.le_add_right _ _)


/-- The intervals are disjoint, in increasing order. Empty intervals
are permitted after the last mark has been processed. -/
def Separated (a b : Fin d → ℤ) :=
  ∀ i j, i < j → b i ≤ a j

private theorem run (f : Fin z → Fin n → ℤ) (inj : ∀ i, Function.Injective (f i))
    (u r : ℕ) (hu : 0 < u) (l m : ℤ) (hl : l ≤ m) (d : ℕ) :
    ∃ a b : Fin d → ℤ, (∀ i, l ≤ a i) ∧ Separated a b ∧
      (∀ i, (qualified f u (a i) (b i)).card ≤ 2*r+z) ∧
      ((∀ i, 2*r < (qualified f u (a i) (b i)).card) ∨
       ∀ x : ℤ, l < x → x ≤ m → ∃ i, a i < x ∧ x ≤ b i) := by
  induction d generalizing l with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,.inl ?_⟩
    exact fun i ↦ i.elim0
  | succ d ih =>
    obtain ⟨t,lt,le,small,full⟩ := next f inj u r hu l m hl
    obtain ⟨a,b,above,order,few,h⟩ := ih t le
    refine ⟨Fin.cons l a,Fin.cons t b,?_,?_,?_,?_⟩
    · exact Fin.cases (by simp) fun i ↦ by simpa using lt.trans (above i)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
      · exact above _
      · exact order _ _
    · exact Fin.cases (by simpa using small) fun i ↦ by simpa using few i
    rcases full with h₁|h₁
    · rcases h with h₂|h₂
      · exact .inl (Fin.cases (by simpa using h₁) fun i ↦ by simpa using h₂ i)
      right
      intro x hx hy
      by_cases hm : x ≤ t
      · exact ⟨0,by simpa using And.intro hx hm⟩
      obtain ⟨i,hi⟩ := h₂ x (lt_of_not_ge hm) hy
      exact ⟨i.succ,by simpa using hi⟩
    right
    intro x hx hy
    exact ⟨0,by simpa [h₁] using And.intro hx hy⟩

/-- Sweep a prescribed number d of intervals. The upper bound for the
number of qualifying columns holds regardless of the chosen alternative. -/
theorem intervals (f : Fin z → Fin n → ℤ) (inj : ∀ i, Function.Injective (f i))
    (u r : ℕ) (hu : 0 < u) (d : ℕ) :
    ∃ a b : Fin d → ℤ, Separated a b ∧
      (∀ i, (qualified f u (a i) (b i)).card ≤ 2*r+z) ∧
      ((∀ i, 2*r < (qualified f u (a i) (b i)).card) ∨
       ∀ j i, ∃ k, a k < f i j ∧ f i j ≤ b k) := by
  let F (p : Fin z × Fin n) := f p.1 p.2
  obtain ⟨l,low⟩ := (Set.finite_range F).bddBelow
  obtain ⟨m,high⟩ := (Set.finite_range F).bddAbove
  obtain ⟨a,b,_,sep,count,h⟩ := run f inj u r hu (l-1) (max l m) (by omega) d
  refine ⟨a,b,sep,count,h.imp_right fun cover j i ↦ ?_⟩
  have lo : l ≤ f i j := low (Set.mem_range_self (f := F) (i,j))
  have hi : f i j ≤ m := high (Set.mem_range_self (f := F) (i,j))
  exact cover (f i j) (by omega) (by omega)

end GroupOptimization.WallBridge.Sweep
