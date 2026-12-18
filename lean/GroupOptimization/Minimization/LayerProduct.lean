module

public import GroupOptimization.Minimization.LayerBox
public import GroupOptimization.Minimization.AllLabels
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A product ring family for integer potentials

Layer i occupies indices n i through n(i+1)−1. Repeat the implication
list independently in each layer. This product has no nesting or anchor
constraints. The objective is the sum of the anchor-adjusted charges.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

open Finset

variable {n k : ℕ} {A : List (Fin n × Fin n)} {o : Fin n} {f : Finset (Fin n) → ℚ}
variable {G : Type*} [AddCommGroup G] {g : Fin n → G} {r : G}

def pack (i : Fin k) (v : Fin n) : Fin (k * n) := finProdFinEquiv (i,v)

def slice (Y : Finset (Fin (k * n))) (i : Fin k) := univ.filter fun v ↦ pack i v ∈ Y

def stack (x : Fin k → Finset (Fin n)) : Finset (Fin (k * n)) :=
  univ.filter fun j ↦ (finProdFinEquiv.symm j).2 ∈ x (finProdFinEquiv.symm j).1

@[simp] theorem mem_slice {Y : Finset (Fin (k * n))} {i : Fin k} {v : Fin n} :
    v ∈ slice Y i ↔ pack i v ∈ Y := by simp [slice]

@[simp] theorem slice_stack (x : Fin k → Finset (Fin n)) : slice (stack x) = x := by
  funext i
  ext v
  simp only [mem_slice, stack, mem_filter, mem_univ, true_and, pack, Equiv.symm_apply_apply]

theorem slice_union (X Y : Finset (Fin (k*n))) (i : Fin k) :
    slice (X ∪ Y) i = slice X i ∪ slice Y i := by ext; simp

theorem slice_inter (X Y : Finset (Fin (k*n))) (i : Fin k) :
    slice (X ∩ Y) i = slice X i ∩ slice Y i := by ext; simp

def copies (k : ℕ) (A : List (Fin n × Fin n)) : List (Fin (k*n) × Fin (k*n)) :=
  (List.finRange k ×ˢ A).map fun t ↦ (pack t.1 t.2.1, pack t.1 t.2.2)

theorem mem_copies {Y : Finset (Fin (k*n))} :
    Y ∈ (domain (copies k A)).family ↔ ∀ i, slice Y i ∈ (domain A).family := by
  simp only [mem_domain, copies, mem_slice]
  constructor
  · intro h i a ha
    exact h _ (List.mem_map.mpr ⟨(i,a), List.mem_product.mpr ⟨List.mem_finRange i, ha⟩, rfl⟩)
  · intro h e he
    obtain ⟨⟨i,a⟩, ha, rfl⟩ := List.mem_map.mp he
    exact h i a (List.mem_product.mp ha).2

/-- The objective is additive across the copies. -/
def price (k : ℕ) (o : Fin n) (f : Finset (Fin n) → ℚ) (Y : Finset (Fin (k*n))) :=
  ∑ i, charge o f (slice Y i)

theorem price_submodular (k : ℕ) (o : Fin n) (hf : SubmodularOn (domain A).family f) :
    SubmodularOn (domain (copies k A)).family (price k o f) := by
  intro X Y hx hy
  unfold price
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [slice_inter, slice_union]
  exact charge_submodular o hf (mem_copies.mp hx i) (mem_copies.mp hy i)

def copyLabels (k : ℕ) (o : Fin n) (g : Fin n → G) (j : Fin (k*n)) :=
  adjusted o g (finProdFinEquiv.symm j).2

def project (k : ℕ) (o : Fin n) (Y : Finset (Fin (k*n))) : Fin n → ℤ :=
  realize o univ (slice Y)

theorem total_project (k : ℕ) (o : Fin n) (g : Fin n → G) (Y : Finset (Fin (k*n))) :
    total g (project k o Y) = ∑ j ∈ Y, copyLabels k o g j := by
  rw [project, realize, map_sum, ← Fintype.sum_extend_by_zero _ (copyLabels k o g),
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [total_layer, ← Fintype.sum_extend_by_zero]
  simp [copyLabels, pack]

theorem project_span (k : ℕ) (o : Fin n) (Y : Finset (Fin (k*n))) :
    Span (project k o Y) k := by
  simpa [project] using realize_span o univ (slice Y)

variable [DecidableEq G]

def product (k : ℕ) (A : List (Fin n × Fin n)) (o : Fin n) (g : Fin n → G) (r : G) :=
  fiber (domain (copies k A)).family (copyLabels k o g) r

end GroupOptimization.GroupSFM.Height
