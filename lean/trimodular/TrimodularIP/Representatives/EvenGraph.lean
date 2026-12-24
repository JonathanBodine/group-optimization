import TrimodularIP.Representatives.Shortcuts

/-! # Signing independent witnesses by dual TU rounding

Instead of computing a determinant of a signed cycle, round the half row
on the appended graph. Integrality is needed only over the restriction to
the union of circuit witnesses on distinct ordinary components.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {a b d : κ} {i j : ι} {h q r : ι → ℤ} {p : ℕ}
  {B D : Set ι} {A : Finset (ι → ℤ)} {c : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {s t u z : ℤ}

def Apart (V : Submodule ℝ (ι → ℝ)) (A : Finset (ι → ℤ)) : Prop :=
  ∀ q ∈ A, ∀ r ∈ A, q ≠ r → ∀ i, q i ≠ 0 → ∀ j, r j ≠ 0 → j ∉ piece V i

theorem Apart.subset (ha : Apart V A) (hq : Circuit V q) (hs : support q ⊆ blocks A) :
    ∃ r ∈ A, support q ⊆ support r := by
  obtain ⟨i, hi⟩ := exists_coord hq.elementary.ne
  have hi' : q i ≠ 0 := by simpa using hi
  obtain ⟨r, hr, hir⟩ := hs hi'
  refine ⟨r,hr,fun j hj ↦ ?_⟩
  obtain ⟨u,hu,hju⟩ := hs hj
  by_cases he : r = u
  · exact he.symm ▸ hju
  exact (ha r hr u hu he i hir j hju ⟨q,hq,hi',hj⟩).elim

theorem twoSum (hab : a ≠ b) (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ q ≠ 0)
    (hm : markCount F q ≤ 2) (σ : κ → ℤ) :
    ∑ j, σ j * (F j ⬝ᵥ q) = σ a * (F a ⬝ᵥ q) + σ b * (F b ⬝ᵥ q) := by
  rw [← sum_pair (f := fun j ↦ σ j * (F j ⬝ᵥ q)) hab]
  exact (sum_subset (subset_univ _) (fun j _ hj ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hj
    rw [markCount_other hab ha hb hm hj.1 hj.2,mul_zero])).symm

theorem Witness.even (e : Witness V F a b z q) (hg : UnitSpace (graph V F))
    (hm : markCount F q ≤ 2) : (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q := by
  have ht := twoSum e.distinct e.left e.right hm (fun _ ↦ 1)
  simp only [one_mul] at ht
  have ha := formSign hg e.circ e.left
  have hb := formSign hg e.circ e.right
  omega

theorem Witness.signed (e : Witness V F a b z q) (hg : UnitSpace (graph V F))
    (hm : markCount F q ≤ 2) {σ : κ → ℤ} (hs : ∀ j, IsSign (σ j)) :
    (∑ j, σ j * (F j ⬝ᵥ q)) = 0 ↔ σ a * σ b = z := by
  rw [twoSum e.distinct e.left e.right hm, e.ratio]
  rcases formSign hg e.circ e.left with ha|ha <;>
    rcases formSign hg e.circ e.right with hb|hb <;>
      rcases hs a with hx|hx <;> rcases hs b with hy|hy <;> rw [ha,hb,hx,hy] <;> decide

theorem evenGraph (hg : UnitSpace (graph V F))
    (he : ∀ q : ι → ℤ, realVec q ∈ V → (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q) :
    ∃ σ : κ → ℤ, (∀ j, IsSign (σ j)) ∧
      ∀ q : ι → ℤ, realVec q ∈ V → ∑ j, σ j * (F j ⬝ᵥ q) = 0 := by
  let y : ι ⊕ κ → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1/2)
  have dot (q : ι → ℤ) :
      y ⬝ᵥ realVec (graphVec F q) = ((∑ j, F j ⬝ᵥ q : ℤ) : ℝ) / 2 := by
    simp [dotProduct,Fintype.sum_sum_type,y,div_eq_mul_inv,mul_comm,mul_sum]
  have hi : IntegralOn (graph V F) y := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := graph_lattice hv
    obtain ⟨k,hk⟩ := he _ hq
    exact ⟨k, by rw [dot,hk]; push_cast; ring⟩
  obtain ⟨u,hu,hbox,_⟩ := round_integral hg hg.dual hi 0
  have hz (i : ι) : u (.inl i) = 0 := by
    have := hbox (.inl i)
    simp [y] at this
    omega
  refine ⟨fun j ↦ 2 * u (.inr j) - 1, fun j ↦ ?_, fun q hq ↦ ?_⟩
  · have hh := hbox (.inr j)
    have hlo : 0 ≤ u (.inr j) := (Int.floor_nonneg.mpr (by norm_num [y])).trans hh.1
    have hhi : u (.inr j) ≤ 1 := hh.2.trans (Int.ceil_le.mpr (by norm_num [y]))
    dsimp only [IsSign]
    omega
  · have hh := hu (realVec (graphVec F q)) (by rw [real_graphVec]; exact graphMap_mem F hq)
    rw [realVec_dot,dot,eq_div_iff (by norm_num : (2:ℝ) ≠ 0)] at hh
    have hi' : u ⬝ᵥ graphVec F q * 2 = ∑ j, F j ⬝ᵥ q := by exact_mod_cast hh
    rw [dotProduct, Fintype.sum_sum_type] at hi'
    simp only [hz, zero_mul, sum_const_zero, zero_add, graphVec_inr] at hi'
    simp only [sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    rw [mul_comm, hi', sub_self]

theorem Apart.even (ha : Apart V A) (hv : UnitSpace V) (hc : ∀ q ∈ A, Circuit V q)
    (he : ∀ q ∈ A, (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q) :
    ∀ q : ι → ℤ, realVec q ∈ inside V (blocks A) → (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q := by
  let G : AddSubgroup (ι → ℤ) := {
    carrier := {q | (2 : ℤ) ∣ ∑ j, F j ⬝ᵥ q}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq,dotProduct_add,sum_add_distrib] at *
      exact dvd_add hx hy
    neg_mem' := by
      intro x hx
      simp only [Set.mem_ofPred_eq,dotProduct_neg,sum_neg_distrib,dvd_neg] at *
      exact hx }
  intro q hq
  apply fromConformal (unit_inside hv _) hq (G := G)
  intro v hvc _
  have hm := mem_inside.mp hvc.elementary.mem
  obtain ⟨r,hr,hs⟩ := ha.subset (circuit_inside hvc) (by simpa using hm.2)
  obtain ⟨t,rfl⟩ := integerMultiple hv (hc _ hr) hm.1 hs
  exact G.zsmul_mem (he _ hr) t

end GroupOptimization.TrimodularIP.Representatives
