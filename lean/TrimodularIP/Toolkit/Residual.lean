import TrimodularIP.Toolkit.Step

/-! # Iterating a conforming step in a TU kernel -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

open Circuits Representatives Sites
variable {p : Fin n} {w r q : Vec ℤ n}

def count (z : Vec ℤ n) := (univ.filter fun i ↦ z i ≠ 0).card

theorem count_zero : count z = 0 ↔ z = 0 := by
  simp [count,funext_iff]

theorem progress (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) :
    let w := after z (extract ht hz)
    Conforms (realVec w) (realVec z) ∧ (∀ i, |w i| ≤ |z i|) ∧
      count w ≤ count z - 1 := by
  by_cases hn : z ≠ 0
  · obtain ⟨hq,hc⟩ := extract_spec ht hz hn
    obtain ⟨_,ha,hb,i,hi,hi'⟩ := peel_entries ht hq hc
    refine ⟨ha,hb,Nat.le_sub_one_of_lt (card_lt_card ⟨?_,?_⟩)⟩
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ j,fun h ↦ (mem_filter.mp hj).2
        (abs_nonpos_iff.mp ((hb j).trans (by simp [h])))⟩
    exact fun hs ↦ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,hi⟩))).2 hi'
  have he : z = 0 := not_ne_iff.mp hn
  simp [extract,after,he,Conforms.refl,count]

variable (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0)

def advance (w : {v // A *ᵥ v = 0}) : {v // A *ᵥ v = 0} :=
  ⟨after w.val (extract ht w.property),by
    rw [after,mulVec_sub,mulVec_smul,w.property,extract_null,smul_zero,sub_zero]⟩

def residual : ℕ → {v // A *ᵥ v = 0}
  | 0 => ⟨z,hz⟩
  | k+1 => advance ht (residual k)

theorem residual_bounds (k : ℕ) :
    let w := (residual ht hz k).val
    Conforms (realVec w) (realVec z) ∧ (∀ i, |w i| ≤ |z i|) ∧ count w ≤ n - k := by
  induction k with
  | zero =>
    exact ⟨Conforms.refl _,fun _ ↦ le_rfl,by
      exact (card_filter_le _ _).trans (by simp)⟩
  | succ k ih =>
    obtain ⟨hc,hb,hn⟩ := ih
    obtain ⟨hc',hb',hn'⟩ := progress ht (residual ht hz k).property
    exact ⟨hc'.trans hc,fun i ↦ (hb' i).trans (hb i), hn'.trans (by omega)⟩

def directions : Mat ℤ n n :=
  Matrix.of fun i ↦ extract ht (residual ht hz i.val).property

def coefficients : Vec ℤ n :=
  fun i ↦ amount (residual ht hz i.val).val (directions ht hz i)

theorem expansion :
    ∑ i, coefficients ht hz i • directions ht hz i = z := by
  let f := fun i ↦ (residual ht hz i).val
  have he : ∀ i : Fin n, coefficients ht hz i • directions ht hz i =
      f i.val - f (i.val + 1) := by
    intro i
    change _ = f i.val - (f i.val - coefficients ht hz i • directions ht hz i)
    rw [sub_sub_cancel]
  have hn : f n = 0 :=
    count_zero.mp (Nat.eq_zero_of_le_zero (by simpa [f] using (residual_bounds ht hz n).2.2))
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f i - f (i+1)) n,Finset.sum_range_sub',hn,sub_zero]
  rfl

theorem terms (i : Fin n) :
    (coefficients ht hz i = 0 ∧ directions ht hz i = 0) ∨
    (0 < coefficients ht hz i ∧ Circuits.Circuit (null A) (directions ht hz i) ∧
      Conforms (realVec (directions ht hz i)) (realVec z)) := by
  let w := residual ht hz i.val
  by_cases hn : w.val ≠ 0
  · obtain ⟨hq,hc⟩ := extract_spec ht w.property hn
    exact .inr ⟨(peel_entries ht hq hc).1,hq,hc.trans (residual_bounds ht hz i.val).1⟩
  have he : directions ht hz i = 0 := by
    change extract ht w.property = 0
    rw [extract,dite_eq_right hn]
  exact .inl ⟨by simp [coefficients,he,amount],he⟩

end GroupOptimization.TrimodularIP.Toolkit
