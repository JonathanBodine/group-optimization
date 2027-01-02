import TrimodularIP.Toolkit.SplitMatrix

/-! # One integral box call selects a largest next part -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}
open Representatives Sites Circuits RepresentativeCode
variable {p k : ℕ} {S U : Finset (Fin n)}

theorem indicator_bounds (h : S ⊆ U) : 0 ≤ indicator S ∧ indicator S ≤ indicator U := by
  constructor
  · intro i; simp [indicator]; split <;> omega
  intro i
  by_cases hi : i ∈ S
  · simp [indicator,hi,h hi]
  simp [indicator,hi]; split <;> omega

def marked (z : Vec ℤ n) := univ.filter fun i ↦ z i = 1

theorem recover_marked (hl : 0 ≤ z) (hu : z ≤ indicator U) :
    marked z ⊆ U ∧ indicator (marked z) = z := by
  constructor
  · intro i hi
    have hi' : z i = 1 := (mem_filter.mp hi).2
    by_contra hn
    have := hu i
    simp [indicator,hn,hi'] at this
  ext i
  have : z i ≤ 1 := (hu i).trans (by simp [indicator]; split <;> omega)
  have hl' : 0 ≤ z i := hl i
  simp only [indicator,marked,mem_filter,mem_univ,true_and]
  split <;> omega

theorem indicator_dot (h : S ⊆ U) : indicator U ⬝ᵥ indicator S = (S.card : ℤ) := by
  rw [dotProduct,← sum_subset (subset_univ S) (by
    intro i _ hi; simp [indicator,hi])]
  exact (sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun i hi ↦ by
    simp [indicator,hi,h hi]).trans (by simp)

namespace SplitInput
variable (H : SplitInput A S p) (h : Balance A S p k U) (hk : 0 < k)

include H

theorem witness {W : Finset (Fin n)} (hw : W ⊆ U) (he : Balance A S p 1 W) :
    InBox (tests H.tu) H.target H.target 0 (indicator U) (indicator W) := by
  have e := H.balance_iff.mpr he
  exact ⟨(indicator_bounds hw).1,(indicator_bounds hw).2,e.ge,e.le⟩

include h hk

theorem feasible :
    (boundedActivities (K := ℚ) (tests H.tu) H.target H.target 0 (indicator U)).Nonempty := by
  obtain ⟨W,hw,he⟩ := H.exists_part h hk
  exact ⟨_,box_int_iff.mpr (H.witness hw he)⟩

def point := optimum (tests_tu H.tu) (H.feasible h hk) (indicator U)

def part := marked (H.point h hk)

theorem part_spec : H.part h hk ⊆ U ∧ Balance A S p 1 (H.part h hk) ∧
    (k = 1 → H.part h hk = U) := by
  have ho : BestBox (tests H.tu) H.target H.target 0 (indicator U) (indicator U)
      (H.point h hk) := optimum_spec _ _ _
  obtain ⟨hs,he⟩ := recover_marked ho.1.1 ho.1.2.1
  refine ⟨hs,H.balance_iff.mp ?_,?_⟩
  · rw [part,he]
    exact le_antisymm ho.1.2.2.2 ho.1.2.2.1
  intro e
  apply eq_of_subset_of_card_le hs
  have hb : Balance A S p 1 U := e ▸ h
  have hf := ho.2 _ (H.witness subset_rfl hb)
  rw [← he,indicator_dot subset_rfl,indicator_dot hs] at hf
  exact_mod_cast hf

theorem next_spec : Balance A S p (k - 1) (U \ H.part h hk) := by
  intro x hx
  obtain ⟨hs,he,_⟩ := H.part_spec h hk
  have ht := sum_sdiff hs (f := x)
  rw [h x hx,he x hx,Nat.cast_one,one_mul] at ht
  rw [Nat.cast_sub hk,Nat.cast_one]
  linarith

end SplitInput

end GroupOptimization.TrimodularIP.Toolkit
