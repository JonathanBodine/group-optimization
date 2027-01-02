import TrimodularIP.Toolkit.BoxCode
import TrimodularIP.Toolkit.Coordinates

/-! # A conforming circuit through any prescribed nonzero coordinate -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

open Circuits Representatives Sites
variable {p : Fin n} {w r q : Vec ℤ n}

def lo (z : Vec ℤ n) (p i : Fin n) : ℤ :=
  if z i < 0 then -1 else if i = p then 1 else 0

def up (z : Vec ℤ n) (p i : Fin n) : ℤ :=
  if 0 < z i then 1 else if i = p then -1 else 0

def price (z : Vec ℤ n) (i : Fin n) : ℤ := if z i < 0 then 1 else -1

theorem sign_agrees (hc : Conforms (realVec q) (realVec z)) (i : Fin n) :
    q i = 0 ∨ (0 < q i ∧ 0 < z i) ∨ (q i < 0 ∧ z i < 0) := by
  by_cases hq : q i = 0
  · exact .inl hq
  have hp : 0 < z i * q i := by
    have := hc.strict (i := i) (by simpa)
    simp only [realVec_apply] at this
    exact_mod_cast this
  rcases mul_pos_iff.mp hp with h|h
  · exact .inr (.inl h.symm)
  exact .inr (.inr h.symm)

theorem null_iff : realVec q ∈ null A ↔ A *ᵥ q = 0 := by
  change realMat A *ᵥ realVec q = 0 ↔ _
  rw [real_product]
  simp

theorem circuit_in_box (ht : A.IsTotallyUnimodular)
    (hq : Circuits.Circuit (null A) q) (hc : Conforms (realVec q) (realVec z))
    (hne : q p ≠ 0) : InBox A 0 0 (lo z p) (up z p) q := by
  have hb (i : Fin n) : lo z p i ≤ q i ∧ q i ≤ up z p i := by
    have h := abs_le.mp ((UnitSpace.of_null ht).unit _ hq i)
    have he := sign_agrees hc i
    unfold lo up
    split_ifs <;> first | omega | subst i;omega
  have he := null_iff.mp hq.elementary.mem
  exact ⟨fun i ↦ (hb i).1,fun i ↦ (hb i).2,he.ge,he.le⟩

theorem box_conforms (h : InBox A 0 0 (lo z p) (up z p) w) :
    realVec w ∈ null A ∧ w p ≠ 0 ∧ Conforms (realVec w) (realVec z) := by
  refine ⟨null_iff.mpr (le_antisymm h.2.2.2 h.2.2.1),?_,fun i ↦ ?_⟩
  · have hl := h.1 p
    have hu := h.2.1 p
    simp only [lo,up,ite_true] at hl hu
    split_ifs at hl hu <;> omega
  have hl := h.1 i
  have hu := h.2.1 i
  simp only [lo,up] at hl hu
  simp only [realVec_apply,Int.cast_eq_zero]
  constructor
  · split_ifs at hl hu <;> omega
  have hn : 0 ≤ w i * z i := by
    rcases le_total 0 (z i) with h|h
    · apply mul_nonneg _ h
      split_ifs at hl <;> omega
    · apply mul_nonneg_of_nonpos_of_nonpos _ h
      split_ifs at hu <;> omega
  exact_mod_cast hn

theorem best_circuit (ht : A.IsTotallyUnimodular)
    (h : BestBox A 0 0 (lo z p) (up z p) (price z) w) :
    Circuits.Circuit (null A) w ∧ Conforms (realVec w) (realVec z) ∧ w p ≠ 0 := by
  obtain ⟨hw,hp,hc⟩ := box_conforms h.1
  obtain ⟨q,hq,ha,hn⟩ := conformalAt (UnitSpace.of_null ht).stable hw (i := p)
    (by simpa)
  have hq' := circuit_in_box ht hq (ha.trans hc) hn
  have hle := h.2 q hq'
  have good (i : Fin n) : price z i * w i ≤ price z i * q i ∧
      (price z i * w i = price z i * q i → w i = q i) := by
    have h1 := sign_agrees ha i
    have h2 := sign_agrees hc i
    have h3 := abs_le.mp ((UnitSpace.of_null ht).unit _ hq i)
    unfold price
    split <;> simp only [one_mul,neg_mul] <;> omega
  have he : w = q := by
    ext i
    apply (good i).2
    by_contra hn
    apply hle.not_gt
    exact sum_lt_sum (fun i _ ↦ (good i).1) ⟨i,mem_univ i,lt_of_le_of_ne (good i).1 hn⟩
  exact ⟨he.symm ▸ hq,hc,hp⟩

theorem nonempty (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) (hp : z p ≠ 0) :
    (boundedActivities (K := ℚ) A 0 0 (lo z p) (up z p)).Nonempty := by
  obtain ⟨q,hq,hc,hn⟩ := conformalAt (UnitSpace.of_null ht).stable (null_iff.mpr hz)
    (i := p) (by simpa)
  exact ⟨_,box_int_iff.mpr (circuit_in_box ht hq hc hn)⟩

def atPosition (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) (hp : z p ≠ 0) : Vec ℤ n :=
  optimum ht (nonempty ht hz hp) (price z)

theorem atPosition_spec (ht : A.IsTotallyUnimodular) (hz : A *ᵥ z = 0) (hp : z p ≠ 0) :
    Circuits.Circuit (null A) (atPosition ht hz hp) ∧
    Conforms (realVec (atPosition ht hz hp)) (realVec z) ∧ atPosition ht hz hp p ≠ 0 :=
  best_circuit ht (optimum_spec ht (nonempty ht hz hp) (price z))

end GroupOptimization.TrimodularIP.Toolkit
