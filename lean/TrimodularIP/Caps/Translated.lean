import TrimodularIP.Caps.Summand
import TrimodularIP.Sites.Shift

/-! # Unit fibers in the new chart (Claim 7.E, Step 3) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u v : Option T → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable [Fintype κ] {l : ι} {a b e : T} {r s : κ} {c : Form n}

variable {q : Fin n → ℤ} {i j k : ι}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' T' S' : Finset ι'} {μ : Fin n → ℝ}
  {m : SitesMap D F D' F' (thirdStep q) I I'}


omit [Fintype κ] in
theorem throughLower (h : LocalData D F γ I) (hi : i ∈ I) (hf : Free D I (centered F r)) :
    Through D F I r i ↔ Lower D I (centered F r) i (2/3) := by
  refine ⟨fun h' ↦ ((universal_iff h hi hf).mp h').1,fun hl b hb ↦ ?_⟩
  exact (centered_lift h hb r).resolve_right fun e ↦ by
    linarith only [e,hl _ (lift_mem h hb)]

namespace RemovalRay

theorem keep (A : RemovalRay D F I T r q) (h : LocalData D F γ I)
    (h' : LocalData D' F' γ' I') (m : SitesMap D F D' F' (thirdStep q) I I')
    (hf : Free D I (centered F s)) (hn : ¬ ∀ i ∈ T, Through D F I s i) :
    ∃ s', Free D' I' (centered F' s') ∧ (∀ y, centered F' s' y = centered F s (m.L y)) ∧
      ∀ i : I, Through D F I s i.val ↔ Through D' F' I' s' (m.e i).val := by
  have hz := A.zero s hf hn
  obtain ⟨s',he,hh⟩ := (m.shift_centered s).2.2 hz
  refine ⟨_,hh.mp hf,he,fun i ↦ ?_⟩
  rw [throughLower h i.property hf,throughLower h' (m.e i).property (hh.mp hf)]
  exact m.lower (by simp [thirdStep,hz]) he i _

theorem translatedPositive (A : RemovalRay D F I T r q) (h : LocalData D F γ I)
    (hx : x ∈ Lifts D I i) (hy : m.L y = x - (2/3:ℝ) • realVec q) :
    0 ≤ realMat D' *ᵥ y := by
  intro j
  change 0 ≤ (realMat D' *ᵥ y) j
  obtain ⟨⟨a|a,b⟩,hb⟩ := m.forward (.inl j,false)
  · have hz := hb 0
    have hw := hb y
    have hle : 0 ≤ (realMat D *ᵥ x) a := (liftFiber h hx).1 a
    have hl := position_bit h.rows A.ray a
    simp only [position_apply] at hl
    cases b <;>
      norm_num [slack_atom,hy,thirdStep,mulVec_add,mulVec_sub,mulVec_smul] at hz hw <;>
      rcases hl with e|e <;> linarith
  have hz := hb 0
  have hw := hb y
  have hh := abs_le.mp (h.rows.loose_le A.ray a)
  have hv : -(F *ᵥ x) a = 2/3 ∨ -(F *ᵥ x) a = -1/3 := lift_value h hx a
  cases b <;> norm_num [slack_atom,hy,thirdStep,mulVec_add,mulVec_sub,mulVec_smul] at hz hw <;>
    rcases hv with hv|hv <;> linarith

theorem translatedFiber (A : RemovalRay D F I T r q) (h : LocalData D F γ I)
    (i : I) (hx : x ∈ Lifts D I i.val) (hy : m.L y = x - (2/3:ℝ) • realVec q) :
    y ∈ fiber D' I' {(m.e i).val} := by
  refine ⟨A.translatedPositive h hx hy,fun j hj ↦ ?_⟩
  obtain ⟨a,ha⟩ := m.e.surjective (⟨j,hj⟩ : I')
  have he : j = (m.e a).val := congrArg Subtype.val ha.symm
  rw [he,m.coordinate,hy,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,
    mem_kernel.mp A.kernel _ a.property,smul_zero,sub_zero,(liftFiber h hx).2 _ a.property]
  simp [bit]

end RemovalRay

end GroupOptimization.TrimodularIP.Caps
