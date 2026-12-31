import GeneralDeltaChallenges.DetourPoint
import GeneralDeltaIP.Saturation.Basis

/-! # An odd test guarantees a nonzero reading after reduction -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Saturation Subdivision Relations
open scoped Classical

variable {I V : Type} [Fintype I] {C : I → V → ℚ} {v : V}

/-- Reduce the line through the augmented column. The first coordinate
records the integer multiplier of an integral representative. -/
private theorem multiple (test : detected C v) :
    ∃ (l : ℤ) (w : I → ℤ), (∀ i, (l : ℚ) * C i v = w i) ∧
      (fun i ↦ (w i : ZMod 2)) ≠ 0 := by
  let p : Unit ⊕ I → ℚ := Sum.elim (fun _ ↦ 1) (column C v)
  have nz : p ≠ 0 := fun h ↦ one_ne_zero (congrFun h (.inl ()))
  let L := Submodule.span ℚ {p}
  have nonzero : modTwo L ≠ ⊥ := by
    intro h
    have dim : finrank (ZMod 2) (modTwo L) = 1 := by
      rw [finrank_modTwo]
      exact finrank_span_singleton nz
    rw [h,finrank_bot] at dim
    contradiction
  obtain ⟨x,hx,live⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  obtain ⟨r,hr,rfl⟩ := mem_modTwo.mp hx
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hr
  let l := r (.inl ())
  let w := fun i ↦ r (.inr i)
  have scale : a = (l : ℚ) := (mul_one a).symm.trans (congrFun ha (.inl ()))
  have eq (i) : (l : ℚ) * C i v = (w i : ℚ) := by rw [← scale]; exact congrFun ha (.inr i)
  refine ⟨l,w,eq,?_⟩
  intro van
  obtain ⟨b,k,odd,dot⟩ := test
  have integral : l*k = ∑ i, b i * w i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,← dot,mul_sum,Int.cast_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Int.cast_mul,← eq,mul_left_comm]
  have even : (l : ZMod 2) = 0 := by
    apply (mul_eq_zero.mp (show (l : ZMod 2) * k = 0 from ?_)).resolve_right odd
    rw [← Int.cast_mul,integral,Int.cast_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [Int.cast_mul,show (w i : ZMod 2) = 0 from congrFun van i,mul_zero]
  apply live
  funext i
  rcases i with ⟨⟩|i
  · exact even
  exact congrFun van i

theorem reducePoint : ReducePoint := by
  intro E V I _ _ a z e C v test
  obtain ⟨l,w,eq,nz⟩ := multiple test
  refine ⟨l,fun i ↦ (w i : ZMod 2),⟨nz,?_,?_⟩,?_⟩
  · intro i zero
    have wi : w i = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [← eq,zero,mul_zero,Int.cast_zero]
    simp [wi]
  · intro zero
    have sum : ∑ i, w i = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_sum,Int.cast_zero]
      simp_rw [← eq]
      rw [← mul_sum,zero,mul_zero]
    rw [← Int.cast_sum,sum,Int.cast_zero]
  let u : V → ℤ := Pi.single v l
  let d : Others e → ℤ := fun i ↦ u (z i.val) - u (a i.val)
  refine mem_modTwo.mpr ⟨Sum.elim d w,⟨Pi.single v (l : ℚ),?_⟩,?_⟩
  · funext j
    cases j with
    | inl i =>
      change (Pi.single v (l : ℚ) : V → ℚ) (z i.val) -
        (Pi.single v (l : ℚ) : V → ℚ) (a i.val) = (d i : ℚ)
      simp [d,u,Pi.single_apply]
    | inr i =>
      change C i ⬝ᵥ Pi.single v (l : ℚ) = (w i : ℚ)
      rw [dotProduct_single,mul_comm,eq]
  funext j
  cases j with
  | inr i => rfl
  | inl i =>
    change (d i : ZMod 2) = (l : ZMod 2) *
      ((Pi.single v 1 : Bits V) (z i.val) - (Pi.single v 1 : Bits V) (a i.val))
    simp [d,u,Pi.single_apply,mul_sub]

end GroupOptimization.GeneralDeltaIP.Detour
