import TrimodularIP.Caps.Endpoint
import TrimodularIP.Caps.LeafGraph

/-! # A crossing edge between two classes of unit lifts (Claim 7.F) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

variable {h : LocalData D F γ I} {i j k : ι} {r s : κ} {P : Form n}
variable {l : ι} {a b e : S} {μ : Fin n → ℝ}


theorem turnEndpoint (h : LocalData D F γ I) (hi : i ∈ I)
    (hx : x ∈ Lifts D I i) (hd : Turn D I x d)
    (hn : ¬ 0 ≤ realMat D *ᵥ d) : x + d ∈ Lifts D I i := by
  have hf := liftFiber h hx
  obtain ⟨t,ht,hz,hc⟩ := hd.next hf.1 hn
  have hb : x + t • d ∈ fiber D I {i} := by
    refine ⟨hz,fun j hj ↦ ?_⟩
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,mem_kernel.mp hd.kernel _ hj,
      smul_zero,add_zero,hf.2 _ hj]
  have hl := hc.lift h hi hb (fun _ h ↦ h)
  obtain ⟨j,hj,hj'⟩ := hd.active
  obtain ⟨q,hq,hq'⟩ := hl
  have hbit := position_bit h.rows hq.1 j
  rw [hq',map_add,hj,map_smul,hj',smul_eq_mul,mul_one,zero_add] at hbit
  rw [hbit.resolve_left ht.ne',one_smul] at hq'
  exact ⟨_,hq,hq'⟩

/-- An increasing cost summing the zeros of y uniquely exposes y.
Minimizing it among lifts satisfying P locates a descending edge out
of that class. -/
theorem crossing (h : LocalData D F γ I) (hi : i ∈ I)
    (P : (Fin n → ℝ) → Prop) (hx : x ∈ Lifts D I i) (hP : P x)
    (hy : y ∈ Lifts D I i) (hP' : ¬ P y) :
    ∃ z d, z ∈ Lifts D I i ∧ P z ∧ Turn D I z d ∧ z+d ∈ Lifts D I i ∧ ¬ P (z+d) := by
  let Z := univ.filter fun j ↦ position D j y = 0
  let f := ∑ j ∈ Z, position D j
  have hn (w) (hw : 0 ≤ realMat D *ᵥ w) : 0 ≤ f w := by
    unfold f
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun j _ ↦ hw j
  have hf : f y = 0 := by
    unfold f
    rw [LinearMap.sum_apply]
    exact sum_eq_zero fun j hj ↦ (mem_filter.mp hj).2
  let U := {z | z ∈ Lifts D I i ∧ P z}
  have hu : U.Finite := ((finite_lifts h i).image realVec).subset (fun _ hz ↦ hz.1)
  obtain ⟨z,⟨hz,hpz⟩,hm⟩ := Set.exists_min_image U f hu ⟨x,hx,hP⟩
  have hnz := (liftFiber h hz).1
  have hpos : 0 < f z := by
    refine lt_of_le_of_ne (hn z hnz) (fun he ↦ hP' ?_)
    have hb : Below D z y := by
      intro j hj
      unfold f at he
      rw [LinearMap.sum_apply] at he
      exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ show 0 ≤ position D j z from hnz j)).mp
        he.symm j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    have eq := (pivot_lift h hi hy).eq hb
    rw [(pivot_lift h hi hz).1,one_smul] at eq
    exact eq ▸ hpz
  have hc : Corner D I z := fun _ hv hv' ↦
    (pivot_lift h hi hz).2 _ hv' (mem_kernel.mp hv _ hi)
  have hdown : Down D I z f := by
    refine ⟨y-z,mem_kernel.mpr fun j hj ↦ ?_,fun j hj ↦ ?_,?_⟩
    · rw [mulVec_sub,Pi.sub_apply,(liftFiber h hy).2 j hj,(liftFiber h hz).2 j hj,sub_self]
    · rw [map_sub,hj,sub_zero]
      exact (liftFiber h hy).1 _
    rw [map_sub,hf,zero_sub,neg_lt_zero];exact hpos
  obtain ⟨d,hd,he⟩ := hdown.at_turn hc
  have hl := turnEndpoint h hi hz hd (fun hd' ↦ he.not_ge (hn d hd'))
  refine ⟨z,d,hz,hpz,hd,hl,fun ha ↦ ?_⟩
  have := hm (z+d) ⟨hl,ha⟩
  rw [map_add] at this
  linarith

end GroupOptimization.TrimodularIP.Caps
