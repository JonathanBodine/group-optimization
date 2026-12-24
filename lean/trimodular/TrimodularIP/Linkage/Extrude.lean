import TrimodularIP.Linkage.Catalog
import TrimodularIP.Linkage.Faces

/-! # Enlarging a bounded face on a fiber with no multisite rays -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


def CompactSupport (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x : Fin n → ℝ) :=
  ∀ y, Recedes D (kernel D I) y → Below D y x → y = 0

theorem fiber_prism (h : LocalData D F γ I) (hs : S ⊆ I) (hn : NoMulti D I S)
    (hx : x ∈ fiber D I S) (hc : CompactSupport D I x)
    (hr : Recedes D (kernel D I) e) (hp : Pivot D e i) (ha : AvoidAll D I S e) :
    ∃ c, Prism D (kernel D I) x e c i := by
  let Z := univ.filter fun j ↦ position D j x = 0
  let c := ∑ j ∈ Z, position D j
  have hz : c x = 0 := by
    unfold c
    rw [LinearMap.sum_apply]
    exact sum_eq_zero fun i hi ↦ (mem_filter.mp hi).2
  have hc' (y) (hy : 0 ≤ realMat D *ᵥ y) : 0 ≤ c y := by
    unfold c
    rw [LinearMap.sum_apply]
    exact sum_nonneg fun i _ ↦ hy i
  refine ⟨c,hx.1,hr,hp,?_,fun y hy ↦ hz.le.trans (hc' y hy.2),?_⟩
  · intro y hy
    have hy' : y ∈ fiber D I S := by
      refine ⟨hy.2,fun j hj ↦ ?_⟩
      have he := mem_kernel.mp hy.1 j hj
      rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at he
      exact he.trans (hx.2 j hj)
    obtain ⟨v,hv,u,hu,rfl⟩ := (minkowski h hs hn).mp hy'
    have hv' : v ∈ kernel D I := mem_kernel.mpr fun j hj ↦ by rw [hv.2 j hj]; simp [bit]
    refine ⟨∑ i ∈ S, u i,v,⟨?_,by rw [mulVec_sum]; exact sum_nonneg fun j hj ↦ (hull_subset h _ (hu j hj)).1⟩,
      ?_,⟨hv',hv.1⟩,add_comm _ _⟩
    · have hsub := (kernel D I).sub_mem hy.1 hv'
      rw [sub_right_comm,add_sub_cancel_left] at hsub
      exact hsub
    intro j hj
    rw [map_sum]
    apply sum_eq_zero
    intro t ht
    have he : convexHull ℝ (Lifts D I t) ⊆ (LinearMap.ker (position D j) : Set _) :=
      convexHull_min (fun y hy ↦ ha _ ht y hy j hj) (LinearMap.ker (position D j)).convex
    exact he (hu t ht)
  intro v hv hv'
  refine lt_of_le_of_ne (hc' _ hv.2) (fun he ↦ hv' (hc v hv ?_))
  unfold c at he
  rw [LinearMap.sum_apply] at he
  exact fun j hj ↦ (sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ show 0 ≤ position D i v from hv.2 i)).mp he.symm j (mem_filter.mpr ⟨mem_univ _,hj⟩)

theorem Prism.separate (H : Prism D (kernel D I) x e c i)
    (hy : y ∈ kernel D I) (hb : Below D y (x + e)) (hi : position D i y = 0) :
    Below D y x := by
  have hn : 0 ≤ realMat D *ᵥ (x + e) := by
    rw [mulVec_add];exact add_nonneg H.base H.ray.2
  obtain ⟨t,ht,hs⟩ := short Set.finite_univ (fun j ↦ position D j (x + e))
    (fun j ↦ position D j y) (fun j _ ↦ hn j) (fun j _ hj ↦ (hb _ hj).le)
  have hz : Slice D (kernel D I) x (x + e - t • y) := by
    refine ⟨?_,fun j ↦ ?_⟩
    · rw [sub_right_comm,add_sub_cancel_left]
      exact (kernel D I).sub_mem H.ray.1 ((kernel D I).smul_mem _ hy)
    change 0 ≤ position D j _
    rw [map_sub,map_smul,sub_nonneg]
    exact hs _ trivial
  obtain ⟨q,hq,he,a,_,ha⟩ := H.remove hz (fun j hj ↦ by simp [hj,hb _ hj])
  have ha' := congrArg (position D i) ha
  have hi' := ne_zero_of_eq_one H.pivot.1
  simp [hi,H.avoids _ hi',H.avoid hq he _ hi',H.pivot.1] at ha'
  intro j hj
  by_cases he' : position D j e = 0
  · exact hb j (by simp [hj,he'])
  have hh := congrArg (position D j) ha
  simp only [map_sub,map_add,map_smul,smul_eq_mul,hj,H.avoid hq he _ he'] at hh
  exact (mul_eq_zero.mp (show t * position D j y = 0 by rw [← ha'] at hh;linarith)).resolve_left ht.ne'

end GroupOptimization.TrimodularIP.Linkage
