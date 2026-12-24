import TrimodularIP.Linkage.Generic

/-! # Lift selections on fibers without multisite rays -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

def Selected (D : Matrix ι (Fin n) ℤ) (I : Finset ι)
    (p : τ → ι) (u : τ → Fin n → ℝ) (c : Form n) :=
  LiftFamily D I p u ∧ Free D I c ∧ ∀ t, Lower D I c (p t) (c (u t))

theorem selectLifts (h : LocalData D F γ I) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hc : Free D I c) : ∃ u, Selected D I p u c := by
  choose a ha using fun t ↦ minimum h (hp t) hc
  choose r hr he using fun t ↦ (ha t).2
  exact ⟨fun t ↦ realVec (r t),⟨hp,hi,fun t ↦ ⟨r t,hr t,rfl⟩⟩,hc,
    fun t ↦ by simpa [he t] using (ha t).1⟩

theorem LiftFamily.sum_mem (hu : LiftFamily D I p u) (h : LocalData D F γ I)
    (K : Finset τ) : (∑ t ∈ K, u t) ∈ fiber D I (K.image p) := by
  refine ⟨hu.sum_nonneg h K,fun j hj ↦ ?_⟩
  change position D j _ = _
  rw [map_sum]
  by_cases hm : j ∈ K.image p
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    simp [hu.site h hj,hu.distinct.eq_iff,bit,hm,ht]
  have hn (t : τ) (ht : t ∈ K) : j ≠ p t := fun h ↦ hm (mem_image.mpr ⟨t,ht,h.symm⟩)
  rw [sum_eq_zero (fun t ht ↦ (hu.site h hj t).trans (ite_eq_right (hn t ht)))]
  simp [bit,hm]

theorem Selected.optimal (hu : Selected D I p u c) (h : LocalData D F γ I)
    (hn : NoMulti D I (K.image p)) : Optimal D I c (∑ t ∈ K, u t) := by
  intro y hy he
  have hs : K.image p ⊆ I := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact hu.1.inside t
  have hm : y ∈ fiber D I (K.image p) := by
    refine ⟨hy,fun i hi ↦ ?_⟩
    have he' := mem_kernel.mp he i hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at he'
    exact he'.trans ((hu.1.sum_mem h K).2 i hi)
  obtain ⟨z,hz,v,hv,rfl⟩ := (minkowski h hs hn).mp hm
  rw [map_add,map_sum,map_sum,sum_image hu.1.distinct.injOn]
  exact le_add_of_nonneg_of_le (hu.2.1 z hz) (sum_le_sum fun t ht ↦
    hu.2.2 t _ (hull_subset h _ (hv _ (mem_image_of_mem p ht))))

end GroupOptimization.TrimodularIP.Linkage
