import TrimodularIP.Obstruction.Leaves

/-! # Primitive tangent steps cannot meet one or four leaves -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable {L : Finset ι} {v : ι → ℤ} {w : ι → ℝ} {p : ι}

def PosPair (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (i j : ι) :=
  ∃ a, Lower D I (position D a) i 1 ∧ Lower D I (position D a) j 1

theorem PosPair.excludes (hp : PosPair D I i j) (h : LocalData D F γ I)
    (hn : NoTwo D I) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hz : z ∈ fiber D I {i,j}) (hb : Box D z) : False := by
  obtain ⟨a,ha,ha'⟩ := hp
  have hc : ({i,j} : Finset ι).card = 2 := by simp [hne]
  have hs : ({i,j} : Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨y,hy,u,hu,rfl⟩ := (minkowski h hs (small hn (by omega)
    (fun hm ↦ by have := hm.1;omega))).mp hz
  have h₁ := ha (u i) (hull_subset h _ (hu i (by simp)))
  have h₂ := ha' (u j) (hull_subset h _ (hu j (by simp)))
  have h₃ : 0 ≤ position D a y := hy.1 a
  have h₄ := (hb a).2
  rw [sum_insert (by simpa using hne),sum_singleton,map_add,map_add] at h₄
  linarith

namespace LeafStep
variable (E : LeafStep D I L w x d v)
include E

theorem touched (h : LocalData D F γ I) (hp : 0 < ∑ i ∈ L, v i) :
    ∃ i ∈ L, v i = 1 := by
  by_contra! hn
  refine hp.not_ge (sum_nonpos fun i hi ↦ ?_)
  have := abs_le.mp ((tangentBox_unit h.rows I L w x).unit _ E.circuit i)
  have := hn i hi
  omega

theorem four (h : LocalData D F γ I) (hx : x ∈ Lifts D I p) (hl : L ⊆ I)
    (hn : p ∉ L) (hp : p ∈ I) (W : Witness D F I p k w) :
    (∑ i ∈ L, v i) ≠ 4 := by
  intro he
  obtain ⟨i,hi,hv⟩ := E.touched h (by omega)
  have ht := E.sum h hx hl hn
  rw [he] at ht
  norm_num at ht
  have ha : position D p d = 0 := not_ne_iff.mp fun h' ↦ hn ((E.supported h').1 hp)
  have hb := (E.bound h hx hl hn hi hv).hit k
  have hz : w ⬝ᵥ (realMat D *ᵥ d) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases hj : position D j d = 0
    · exact mul_eq_zero_of_right _ hj
    exact mul_eq_zero_of_left (E.supported hj).2 _
  rw [W.value,ha,ht] at hz
  linarith [abs_le.mp hb]

theorem one (h : LocalData D F γ I) (hx : x ∈ Lifts D I p) (hl : L ⊆ I)
    (hn : p ∉ L) (hp : p ∈ I) (ht : NoTwo D I) (hh : ∀ i ∈ L, PosPair D I p i) :
    (∑ i ∈ L, v i) ≠ 1 := by
  intro he
  obtain ⟨i,hi,hv⟩ := E.touched h (by omega)
  have hne : p ≠ i := by rintro rfl; contradiction
  have hb := flips_end h hx (circuit_inside E.circuit) E.nonneg E.value
  refine (hh _ hi).excludes h ht hp (hl hi) hne ⟨fun j ↦ (hb j).1,fun j hj ↦ ?_⟩ hb
  have hd : position D j d = if j = i then 1 else 0 := by
    by_cases hj' : j ∈ L
    · rw [E.site h hx hl hn hj']
      by_cases hji : j = i
      · simp [hji,hv]
      have hz := single_le_sum (f := v) (fun j _ ↦ E.nonneg j)
        (mem_erase.mpr ⟨hji,hj'⟩ : j ∈ L.erase i)
      rw [← add_sum_erase _ _ hi,hv] at he
      have hnon : 0 ≤ v j := E.nonneg _
      simp [hji,show v j = 0 by omega]
    have hz : position D j d = 0 := not_ne_iff.mp fun h' ↦ hj' ((E.supported h').1 hj)
    simp [hz,show j ≠ i from fun e ↦ hj' (e.symm ▸ hi)]
  change position D j (x+d) = _
  rw [map_add,on_site h hx hj,hd]
  by_cases hjp : j = p
  · simp [hjp,bit,hne]
  simp [hjp,bit]

end LeafStep
end GroupOptimization.TrimodularIP.Obstruction
