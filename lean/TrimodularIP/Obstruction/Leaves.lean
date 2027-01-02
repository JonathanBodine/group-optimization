import TrimodularIP.Obstruction.MarkedFace

/-! # Marked directions in the tangent position box -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

namespace Isolated
variable (H : Isolated h S)
include H

theorem adjacent (hex : Excludes D F γ) (hp : p ∈ S) (W : Witness D F I p k w)
    (hx : x ∈ Lifts D I p)
    (hi : i ∈ S.erase p) (hj : j ∈ S.erase p) (hij : i ≠ j) :
    ∃ v ∈ tangentBox D I (S.erase p) w x, 0 ≤ v ∧
      ∀ a ∈ S.erase p, v a ≠ 0 ↔ a = i ∨ a = j := by
  obtain ⟨hip,hi⟩ := mem_erase.mp hi
  obtain ⟨hjp,hj⟩ := mem_erase.mp hj
  obtain ⟨y,hy,ho⟩ := H.midpoint hex hp hi hj hip.symm hjp.symm hij
  have ht (l) (hl : l ∈ I) : position D l (y-x) =
      (if l = i then 1/2 else 0) + (if l = j then 1/2 else 0) := by
    rw [map_sub,on_site h hx hl,position_apply,ho l hl,mid_value,add_sub_cancel_right]
  refine ⟨_,mem_inside.mpr ⟨⟨y-x,rfl⟩,?_⟩,flips_step h hx (fun i ↦ ⟨(hy.1 i).1,(hy.1 i).2⟩),?_⟩
  · intro a ha
    change (realMat (flips D x) *ᵥ (y-x)) a ≠ 0 at ha
    rw [Ne,flips_zero] at ha
    refine ⟨fun hA ↦ ?_,?_⟩
    · rw [ht _ hA] at ha
      by_cases hi' : a = i
      · exact hi'.symm ▸ mem_erase.mpr ⟨hip,hi⟩
      by_cases hj' : a = j
      · exact hj'.symm ▸ mem_erase.mpr ⟨hjp,hj⟩
      simp [hi',hj'] at ha
    by_contra hw
    apply ha
    rw [map_sub,W.at_lift h (H.subset hp) hx hw,
      W.at_mid (H.subset hp) (H.subset hi) (H.subset hj) hip.symm hjp.symm hy ho hw,sub_zero]
  intro a ha
  obtain ⟨hap,ha⟩ := mem_erase.mp ha
  rw [mulVecLin_apply,Ne,flips_zero,ht _ (H.subset ha)]
  by_cases h₁ : a = i <;> by_cases h₂ : a = j <;> norm_num [h₁,h₂,hij,hij.symm]

end Isolated

variable {L : Finset ι} {v : ι → ℤ}

structure LeafStep (D : Matrix ι (Fin n) ℤ) (I L : Finset ι)
    (w : ι → ℝ) (x d : Fin n → ℝ) (v : ι → ℤ) : Prop where
  circuit : Circuit (tangentBox D I L w x) v
  nonneg : 0 ≤ v
  value : realMat (flips D x) *ᵥ d = realVec v

namespace LeafStep
variable (E : LeafStep D I L w x d v)
include E

theorem supported (ha : position D a d ≠ 0) : a ∈ active I L w := by
  apply (mem_inside.mp E.circuit.elementary.mem).2
  rw [mem_support,← E.value,Ne,flips_zero]
  exact ha

omit [Fintype κ] in
theorem site (h : LocalData D F γ I) (hx : x ∈ Lifts D I p) (hl : L ⊆ I) (hn : p ∉ L)
    (ha : a ∈ L) : position D a d = (v a:ℝ) := by
  have he := congrFun E.value a
  have hne : a ≠ p := by rintro rfl; contradiction
  simpa only [flips_eval,on_site h hx (hl ha),ite_eq_right hne,ite_true,realVec_apply] using he

omit [Fintype κ] in
theorem sum (h : LocalData D F γ I) (hx : x ∈ Lifts D I p) (hl : L ⊆ I) (hn : p ∉ L) :
    wt D I d = ((∑ i ∈ L, v i : ℤ):ℝ) := by
  rw [wt_eval,← sum_subset (f := realMat D *ᵥ d) hl (fun i hi ho ↦ not_ne_iff.mp (fun ht ↦ ho ((E.supported ht).1 hi))),
    Int.cast_sum]
  exact sum_congr rfl (fun i hi ↦ E.site h hx hl hn hi)

omit [Fintype κ] in
theorem bound (h : LocalData D F γ I) (hx : x ∈ Lifts D I p) (hl : L ⊆ I) (hn : p ∉ L)
    (ha : a ∈ L) (hv : v a = 1) : Bounded D F d := by
  have ht := E.site h hx hl hn ha
  rw [hv,Int.cast_one] at ht
  exact (flips_pivot h.rows (circuit_inside E.circuit) E.value ht).bound h.rows

end LeafStep
end GroupOptimization.TrimodularIP.Obstruction
