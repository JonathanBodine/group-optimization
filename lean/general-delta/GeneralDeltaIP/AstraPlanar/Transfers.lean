import GeneralDeltaIP.AstraPlanar.Changes
import GeneralDeltaIP.Paper6.TablePenalty

/-! # Opposed transfers and a half-distance penalty (12.3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

lemma Exchange.smooth (h : Exchange C) (v : Valid C) : Smoothing C := by
  intro q a b ha _ sum l k p r x y
  have mid : Between (q+a) (q+b) q := by
    intro i
    have z := abs_le.mp (sum.2 i)
    simp only [Pi.add_apply] at z ⊢
    omega
  have qz := plane_sub (v.plane _ x) ha.2.1
  change q+a-a ∈ W at qz
  rw [add_sub_cancel_right] at qz
  have u := h.interpolate v x y qz mid
  rwa [show q+a+(q+b)-q = q+a+b by abel] at u

lemma Exchange.tax (h : Exchange C) (v : Valid C) (u : Triple) (hu : u ∈ W) :
    Survives (tax u '' C) := by
  refine ⟨v.image v.plane (fun _ _ _ _ a b ↦ ⟨a,b⟩),?_⟩
  rintro _ ⟨x,m,rfl⟩ _ ⟨y,n,rfl⟩
  obtain ⟨D,w,q,g,c,step,sub⟩ := h x m y n
  obtain ⟨z,tot,bound⟩ := half_increments u x.q hu (v.plane _ m)
    (fun i ↦ (step i).1.1) (Flow.Tables.same_sign (fun i ↦ (step i).2)) univ
  rw [q,add_sub_cancel] at tot
  refine ⟨D,fun i ↦ w i + z i,q,g,?_,step,fun S ↦ ?_⟩
  · simp only [sum_add_distrib,c,Planar.tax,tot,Int.cast_add,Int.cast_sum]
    abel
  obtain ⟨p,k,hp⟩ := sub S
  refine ⟨_,⟨_,k,rfl⟩,?_⟩
  have b : (half u (x.q + ∑ i ∈ S, D.step i) : ℚ) ≤
      (half u x.q : ℚ) + ∑ i ∈ S, (z i : ℚ) := by exact_mod_cast bound S (subset_univ S)
  simp only [Planar.tax,sum_add_distrib]
  linarith

theorem twoTransfers : TwoTransfers := by
  refine ⟨?_,fun _ v h ↦ ⟨h.smooth v,h.tax v⟩⟩
  intro u hu t ht
  have h := half_eq hu ht
  refine ⟨h,?_⟩
  simp only [W,Set.mem_ofPred] at hu ht
  simp only [Flow.Tables.travel,Fin.sum_univ_three,abs_eq_max_neg] at h ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Astra.Planar
