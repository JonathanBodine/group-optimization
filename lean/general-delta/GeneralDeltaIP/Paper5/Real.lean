import GeneralDeltaChallenges.Paper5Lattices
import GeneralDeltaIP.PolynomialHits.Results
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Retaining the signs of finitely many real quantities over the rationals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open Module

theorem positiveProjection (S : Finset ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, 0 < x → 0 < φ x := by
  let I := Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let U (x : ℝ) := {v : I → ℝ | 0 < (b.constr ℚ v) x}
  have op (x : ℝ) : IsOpen (U x) := by
    apply isOpen_lt continuous_const
    simp only [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)
  have orig (x : ℝ) : (b.constr ℚ (⇑b)) x = x := by
    simpa only [Basis.constr_apply,Finsupp.linearCombination_apply] using b.linearCombination_repr x
  let T := S.filter (0 < ·)
  have dense : DenseRange (Pi.map (fun _ : I ↦ (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  obtain ⟨v,hv⟩ := dense.exists_mem_open
    (isOpen_biInter_finset (s := T) (f := U) (fun i _ ↦ op i))
    ⟨⇑b,Set.mem_iInter₂.mpr fun x hx ↦ show 0 < (b.constr ℚ (⇑b)) x by
      rw [orig]; exact (mem_filter.mp hx).2⟩
  refine ⟨b.constr ℚ v,?_⟩
  intro x h pos
  have low := Set.mem_iInter₂.mp hv x (mem_filter.mpr ⟨h,pos⟩)
  apply (Rat.cast_pos (K := ℝ)).mp
  change (0 : ℝ) < (b.constr ℚ (Pi.map (fun _ : I ↦ (Rat.cast : ℚ → ℝ)) v)) x at low
  simpa only [Basis.constr_apply,Finsupp.sum,smul_eq_mul,Rat.smul_def,Rat.cast_sum,
    Rat.cast_mul,Pi.map_apply] using low

theorem finiteSigns (S : Finset ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, (0 < x ↔ 0 < φ x) ∧ (0 ≤ x → 0 ≤ φ x) := by
  obtain ⟨φ,h⟩ := positiveProjection (S ∪ S.image Neg.neg)
  refine ⟨φ,fun x hx ↦ ?_⟩
  rcases lt_trichotomy 0 x with a | a | a
  · exact ⟨iff_of_true a (h _ (mem_union_left _ hx) a),fun _ ↦ (h _ (mem_union_left _ hx) a).le⟩
  · simp [← a]
  have n := h (-x) (mem_union_right _ (mem_image_of_mem Neg.neg hx)) (neg_pos.mpr a)
  rw [map_neg,neg_pos] at n
  exact ⟨iff_of_false (not_lt.mpr a.le) (not_lt.mpr n.le),fun e ↦ (not_le.mpr a e).elim⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
