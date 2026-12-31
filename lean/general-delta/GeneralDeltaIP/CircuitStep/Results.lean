import GeneralDeltaChallenges.SingleGain
import TrimodularIP.Representatives.Lattice
import TrimodularIP.Toolkit.Circuit

/-! # A positive conformal step for a single gain

A positive linear functional on an integral kernel vector is positive on
at least one direction of its conformal decomposition. In a TU kernel
that entire circuit fits in the signed box of the original vector.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff sign_agrees)

variable {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {u w q : Fin N → ℤ}

private theorem positive_term (l : List (Term (Fin N)))
    (hw : ∀ t ∈ l, 0 < t.weight) (hp : 0 < realVec w ⬝ᵥ total l) :
    ∃ t ∈ l, 0 < w ⬝ᵥ t.dir := by
  induction l with
  | nil => simp at hp
  | cons t l ih =>
    rw [total_cons, dotProduct_add, Term.value, dotProduct_smul, smul_eq_mul, realVec_dot] at hp
    rcases lt_or_ge 0 (w ⬝ᵥ t.dir) with ht | ht
    · exact ⟨t,List.mem_cons_self,ht⟩
    have hn := mul_nonpos_of_nonneg_of_nonpos (hw t List.mem_cons_self).le
      (show ((w ⬝ᵥ t.dir : ℤ) : ℝ) ≤ 0 by exact_mod_cast ht)
    obtain ⟨s,hs,he⟩ := ih (fun s hs ↦ hw s (List.mem_cons_of_mem _ hs))
      (hp.trans_le (add_le_of_nonpos_left hn))
    exact ⟨s,List.mem_cons_of_mem _ hs,he⟩

/-- Extract a positive conformal circuit without any bound on its gain. -/
theorem positive_conformal_circuit (ht : T.IsTotallyUnimodular)
    (hu : T *ᵥ u = 0) (hp : 0 < w ⬝ᵥ u) :
    ∃ q, Circuit (null T) q ∧ Conforms (realVec q) (realVec u) ∧ 0 < w ⬝ᵥ q := by
  obtain ⟨l,hl,_⟩ := integralDecomposition (UnitSpace.of_null ht) (null_iff.mpr hu)
  have pos : 0 < realVec w ⬝ᵥ total l := by
    rw [hl.sum, realVec_dot]
    exact_mod_cast hp
  obtain ⟨t,ht,hg⟩ := positive_term l (fun t h ↦ (hl.terms t h).1) pos
  obtain ⟨_,hq,hc⟩ := hl.terms t ht
  exact ⟨t.dir,hq,hc,hg⟩

theorem conformal_circuit_bounds (ht : T.IsTotallyUnimodular)
    (hq : Circuit (null T) q) (hc : Conforms (realVec q) (realVec u)) (j : Fin N) :
    min 0 (u j) ≤ q j ∧ q j ≤ max 0 (u j) := by
  have hb := abs_le.mp ((UnitSpace.of_null ht).unit _ hq j)
  have hs := sign_agrees hc j
  omega

theorem circuitStep : CircuitStep := by
  intro N h d T w ht bound u hu hp
  obtain ⟨q,hq,hc,hg⟩ := positive_conformal_circuit ht hu hp
  exact ⟨q,null_iff.mp hq.elementary.mem,hg,(le_abs_self _).trans (bound q hq),
    conformal_circuit_bounds ht hq hc⟩

end GroupOptimization.GeneralDeltaIP.Gain
