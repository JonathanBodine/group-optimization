import GeneralDeltaChallenges.EnvelopeError

/-! # Unit readings on the exceptional vertices retain their discrepancies -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Subdivision

theorem outside : Outside := by
  classical
  intro r n m A a c Q h slices i
  let F := (delta A).comp (diff (ZMod 2) a c)
  let x := point i.val - h i
  have clear (v : Fin m) (hv : v ∈ bad A a c Q) : x v = 0 :=
    sub_eq_zero.mpr (slices.unit i ⟨v,hv⟩).symm
  have rest : F x ∈ Q := by
    have expand : x = ∑ v, x v • point v := by
      funext v
      simp [Finset.sum_apply,point]
    rw [expand,map_sum]
    refine Q.sum_mem fun v _ ↦ ?_
    rw [map_smul]
    by_cases hv : v ∈ bad A a c Q
    · simp [clear v hv]
    apply Q.smul_mem
    simpa [bad,F] using hv
  change F (point i.val - h i) ∈ Q at rest
  rw [map_sub] at rest
  intro hit
  have mem : F (point i.val) ∈ Q := (Q.sub_mem_iff_left hit).mp rest
  exact (Finset.mem_filter.mp i.property).2 mem

end GroupOptimization.GeneralDeltaIP.Envelope
