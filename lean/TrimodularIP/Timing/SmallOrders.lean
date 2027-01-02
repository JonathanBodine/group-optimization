import GroupOptimization.GroupConstrainedIP.InequalitiesAndCoordinateBounds

/-!
A uniform specialization of the deterministic algorithm of Paper II, Corollary 5.4.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Program

open IP Polyhedra GroupConstrainedIP GroupSFM.Machine
open scoped Classical



/- The group-dependent numerical constant can be absorbed into a fixed degree.
This argument also works for the width budget, whose base is at least two. -/
theorem uniformEstimate {x s a b d : ℕ} (h : x ≤ a * (s + 2)^b) (hd : a + b ≤ d) :
    x ≤ 1 * (s + 2)^d := by
  rw [one_mul]
  refine h.trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) hd))
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := a)).le.trans
    (Nat.pow_le_pow_left (by omega) _))

theorem uniformRun {q : ICode} {x : Value} {P : Value → Prop} {d e s C a b : ℕ}
    (h : Runs q d e s x P C) (hd : C + d ≤ a) (he : C + e ≤ b) :
    Runs q a b s x P := by
  obtain ⟨t,y,hx,hc,ht,hb,hP⟩ := h
  exact ⟨t,y,hx,hc,uniformEstimate ht hd,uniformEstimate hb he,hP⟩

/-- The same program and both of the same exponents work for every instance
over either of the two groups, including all row flags and coordinate bounds. -/
theorem smallOrders :
    ∃ (q : ICode) (d e : ℕ), ∀ (K : ℕ) [NeZero K] (I : InequalityIP.Trial),
      (K = 2 ∨ K = 3) → I.base.L.m = K → (I.base.L.G ≃+ ZMod K) →
      TotallyUnimodular I.problem.A → Solves q d e I.size I.input I.problem.Correct := by
  obtain ⟨q,d,e,_,_,run⟩ := inequalitiesAndCoordinateBounds
  obtain ⟨C₂,h₂⟩ := run (ZMod 2)
  obtain ⟨C₃,h₃⟩ := run (ZMod 3)
  refine ⟨q,max (C₂ + d 2) (C₃ + d 3),max (C₂ + e 2) (C₃ + e 3),?_⟩
  intro K inst I hk hm eq ht
  rcases hk with rfl | rfl
  · exact uniformRun (h₂ I eq ht) (by rw [hm]; exact le_max_left ..)
      (by rw [hm]; exact le_max_left ..)
  exact uniformRun (h₃ I eq ht) (by rw [hm]; exact le_max_right ..)
    (by rw [hm]; exact le_max_right ..)

end GroupOptimization.TrimodularIP.Program
