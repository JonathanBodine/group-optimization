import TrimodularIP.RecoveryCode.CramerSolver
import TrimodularIP.RecoveryCode.Doubling
import TrimodularIP.SearchCode.Adaptive
import TrimodularIP.Structural

/-! # Theorem 3.6, the timed loop and the counted query path

The questions here are threshold subproblems. The integer program
implements them internally and uses zero external oracle calls.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open GroupSFM.Machine Margin Driver Finset

/-- One program works on every legal search interval. On the Cramer
interval its output agrees with the ordered query path, whose count is
the number of questions on all the active trials of its history. -/
theorem timedCounted :
    ∃ (D : Driver) (q : ICode) (d e : ℕ), ∀ J : Search,
      GroupConstrainedIP.Runs q d e (size J.input) J.input fun out ↦
        out = (D.history J (rounds J)).data ∧ J.X.reply J.w out ∧
        (J.a = -(J.X.objectiveBound J.w : ℤ) →
          J.b = (J.X.objectiveBound J.w : ℤ) + 1 →
          let tree := orderedSeries J.X J.w (rounds J) 0
          tree.run (D.replies J) = some out ∧
          tree.count (D.replies J) = ∑ j ∈ range (rounds J), D.questions J j ∧
          ∀ R, 2 ≤ R → WeightBoundAt R →
            tree.count (D.replies J) ≤ Nat.clog 2 R *
              (1 + Nat.clog 2 (2 * J.X.objectiveBound J.w + 1) + J.m)) := by
  obtain ⟨D⟩ := driver paddedTests
  obtain ⟨q,d,e,h⟩ := (D.runExact chargedWeight).finish
  refine ⟨D,q,d,e,fun J ↦ ?_⟩
  obtain ⟨t,y,he,hc,ht,hw,hy⟩ := h J
  refine ⟨t,y,he,hc,ht,hw,hy,hy.symm ▸ (D.terminal J chargedWeight).2,fun ha hb ↦ ?_⟩
  obtain ⟨hr,_,hcount,hbound⟩ := D.counted J chargedWeight ha hb
  exact ⟨hr.trans (congrArg some hy.symm),hcount,hbound⟩

/-- The timed guarantee from the unmodified box, its objective and any
sufficient width allowance. At positive dimension the charged search
path is independent of the amount of unused allowance. -/
theorem timedCramer :
    ∃ (G : Driver) (q : ICode) (d e : ℕ), ∀ i : CramerRequest,
      GroupConstrainedIP.Runs q d e i.scale i.input (CramerRequest.counted G i) := by
  obtain ⟨G⟩ := driver paddedTests
  exact ⟨G,CramerRequest.solveCounted G chargedWeight⟩

/-- For the same positive-dimensional instance, supplying two valid
allowances gives the same output and number of threshold questions.
The time spent on padded iterations may differ. -/
theorem allowance_invariant {G : Driver} {r : Request} (hn : 0 < r.n)
    {a b : ℕ} {ha : (r.X.encoded r.w).width ≤ a} {hb : (r.X.encoded r.w).width ≤ b}
    {u v : Value} (hu : CramerRequest.counted G ⟨r,a,ha⟩ u)
    (hv : CramerRequest.counted G ⟨r,b,hb⟩ v) :
    u = v ∧
      ∑ j ∈ range (r.m + 1), G.questions (CramerRequest.search ⟨r,a,ha⟩) j =
      ∑ j ∈ range (r.m + 1), G.questions (CramerRequest.search ⟨r,b,hb⟩) j := by
  obtain ⟨_,ru,cu,_⟩ := hu.2 hn
  obtain ⟨_,rv,cv,_⟩ := hv.2 hn
  exact ⟨Option.some.inj (ru.symm.trans rv),cu.symm.trans cv⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
