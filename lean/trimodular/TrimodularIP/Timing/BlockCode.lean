import TrimodularIP.Timing.ResiduesCode
import GroupOptimization.RAM.Eliminate

/-!
Construct the signed prime-index block with rational registers.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine PrimeBasis
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {p : Ω → ℤ}
    {B R : ∀ u, Mat ℤ (n u) (n u)}

/-- Paper II's MinorExchange.identity argument uses only the earlier
RAM identity program and the entrywise integer-to-rational cast. -/
theorem unitBlockCode (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (1 : Mat ℤ (n u) (n u)))) := by
  refine hn.identityMatrix.congr fun _ ↦ congrArg Value.mat ?_
  ext
  simp [overQ, Matrix.one_apply]

theorem WCode {v : ∀ u, Vec ℤ (n u)} {i : ∀ u, Fin (n u)}
    (hp : SP E (fun u ↦ .rat (p u))) (hv : SP E (fun u ↦ .integerVector (v u)))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .mat (overQ (W (p u) (v u) (i u)))) := by
  have h₁ := unitBlockCode hv.len
  have h₂ : SP E (fun u ↦ .integerVector (Pi.single (i u) (p u + 1) - v u)) := by
    refine hv.len.vector fun D l hj ↦ ?_
    have h := (hj.eqFin (hi.pull l)).iteQ ((hp.pull l).addQ (.oneQ D)) (.zeroQ D)
    refine (h.subQ ((hv.pull l).entry hj)).congr fun j ↦ ?_
    simp [Pi.single_apply]
  refine hv.len.vec fun _ l hj ↦ ?_
  refine ((hj.eqFin (hi.pull l)).ite (h₂.pull l) ((h₁.pull l).line hj)).congr fun j ↦ ?_
  by_cases h : j.2 = i j.1
  · simp [h,W,overQ,Value.rats,Value.integerVector]
  simp [h,W,overQ,Value.rats]

theorem chosenCode (hr : SP E (fun u ↦ .mat (overQ (R u))))
    (hp : SP E (fun u ↦ .rat (p u))) (h : ∀ u, ∃ a i, R u a i ≠ 0) :
    SP E (fun u ↦ .mat (overQ (chosen (p u) (h u)))) := by
  obtain ⟨ha,hi⟩ := pivotCode hr h
  exact WCode hp (rowCode hr hp ha hi) hi

theorem targetCode (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .mat (overQ (B u)))) (hn : ∀ u, (B u).det ≠ 0)
    (hm : ∀ u, |(B u).det| ≤ 3) :
    ISP E (fun u ↦ .mat (overQ (target (B u) (hm u) (hn u)))) := by
  have hp : SP E (fun u ↦ .rat (↑|(B u).det| : ℚ)) :=
    ha.determinant.absQ.congr fun u ↦ congrArg Value.rat
      (by rw [Int.cast_abs,Lattice.Inverse.detCast])
  refine ((hp.eqZ (Run.literalInt E 1)).integer hs).branch ?_ ?_
  · let l := E.on_lift (fun u ↦ |(B u).det| = 1)
    exact ((unitBlockCode (ha.len.pull l)).integer (l.silent hs)).congr
      fun u ↦ by simp [target,u.2]
  let l := E.on_lift (fun u ↦ |(B u).det| ≠ 1)
  have h (u : {u // |(B u).det| ≠ 1}) : |(B u.val).det| = 2 ∨ |(B u.val).det| = 3 := by
    have := hm u.val
    have := abs_pos.mpr (hn u.val)
    have := u.property
    omega
  have hR := residuesCode (l.silent hs) (ha.pull l) (fun u ↦ hn _) (hp.pull l)
    (fun _ ↦ abs_pos.mpr (hn _))
  refine hR.share (l.silent hs) fun _ t hr ↦ ?_
  have hw := chosenCode hr (hp.pull (t.trans l)) (fun u ↦ hasEntry (h u) rfl)
  exact (hw.integer ((t.trans l).silent hs)).congr fun u ↦ by simp [target,u.2]

end GroupOptimization.TrimodularIP.Short.Basis
