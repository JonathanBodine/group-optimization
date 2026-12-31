import GeneralDeltaIP.FlowTables.Lift
import GeneralDeltaIP.FlowPrivate.Results
import GeneralDeltaIP.TrioPath.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


variable {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {P : ∀ i, Path (t i)}
  {k l : Ω → Fin 3}

theorem consCode {x : ∀ i, Fin (t i) → ℤ} {z : Ω → ℤ}
    (a : SP E (fun i ↦ .rat (z i))) (b : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (Fin.cons (α := fun _ ↦ ℤ) (z i) (x i))) := by
  refine (b.len.add (Run.one E)).vector fun F h j ↦ ?_
  have part : SP F (fun i ↦ .rat (∑ l : Fin (t i.1), if i.2.val = l.val + 1 then
       (x i.1 l : ℚ) else 0)) := by
    refine (b.len.pull h).sumQ fun D u v ↦ ?_
    exact (((j.pull u).eq (v.add (Run.one D))).ite
      ((b.pull (u.trans h)).entry v) (Run.zeroQ D)).congr fun _ ↦ by simp [apply_ite Value.rat]
  refine ((j.eq (Run.zero F)).ite (a.pull h) part).congr ?_
  rintro ⟨i,r⟩
  cases r using Fin.cases with
  | zero => simp
  | succ k => simp [← Fin.ext_iff]

theorem sameCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (u : SP E (fun i ↦ .idx (k i).val)) (v : SP E (fun i ↦ .idx (l i).val)) :
    SP E (fun i ↦ .bit (decide (P i (k i) = P i (l i)))) := by
  have x := a.get (i := k) u
  have y := a.get (i := l) v
  refine (x.len.all (R := fun i j ↦ pathMatrix (P i) (k i) j = pathMatrix (P i) (l i) j)
    (fun _ h j ↦ (((x.pull h).entry j).eqQ ((y.pull h).entry j)).iff (fun _ ↦ by norm_cast))).iff ?_
  exact fun i ↦ funext_iff.symm.trans pin_inj.eq_iff

theorem liveCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (u : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide (live (P i) (k i)))) := by
  refine ((Run.const E 3).all (R := fun i j ↦ P i j = P i (k i) → k i ≤ j) ?_).iff fun _ ↦ Iff.rfl
  intro _ h j
  exact ((sameCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (l := fun i ↦ k i.1)
    (a.pull h) j (u.pull h)).imp ((u.pull h).le j)).iff fun _ ↦ Iff.rfl

theorem pathCode (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i)))) :
    SP E (fun i ↦ .integerMatrix (pathMatrix (path (P i)))) := by
  refine (Run.const E 3).vec fun F h u ↦ ?_
  have alive := liveCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (a.pull h) u
  have x := (a.pull h).get (i := fun i ↦ i.2) u
  have ground := (x.len.all (R := fun i j ↦ pathMatrix (P i.1) i.2 j = 0) fun D m j ↦
      (((x.pull m).entry j).eqQ (Run.zeroQ D)).iff fun _ ↦ by norm_cast).iff
    (B := fun i ↦ P i.1 i.2 = none) fun i ↦ funext_iff.symm.trans pathMatrix_none.symm
  have first : SP F (fun i ↦ .rat (Terminals.pin (path (P i.1) i.2) 0)) := by
    refine ((alive.conj ground).ite (Run.oneQ F) (Run.zeroQ F)).congr ?_
    intro i; rw [atGround]; split <;> simp_all
  have rest : SP F (fun i ↦ .integerVector (fun v : Fin (t i.1) ↦
      Terminals.pin (path (P i.1) i.2) v.succ)) := by
    refine x.len.vector fun D l v ↦ ?_
    refine ((alive.pull l).ite ((x.pull l).entry v) (Run.zeroQ D)).congr fun i ↦ ?_
    simp only [atReal,pathMatrix, Matrix.of_apply]; split <;> simp_all
  refine (consCode first rest).congr fun i ↦ congrArg Value.integerVector ?_
  ext v
  cases v using Fin.cases <;> rfl

theorem fuseCode {x : Ω → Triple} (a : SP E (fun i ↦ .integerMatrix (pathMatrix (P i))))
    (b : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (fuse (P i) (x i))) := by
  refine (Run.const E 3).vector fun F h u ↦ ?_
  simp only [fuse_apply,Int.cast_sum]
  have alive := liveCode (P := fun i : Steps (fun _ : Ω ↦ 3) ↦ P i.1) (k := fun i ↦ i.2) (a.pull h) u
  refine (Run.const F 3).sumQ fun D l j ↦ ?_
  have same := sameCode (P := fun i : Steps (fun _ : Steps (fun _ : Ω ↦ 3) ↦ 3) ↦ P i.1.1) (k := fun i ↦ i.2) (l := fun i ↦ i.1.2)
    (a.pull (l.trans h)) j (u.pull l)
  refine (((alive.pull l).conj same).ite ((b.pull (l.trans h)).entry j) (Run.zeroQ D)).congr ?_
  intro i
  by_cases h : bin (P i.1.1) i.1.2 i.2
  · simp [h,h.1,h.2]
  · rw [ite_eq_right h]; unfold bin at h; rw [ite_eq_right h]; simp

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
