import GeneralDeltaIP.Pivot.Equations
import GeneralDeltaIP.Program.IntegralInput
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-!
# Charged construction of the pivot and equations

Two greedy scans are sufficient. All matrix entries, including the
signed adjugate, remain numerical registers. The only inverse used
is the inverse of the certified full-rank square pivot.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}

theorem basisCode (ha : SP E (fun i ↦ .mat (overQ (I i).A)))
    (h : ∀ i, (I i).Promised Δ) :
    SP E (fun i ↦ .mat (overQ (block (h i)))) ∧
    SP E (fun i ↦ .mat (overQ (selector (h i)))) := by
  have r := ha.greedyOrder ha.len.empty (fun i ↦ (h i).1)
  refine ⟨ha.pickRows r, (ha.len.identityMatrix.pickRows r).congr fun i ↦ ?_⟩
  apply congrArg Value.mat
  ext j k
  simp [selector, rows, overQ, Matrix.one_apply]

private theorem difference {n : Ω → ℕ} {X Y : ∀ i, Mat ℚ (n i) (n i)}
    (hx : SP E (fun i ↦ .mat (X i))) (hy : SP E (fun i ↦ .mat (Y i))) :
    SP E (fun i ↦ .mat (X i - Y i)) := by
  refine hx.len.vec fun _ l hi ↦ (hx.len.pull l).vector fun _ t hj ↦ ?_
  exact ((((hx.pull l).line hi).pull t).entry hj).subQ
    ((((hy.pull l).line hi).pull t).entry hj)

theorem residualCode (h : ∀ i, (I i).Promised Δ)
    (ha : SP E (fun i ↦ .mat (overQ (I i).A)))
    (hb : SP E (fun i ↦ .mat (overQ (block (h i)))))
    (hp : SP E (fun i ↦ .mat (overQ (selector (h i))))) :
    SP E (fun i ↦ .mat (overQ (K (h i)))) := by
  have inv := hb.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (h i)))
  have diag := ha.len.identityMatrix.matrixScale inv.fst
  have prod := (ha.matrixMul inv.snd hb.len).matrixMul hp ha.len
  exact (difference diag prod).congr fun i ↦ congrArg Value.mat (cast_K (h i)).symm

theorem dataCode (ha : SP E (fun i ↦ .integerMatrix (I i).A))
    (h : ∀ i, (I i).Promised Δ) :
    SP E (fun i ↦ (data (h i)).input) := by
  obtain ⟨b,p⟩ := basisCode (I := I) ha h
  have k := residualCode h ha b p
  have r := k.greedyOrder k.len.empty (fun i ↦ rank_K (h i))
  exact b.both (p.both (k.pickRows r))

/-- The supplied matrix is sufficient once the arithmetic unit is present. -/
theorem matrixAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (I i).A)) (h : ∀ i, (I i).Promised Δ) :
    Act E (fun i ↦ (data (h i)).input) :=
  mapAct u ha fun _ a ↦ dataCode (I := I) a h

theorem dataAct (arg : Act E (fun i ↦ (I i).input))
    (h : ∀ i, (I i).Promised Δ) (hn : ∀ i, 0 < (I i).n) :
    Act E (fun i ↦ (data (h i)).input) :=
  matrixAct (I := I) (Program.seedOfFull (I := I) arg (fun i ↦ (h i).1) hn) arg.fst h

theorem construction (Δ : ℕ) : Construction Δ := by
  let S := {I : Instance // I.Promised Δ ∧ 0 < I.n}
  let N := fun i : S ↦ i.val.m + i.val.n
  let src := fun i : S ↦ i.val.input
  have hw : Time N (fun i ↦ (src i).words) := Program.inputWords.pull (fun i : S ↦ i.val)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have out := dataAct (I := fun i : S ↦ i.val) arg (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i y ↦ ∃ F : Data i.val, y = F.input ∧ F.Valid Δ)
    out (fun i ↦ ⟨_,rfl,valid i.2.1⟩)
  exact ⟨q,d,e,fun I hI hn ↦ run ⟨I,hI,hn⟩⟩

end GroupOptimization.GeneralDeltaIP.Pivot
