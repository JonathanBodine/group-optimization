import GeneralDeltaChallenges.SignedBlock
import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.ReadingProgram.Prepare
import GeneralDeltaIP.ReadingBuildCode.Results
import GeneralDeltaIP.Complement.Results

/-! # Compiling a nearby signed reading into a comparison

Compute the left inverse and select independent rows of the projection.
The comparison keeps the original raw reading as its auxiliary data.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Cap GroupSFM GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

private theorem projectionCode {Ω : Type} {E : Env Ω} {n m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℤ}
    (simple : ∀ i e, Simple (A i e))
    (data : SP E (fun i ↦ raw (A i))) :
    SP E (fun i ↦ .integerMatrix (prepare (A i)).proj) := by
  have a : SP E (fun i ↦ .mat (overQ (prepare (A i)).A)) := data.snd
  have r : SP E (fun i ↦ .mat (overQ (prepare (A i)).R)) :=
    buildCode (A := A) data.fst data.snd (fun i t ↦ (build_sound (simple i) t).small)
  have one := a.len.identityMatrix
  have prod := a.matrixMul r a.len
  have diff : SP E (fun i ↦ .mat (1 - overQ (prepare (A i)).A * overQ (prepare (A i)).R)) := by
    refine a.len.vec fun _ l j ↦ (a.len.pull l).vector fun _ t k ↦ ?_
    exact ((((one.pull l).line j).pull t).entry k).subQ
      ((((prod.pull l).line j).pull t).entry k)
  change SP E (fun i ↦ .mat (overQ (prepare (A i)).proj))
  refine diff.congr fun i ↦ congrArg Value.mat ?_
  unfold Chart.proj overQ
  rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact map_sub _

theorem signedBlock : SignedBlock := by
  intro D k
  apply Cut.compile
  let Ω := Cut.Source (nearMatrix D k) D
  let src := fun i : Ω ↦ i.input
  have arg : Binary src src := Binary.arg _ _
  choose Y suppliedY dist using fun i : Ω ↦ i.valid
  choose m A eq spaceEq simple root using fun i ↦ (suppliedY i).2
  have data : Binary src (fun i ↦ raw (A i)) := arg.snd.snd.snd.congr eq
  have proj := Binary.map arg.fst data fun _ a ↦ projectionCode (A := A) simple a
  let Z := fun i : Ω ↦ (0 : Matrix (Fin 0) (Fin i.n) ℤ)
  have empty : Binary src (fun i ↦ .integerMatrix (Z i)) := by
    refine Binary.map arg.fst arg.snd.fst fun E n ↦ (Run.zero E).vec fun _ l _ ↦ ?_
    exact (n.pull l).vector fun F _ _ ↦ (Run.zero F).castQ
  have zero (i) : rowSpace (Z i) = ⊥ := by simp [rowSpace]
  have indep (i) : LinearIndependent ℚ (overQ (Z i)).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    change Fintype.card (Fin 0) = Module.finrank ℚ (rowSpace (Z i))
    rw [zero]
    simp
  obtain ⟨r,P,pc,hp⟩ := complementCode arg.fst empty proj indep
  let B := fun i : Ω ↦ (⟨0 + r i,stack (Z i) (P i),i.z⟩ : Block i.n)
  have code : Binary src (fun i ↦ (B i).input) :=
    (stackCode arg.fst empty pc).pair arg.snd.snd.snd
  refine code.result fun i ↦ ⟨B i,rfl,?_⟩
  have cap : rho (space (A i)) ≤ D := (spaceEq i) ▸ (suppliedY i).1
  have same : rowSpace (B i).T = Y i := by
    change rowSpace (stack (Z i) (P i)) = Y i
    rw [(hp i).span,zero,bot_sup_eq,spaceEq i,(prepared _ (simple i) (root i) cap).1]
  refine ⟨⟨(hp i).full,?_,?_⟩,?_,by simp⟩
  · rw [same]
    exact (suppliedY i).1
  · rw [same]
    exact suppliedY i
  rw [same]
  exact dist i

end GroupOptimization.GeneralDeltaIP.Gain.Reading
