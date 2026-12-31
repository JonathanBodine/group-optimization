import GeneralDeltaChallenges.Readings
import GeneralDeltaIP.BlockRead.Results

/-! # Computing the constant offset of the signed readings

The rows of the projection belong to the equation space, so their
readings are fixed on the entire fiber. Both inputs to the block reader
use this same projection. Its column count is the row count of the
incidence matrix, available even when the left inverse has no rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Cap GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n : Ω → ℕ}

private def offsetBlocks {N : ℕ} (B : Chart N) : Duo N :=
  ⟨fun _ ↦ false, fun _ ↦ ⟨N, B.proj, .bit false⟩⟩

private theorem offsetInput {E : Env Ω} {B : ∀ i, Chart (n i)}
    (info : SP E (fun i ↦ (B i).input)) :
    SP E (fun i ↦ (offsetBlocks (B i)).input) := by
  have a : SP E (fun i ↦ .mat (overQ (B i).A)) := info.fst
  have r : SP E (fun i ↦ .mat (overQ (B i).R)) := info.snd
  have one := a.len.identityMatrix
  have prod := a.matrixMul r a.len
  have diff : SP E (fun i ↦ .mat (1 - overQ (B i).A * overQ (B i).R)) := by
    refine a.len.vec fun _ l j ↦ (a.len.pull l).vector fun _ t k ↦ ?_
    exact ((((one.pull l).line j).pull t).entry k).subQ
      ((((prod.pull l).line j).pull t).entry k)
  have mat : SP E (fun i ↦ .mat (overQ (B i).proj)) := by
    refine diff.congr fun i ↦ congrArg Value.mat ?_
    unfold Chart.proj overQ
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact map_sub _
  have block := mat.both (Run.no E)
  exact (a.len.vec fun D _ _ ↦ Run.no D).both (block.both block)

theorem offsetCode {src : Ω → Value} {J : Ω → Base}
    {B : ∀ i, Chart (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (space : ∀ i, rowSpace (J i).T = rowSpace (B i).proj)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (extra : Binary src (fun i ↦ (B i).input)) :
    ∃ z : ∀ i, Fin (J i).n → ℤ, Binary src (fun i ↦ .integerVector (z i)) ∧
      ∀ i x, (J i).T *ᵥ x = (J i).f → (B i).proj *ᵥ x = z i := by
  have parts := Binary.map arg.fst extra fun _ h ↦ offsetInput (B := B) h
  have same (i) : rowSpace (J i).T = (offsetBlocks (B i)).space := by
    simp only [Duo.space, offsetBlocks, sup_idem, space i]
  obtain ⟨u,code,ok⟩ := Duo.targets full same arg parts
  exact ⟨fun i ↦ u i false, code false, fun i x h ↦ ok i x h false⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
