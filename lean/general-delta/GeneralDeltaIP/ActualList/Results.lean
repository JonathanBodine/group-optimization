import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaIP.ActualCode.Results

/-! # Selecting and transposing the columns that satisfy rational relations -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP IP Gain.Reading
open scoped Classical

private theorem listedMask {Ω : Type} {E : Env Ω} {N m b : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {B : ∀ i, Fin (b i) → Fractions (N i)}
    (data : SP E (fun i ↦ raw (A i))) (rels : SP E (fun i ↦ listData (B i))) :
    SP E (fun i ↦ .mask (keep (A i) (listed (B i)))) := by
  have matrix : SP E (fun i ↦ .mat (overQ (A i))) := data.snd
  refine data.fst.mask fun _ l v ↦ ?_
  have col := (matrix.pull l).matrixColumn v
  refine ((rels.len.pull l).all (R := fun i j ↦
    (overQ (A i.1)).col i.2 ⬝ᵥ (B i.1 j).val = 0) ?_).iff ?_
  · intro D r j
    have row : SP D (fun i ↦ .fractions (B i.1.1 i.2)) :=
      (rels.pull (r.trans l)).get (i := fun i ↦ i.2) j
    exact ((col.pull r).dot row.fractionValues).eqQ (Run.zeroQ D)
  intro i
  simp [keep,listed,overQ]

theorem filterList : FilterList := by
  intro Ω E N m b A B data rels simple
  let S := fun i ↦ keep (A i) (listed (B i))
  obtain ⟨p,s,chosen,code⟩ := selectCode data.fst data.snd (listedMask data rels) simple
  let index := fun i ↦ slots (S i) ∘ s i
  refine ⟨p,index,fun i ↦ chosenKeeps (A i) (S i) (s i) (simple i) (chosen i),?_⟩
  have picked : SP E (fun i ↦ .mat (overQ ((A i).submatrix id (index i)))) := code.snd.snd
  exact code.fst.both (picked.transposed code.snd.fst)

end GroupOptimization.GeneralDeltaIP.Actual
