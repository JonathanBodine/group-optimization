import GeneralDeltaChallenges.RecoverIP
import GeneralDeltaIP.OddCompute.Results
import GeneralDeltaIP.GraphToGuide.Results

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open scoped Classical

private theorem bit_nonzero (q : ℚ) :
    ((OddPivot.bit q : ℚ) ≠ 0) ↔ ((OddPivot.bit q : ZMod 2) ≠ 0) := by
  have h : OddPivot.bit q = 0 ∨ OddPivot.bit q = 1 := by
    unfold OddPivot.bit
    omega
  rcases h with h | h <;> simp [h]

private theorem encode {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}
    (h : SP E (fun i ↦ .integerMatrix (OddPivot.reduce (A i)))) :
    SP E (fun i ↦ matrix ((OddPivot.reduce (A i)).map (Int.castRingHom (ZMod 2)))) := by
  refine h.len.vec fun _ l j ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun F t k ↦ ?_
  exact (((row.pull t).entry k).eqQ (Run.zeroQ F)).neg.iff fun i ↦
    bit_nonzero (A i.1.1 i.1.2 i.2)

theorem columnCode : ColumnCode := by
  intro D Ω E I data prom
  have mat : SP E (fun i ↦ .mat (overQ (I i).A)) := data.fst
  have tr : SP E (fun i ↦ .integerMatrix (I i).Aᵀ) := by
    refine (mat.transposed data.snd.snd.len).congr fun i ↦ ?_
    change Value.mat (overQ (I i).A)ᵀ = Value.mat (overQ (I i).Aᵀ)
    rw [overQ,overQ,Matrix.transpose_map]
  have full (i) : LinearIndependent ℚ (overQ (I i).Aᵀ).row := by
    change LinearIndependent ℚ (overQ (I i).A).col
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_cols,
      (prom i).1,Fintype.card_fin]
  obtain ⟨J,out,cert⟩ := OddPivot.compute D (H := fun i ↦ (I i).Aᵀ)
    (mat.len.both tr) full (fun i ↦ GraphGuide.capInput _ (prom i))
  refine ⟨_,encode (A := fun i ↦ OddPivot.chart (I i).Aᵀ (J i)) out.snd.snd,fun i ↦ ?_⟩
  rw [← GraphGuide.transposeRows]
  exact (cert i).span

end GroupOptimization.GeneralDeltaIP.RecoverGraph
