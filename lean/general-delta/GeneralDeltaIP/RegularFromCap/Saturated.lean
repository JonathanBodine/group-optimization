import GeneralDeltaChallenges.RegularFromCap
import GeneralDeltaIP.OddCompute.Results
import GeneralDeltaIP.Cap.Bounds

/-! # Extracting independent integral rows before saturated reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix Polyhedra IP Module GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode
open scoped Classical

variable {r n : ℕ}

private def independent (H : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin (overQ H).rank) (Fin n) ℤ :=
  H.submatrix (Greedy.order (overQ H) ∅ rfl) id

private theorem sameRows (H : Matrix (Fin r) (Fin n) ℤ) :
    Cap.Presents (independent H) (Cap.rowSpace H) := by
  have li : LinearIndependent ℚ (overQ (independent H)).row :=
    (Greedy.order_spec (overQ H) ∅ rfl).2
  refine ⟨li,Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ H) ∅ rfl i,rfl⟩
  change finrank ℚ (Submodule.span ℚ (Set.range (overQ H).row)) ≤
    finrank ℚ (Submodule.span ℚ (Set.range (overQ (independent H)).row))
  rw [finrank_span_eq_card li,Fintype.card_fin,← rank_eq_finrank_span_row]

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

theorem saturatedCode : SaturatedCode := by
  intro D Ω E r n H data cap
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have selected : SP E (fun i ↦ OddPivot.input (independent (H i))) :=
    data.fst.both (mat.pickRows ids)
  have bound (i) : Cap.rho (Cap.rowSpace (independent (H i))) ≤ D := by
    rw [(sameRows _).2,Cap.rho_le_iff]
    exact cap i
  obtain ⟨J,code,cert⟩ := OddPivot.compute D selected (fun i ↦ (sameRows (H i)).1) bound
  refine ⟨_,encode (A := fun i ↦ OddPivot.chart (independent (H i)) (J i)) code.snd.snd,?_⟩
  intro i
  rw [← (sameRows (H i)).2]
  exact (cert i).span

end GroupOptimization.GeneralDeltaIP.RecoverRegular
