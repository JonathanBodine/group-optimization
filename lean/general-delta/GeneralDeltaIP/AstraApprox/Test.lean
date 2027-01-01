import GeneralDeltaIP.AstraApprox.Intervals

/-! # Lemma 10.6. Normalize the omitted coordinate to one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortMinor PortSign Schur

variable {E F R : Type} {r m : ℕ}


open private unit_of_tu from GeneralDeltaIP.PortIntegral.Results

theorem test : Test := by
  intro E _ r m hr T A I tu h z
  have iden : (rat T).submatrix id I = 1 := by
    change (T.submatrix id I).map (Int.castRingHom ℚ) = _
    rw [h]
    ext; simp [Matrix.one_apply]
  have full : LinearIndependent ℚ (rat T).row := by
    apply LinearIndependent.of_comp (Replication.read ℚ I)
    exact linearIndependent_rows_of_det_ne_zero
      (show ((rat T).submatrix id I).det ≠ 0 by simp [iden])
  have ext : (extension (rat T) A).submatrix id (Sum.map I (Sum.inl : Fin r → Marker r)) = 1 := by
    ext (i|i) (j|j)
    · have e : rat T i (I j) = (1 : Matrix (Fin m) (Fin m) ℚ) i j :=
        congrArg (fun M ↦ M i j) iden
      simpa [extension,Matrix.one_apply] using e
    · simp [extension]
    · have e : A i (I j) = 0 := congrArg (fun M ↦ M i j) z
      simp [extension,e]
    simp [extension,J,Matrix.one_apply]
  rw [show (extension (rat T) A).IsTotallyUnimodular ↔ Units (extension (rat T) A) from
    ⟨of_tu,of_unit ext⟩,elimination A (unit_of_tu tu)]
  constructor
  · intro h x hx j one
    obtain ⟨B,b,onB⟩ := extend _ full _ hx _ one
    rw [← (PortMinor.clear _ A B b).2.2 j x hx.1 onB]
    exact (columns hr _).mp (h B b) j
  intro h B b
  apply (columns hr _).mpr
  intro j
  by_cases e : j ∈ Set.range B
  · obtain ⟨i,rfl⟩ := e
    exact .inl ((PortMinor.clear _ A B b).1 i)
  obtain ⟨x,hx,u⟩ := fundamental _ B b j e
  rw [(PortMinor.clear _ A B b).2.2 j x hx.1 u]
  exact h x hx j u.1

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal
