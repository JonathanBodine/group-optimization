import GeneralDeltaIP.Record.Minor
import GeneralDeltaIP.Panel.Basic
import GeneralDeltaIP.Display.Results

/-! # Bounding the records uniformly in the size of the wing -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Panel

open Matrix Schur

variable {X Y : Type} {t : ℕ}

theorem bounded [Fintype X] [Fintype Y] (P : Panel X t) (Q : Panel Y t) {D : ℕ}
    (he : Q.Exterior) (hA : Cap.AtMost (Display.space P.A) 1)
    (hd : Cap.AtMost (P.join Q) D) : P.Bounded D := by
  have h1 : 1 ∈ magnitudes P.A := ⟨one_ne_zero, P.I, by rw [P.pivot, det_one, abs_one]⟩
  have hu := Display.unitFull_of_cap_one h1 hA
  refine ⟨hu, ?_⟩
  rintro _ ⟨I, hI, rfl⟩ _ ⟨x, rfl⟩ i hi
  obtain ⟨f, hf⟩ := P.residual_minor Q he I hI x i
  apply Display.magnitudes_subset_ratio (P.unit_minor Q he) hd
  refine ⟨abs_ne_zero.mpr hi, f, ?_⟩
  rw [hf, abs_mul, hu I hI, one_mul]
  rfl

/-- Two powersets suffice after bounding the coordinates of each vector.
The row and column counts of the private block never enter this bound. -/
theorem bounded_records (D t : ℕ) :
    {R : Set (Set (Fin t → ℚ)) | ∃ (X : Type) (P : Panel X t),
      P.Bounded D ∧ Schur.records P.A P.B = R}.Finite := by
  let K : Set ℚ := insert 0 (Display.ratio D ∪ Neg.neg '' Display.ratio D)
  have hk : K.Finite :=
    ((Display.ratio_finite D).union ((Display.ratio_finite D).image Neg.neg)).insert 0
  have hf : (Set.univ.pi (fun _ : Fin t => K)).Finite := Set.Finite.pi fun _ => hk
  refine hf.powerset.powerset.subset ?_
  rintro _ ⟨X, P, hP, rfl⟩ S hS v hv i _
  by_cases hz : v i = 0
  · exact Or.inl hz
  have h := hP.2 S hS v hv i hz
  apply Or.inr
  rcases le_total 0 (v i) with hpos | hneg
  · exact Or.inl (abs_of_nonneg hpos ▸ h)
  · exact Or.inr ⟨|v i|, h, by rw [abs_of_nonpos hneg, neg_neg]⟩

theorem recordBound : RecordBound :=
  ⟨fun P Q => P.bounded Q, bounded_records⟩

end GroupOptimization.GeneralDeltaIP.Panel
