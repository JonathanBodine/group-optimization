import GeneralDeltaIP.Profile.Replacement
import GeneralDeltaIP.Profile.Finite

/-!
# Finite panel data without a unit private-minor hypothesis

Lemma 3.4(2) needs replacement even if the rational section has cap
larger than one. We keep the existing Schur residual-column sets, tagging
each set with the absolute determinant of the chosen private basis. Both
the tag and the nonzero residual magnitudes are ratios of two full minors.
The old comparison data, which concern regular competitors, work unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Schur Matrix Binary Cap Panel Saturation

variable {X X' Y : Type} {t D : ℕ} (P : Panel X t) (Q : Panel Y t)

def weighted : Set (ℚ × Set (Fin t → ℚ)) :=
  {z | ∃ I : Fin P.p → X, (P.A.submatrix id I).det ≠ 0 ∧
    z = (|(P.A.submatrix id I).det|, Set.range (residual P.A P.B I).col)}

def recorded (D : ℕ) : Prop :=
  ∀ z ∈ weighted P, z.1 ∈ Display.ratio D ∧
    ∀ v ∈ z.2, ∀ i, v i ≠ 0 → |v i| ∈ Display.ratio D

theorem private_magnitude (he : Q.Exterior)
    (I : Fin P.p → X) (hi : (P.A.submatrix id I).det ≠ 0) :
    |(P.A.submatrix id I).det| ∈ magnitudes (P.matrix Q) := by
  obtain ⟨H, hH⟩ := he
  refine ⟨abs_ne_zero.mpr hi, Sum.elim (Sum.inl ∘ I) (Sum.inr ∘ Sum.elim H Q.I), ?_⟩
  rw [Panel.matrix, det_block _ _ _ _ _ hi]
  change |(P.A.submatrix id I).det * ((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det| = _
  rw [Q.exterior_minor H hH, mul_one]

theorem recorded_of_cap [Fintype X] [Fintype Y] (he : Q.Exterior)
    (hd : AtMost (P.join Q) D) : recorded P D := by
  rintro _ ⟨I, hi, rfl⟩
  have hm := private_magnitude P Q he I hi
  refine ⟨Display.magnitudes_subset_ratio (P.unit_minor Q he) hd hm, ?_⟩
  rintro _ ⟨x, rfl⟩ i hx
  obtain ⟨f,hf⟩ := P.residual_minor Q he I hi x i
  have h : |(P.A.submatrix id I).det| * |residual P.A P.B I i x| ∈ magnitudes (P.matrix Q) := by
    exact ⟨mul_ne_zero hm.1 (abs_ne_zero.mpr hx), f, by rw [hf, abs_mul]⟩
  obtain ⟨a, ha, b, hb, heq⟩ := Display.ratio_of_magnitudes h hm
  have bound := atMost_iff_spectrum.mp hd
  rw [mul_div_cancel_left₀ _ hm.1] at heq
  exact ⟨a, b, pos_of_mem_spectrum ha, bound a ha, pos_of_mem_spectrum hb, bound b hb, heq⟩

theorem untag : records P.A P.B = Prod.snd '' weighted P := by
  ext S
  constructor
  · rintro ⟨I, hi, rfl⟩
    exact ⟨_, ⟨I, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨I, hi, rfl⟩, rfl⟩
    exact ⟨I, hi, rfl⟩

theorem weighted_finite (D t : ℕ) :
    {W : Set (ℚ × Set (Fin t → ℚ)) | ∃ (X : Type) (P : Panel X t),
      recorded P D ∧ weighted P = W}.Finite := by
  let K : Set ℚ := insert 0 (Display.ratio D ∪ Neg.neg '' Display.ratio D)
  have hk : K.Finite :=
    ((Display.ratio_finite D).union ((Display.ratio_finite D).image Neg.neg)).insert 0
  have hf : (Set.univ.pi (fun _ : Fin t ↦ K)).Finite := Set.Finite.pi fun _ ↦ hk
  refine ((Display.ratio_finite D).prod hf.powerset).powerset.subset ?_
  rintro _ ⟨X, P, hp, rfl⟩ z hz
  refine ⟨(hp z hz).1, ?_⟩
  intro v hv i _
  by_cases h : v i = 0
  · exact Or.inl h
  have ha := (hp z hz).2 v hv i h
  apply Or.inr
  rcases le_total 0 (v i) with hpos | hneg
  · exact Or.inl (abs_of_nonneg hpos ▸ ha)
  · exact Or.inr ⟨|v i|, ha, by rw [abs_of_nonpos hneg, neg_neg]⟩

/-- Each full minor on a block display can be transported using its
private determinant tag and its Schur residual columns. -/
theorem weighted_mono (P' : Panel X' t) (he : weighted P ⊆ weighted P') :
    magnitudes (P.matrix Q) ⊆ magnitudes (P'.matrix Q) := by
  rintro d ⟨hd, f, hf⟩
  have hn : ((P.matrix Q).submatrix id f).det ≠ 0 := by
    intro h
    exact hd (hf.symm.trans (by rw [h, abs_zero]))
  obtain ⟨I, g, hi, hdet⟩ := select_private f hn
  obtain ⟨I', hi', hp⟩ := he (show (|(P.A.submatrix id I).det|,
    Set.range (residual P.A P.B I).col) ∈ weighted P from ⟨I, hi, rfl⟩)
  obtain ⟨ha, hr⟩ := Prod.mk.inj hp
  let C := fromRows Q.B Q.A
  unfold Panel.matrix at hf
  rw [hdet, det_block _ _ _ _ _ hi, abs_mul] at hf
  have hne : |((remaining P.A P.B C I).submatrix id g).det| ≠ 0 := by
    intro hz
    exact hd (hf.symm.trans (by rw [hz, mul_zero]))
  have hm : |((remaining P.A P.B C I).submatrix id g).det| ∈
      magnitudes (remaining P.A P.B C I) := ⟨hne, g, rfl⟩
  obtain ⟨_, g', hg'⟩ := remaining_mono C hr.subset hm
  refine ⟨hd, Sum.elim (Sum.inl ∘ I') g', ?_⟩
  rw [Panel.matrix, det_block _ _ _ _ _ hi', abs_mul, ← ha, hg']
  exact hf

theorem weighted_spectrum [Fintype X] [Fintype X'] [Fintype Y] (P' : Panel X' t)
    (he : weighted P = weighted P') (hq : Q.Exterior) :
    spectrum (P.join Q) = spectrum (P'.join Q) :=
  Display.spectrum_eq (Set.Subset.antisymm (weighted_mono P Q P' he.subset)
    (weighted_mono P' Q P he.symm.subset)) ⟨1, P.unit_minor Q hq⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
