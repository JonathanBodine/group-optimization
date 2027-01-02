import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions
import GroupOptimization.DeltaModularIP.Shared.One.Binary
import GroupOptimization.DeltaModularIP.Shared.Panel.ProfileTransfer

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Schur Shared.Replication Shared.Separation
  Shared.Saturation Matrix

variable {X X' Y : Type} {t : ℕ}

/-- In addition to the residual columns, retain the determinant before
elimination. Its absolute value need not be one on the input shore. -/
private def boundedReplacementOfShore_aux_records (P : Panel X t) :
    Set (ℚ × Set (Fin t → ℚ)) :=
  {a | ∃ I, (P.A.submatrix id I).det ≠ 0 ∧
    ((P.A.submatrix id I).det, Set.range (residual P.A P.B I).col) = a}

private theorem boundedReplacementOfShore_aux_transfer (P : Panel X t) (P' : Panel X' t)
    (Q : Panel Y t) (h : boundedReplacementOfShore_aux_records P ⊆
      boundedReplacementOfShore_aux_records P') :
    magnitudes (P.matrix Q) ⊆ magnitudes (P'.matrix Q) := by
  rintro d ⟨hd, f, hf⟩
  have hn : ((P.matrix Q).submatrix id f).det ≠ 0 := by
    intro hz
    exact hd (hf.symm.trans (by rw [hz, abs_zero]))
  let C := fromRows Q.B Q.A
  obtain ⟨I, g, hI, he⟩ := select_private (A := P.A) (B := P.B) (C := C) f hn
  change |((block P.A P.B C).submatrix id f).det| = d at hf
  rw [he, det_block _ _ _ _ _ hI, abs_mul] at hf
  obtain ⟨I', hI', eq⟩ := h (a := ((P.A.submatrix id I).det,
    Set.range (residual P.A P.B I).col)) ⟨I, hI, rfl⟩
  obtain ⟨ha, hs⟩ := Prod.mk.inj eq
  have hne : |((remaining P.A P.B C I).submatrix id g).det| ≠ 0 := by
    intro hz
    exact hd (hf.symm.trans (by rw [hz, mul_zero]))
  obtain ⟨_, g', hg⟩ := remaining_mono C hs.ge ⟨hne, g, rfl⟩
  refine ⟨hd, Sum.elim (Sum.inl ∘ I') g', ?_⟩
  rw [Panel.matrix, det_block _ _ _ _ _ hI', abs_mul, ha, hg]
  exact hf

private def boundedReplacementOfShore_aux_admissible [Fintype X] (D : ℕ) (P : Panel X t) :=
  Binary.Regular P.side.space ∧ Binary.Regular P.side.privateSpace ∧
    ∃ (Y : Type) (_ : Fintype Y) (Q : Panel Y t), Q.Exterior ∧ Cap.AtMost (P.join Q) D

private theorem boundedReplacementOfShore_aux_finite (D t : ℕ) :
    {a : Set (ℚ × Set (Fin t → ℚ)) × Panel.Profile t |
      ∃ (X : Type) (_ : Fintype X) (P : Panel X t),
        boundedReplacementOfShore_aux_admissible D P ∧
          (boundedReplacementOfShore_aux_records P, P.profile) = a}.Finite := by
  let R := insert (0 : ℚ) (Display.ratio D ∪ Neg.neg '' Display.ratio D)
  have hR : R.Finite :=
    ((Display.ratio_finite D).union ((Display.ratio_finite D).image Neg.neg)).insert 0
  let T := (fun p : ℚ × ℚ ↦ p.1 / p.2) '' (R ×ˢ R)
  have hT : T.Finite := (hR.prod hR).image _
  have hvec := (Set.Finite.pi (fun _ : Fin t ↦ hT)).powerset
  have hcomp := Set.Finite.pi
    (fun j : Fin (4 * t + 1) ↦ (Panel.datum_finite t j.val).powerset)
  refine ((hR.prod hvec).powerset.prod (hvec.powerset.prod hcomp)).subset ?_
  rintro _ ⟨X, inst, P, ⟨_, _, Y, inst', Q, he, hd⟩, rfl⟩
  have signed (d : ℚ) (f) (hf : ((P.matrix Q).submatrix id f).det = d) : d ∈ R := by
    by_cases hz : d = 0
    · exact Or.inl hz
    have hr : |d| ∈ Display.ratio D := Display.magnitudes_subset_ratio
      (P.unit_minor Q he) hd ⟨abs_ne_zero.mpr hz, f, by rw [hf]⟩
    rcases le_total 0 d with hp | hn
    · exact Or.inr (.inl (abs_of_nonneg hp ▸ hr))
    · exact Or.inr (.inr ⟨_, hr, by rw [abs_of_nonpos hn, neg_neg]⟩)
  have det (I : Fin P.p → X) (hI : (P.A.submatrix id I).det ≠ 0) :
      (P.A.submatrix id I).det ∈ R := by
    obtain ⟨H, hH⟩ := he
    apply signed _ (Sum.elim (Sum.inl ∘ I) (Sum.inr ∘ Sum.elim H Q.I))
    rw [Panel.matrix, det_block _ _ _ _ _ hI]
    change _ * ((fromRows Q.B Q.A).submatrix id (Sum.elim H Q.I)).det = _
    rw [Q.exterior_minor H hH, mul_one]
  have vec (I : Fin P.p → X) (hI : (P.A.submatrix id I).det ≠ 0) :
      Set.range (residual P.A P.B I).col ⊆ Set.univ.pi (fun _ ↦ T) := by
    rintro _ ⟨x, rfl⟩ i _
    obtain ⟨f, hf⟩ := P.residual_minor Q he I hI x i
    refine ⟨(_, _), ⟨signed _ f hf, det I hI⟩, ?_⟩
    exact mul_div_cancel_left₀ _ hI
  refine ⟨?_, ?_, fun _ _ _ hd ↦ ⟨X, P, hd⟩⟩
  · rintro _ ⟨I, hI, rfl⟩
    exact ⟨det I hI, vec I hI⟩
  · rintro _ ⟨I, hI, rfl⟩
    exact vec I hI

private theorem boundedReplacementOfShore_aux_choose (D t : ℕ) :
    ∃ n : ℕ, ∀ {X : Type} [Fintype X] (P : Panel X t),
      boundedReplacementOfShore_aux_admissible D P →
      ∃ (X' : Type) (_ : Fintype X') (P' : Panel X' t), Nat.card X' ≤ n ∧
        Binary.Regular P'.side.space ∧ Binary.Regular P'.side.privateSpace ∧
        boundedReplacementOfShore_aux_records P' = boundedReplacementOfShore_aux_records P ∧
        P'.profile = P.profile := by
  let sizes (a : Set (ℚ × Set (Fin t → ℚ)) × Panel.Profile t) : Set ℕ :=
    {n | ∃ (X : Type) (_ : Fintype X) (P : Panel X t),
      boundedReplacementOfShore_aux_admissible D P ∧
        (boundedReplacementOfShore_aux_records P, P.profile) = a ∧ Nat.card X = n}
  obtain ⟨n, hn⟩ := ((boundedReplacementOfShore_aux_finite D t).image
    (fun a ↦ sInf (sizes a))).bddAbove
  refine ⟨n, ?_⟩
  intro X inst P hp
  have h : (sizes (boundedReplacementOfShore_aux_records P, P.profile)).Nonempty :=
    ⟨_, X, inst, P, hp, rfl, rfl⟩
  obtain ⟨X', inst', P', hr, he, hs⟩ := Nat.sInf_mem h
  exact ⟨X', inst', P', hs.trans_le (hn ⟨_, ⟨X, inst, P, hp, rfl⟩, rfl⟩),
    hr.1, hr.2.1, Prod.mk.inj he⟩

private theorem boundedReplacementOfShore_aux_join [Fintype X] [Fintype Y]
    (P : Panel X t) (Q : Panel Y t) :
    Binary.cutOrder (P.join Q) (Set.range Sum.inl) = t ∧
      right (P.join Q) = Display.space Q.A := by
  have lo := One.order_le (P.join Q) (Set.range Sum.inl)
  rw [Panel.modTwo_join, Trace.cutOrder_glue, Nat.card_fin] at lo
  have rank := rank_eq (P.join Q)
  have dim := finrank_modTwo (P.join Q)
  rw [Panel.modTwo_join, Trace.finrank_glue, Nat.card_fin, P.section_eq, Q.section_eq,
    finrank_modTwo, finrank_modTwo] at dim
  have l : Display.space P.A ≤ left (P.join Q) := fun _ hx ↦ P.private_left Q hx
  have r : Display.space Q.A ≤ right (P.join Q) := fun _ hy ↦ P.private_right Q hy
  have := Submodule.finrank_mono l
  have := Submodule.finrank_mono r
  exact ⟨by omega, (Submodule.eq_of_le_of_finrank_le r (by omega)).symm⟩

private theorem boundedReplacementOfShore_aux_proj (P : Panel X t) (P' : Panel X' t)
    (Q : Panel Y t) : copies (P.join Q) Sum.inr ≤ copies (P'.join Q) Sum.inr := by
  rw [copies, Panel.join, Display.space, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨i | i | i, rfl⟩, rfl⟩
  · exact Submodule.zero_mem _
  · exact ⟨_, P'.shared_row Q i, rfl⟩
  · exact ⟨_, P'.private_right Q (Submodule.subset_span ⟨i, rfl⟩), rfl⟩

private theorem boundedReplacementOfShore_aux_unchanged {K E : Type} [Field K]
    (S : Set E) (L : Submodule K (E → K)) (W : Submodule K (X ⊕ ↥(Sᶜ) → K))
    (hp : copies W Sum.inr = copies (copies L (Equiv.Set.sumCompl S)) Sum.inr)
    (hs : right W = right (copies L (Equiv.Set.sumCompl S))) :
    Unchanged S L W := by
  rw [copies_inr_relabel] at hp
  rw [right_relabel] at hs
  refine ⟨hp, ?_⟩
  rw [sect_eq, ← hs]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    have eq : rightIn K X ↥(Sᶜ) (read K Sum.inr z) = z := by
      funext j
      cases j with
      | inl i => exact (congrFun (LinearMap.mem_ker.mp hz0) i).symm
      | inr i => rfl
    exact Submodule.mem_comap.mpr (eq.symm ▸ hz : rightIn K X ↥(Sᶜ) (read K Sum.inr z) ∈ W)
  · intro hy
    exact ⟨_, ⟨show rightIn K X ↥(Sᶜ) y ∈ W from hy, LinearMap.mem_ker.mpr rfl⟩, rfl⟩

end
open Shared.Replication Shared.Separation Shared.Saturation in
/-- Proposition 7.2 (Bounded replacement of a shore). Replace S by a bounded
shore preserving μ, symmetric distance to regularity, both cut orders, both
spaces on the opposite shore and regularity on the new shore. -/
theorem boundedReplacementOfShore (D b : ℕ) (hD : 1 ≤ D) :
    ∃ M : ℕ, ∀ (E : Type) [Fintype E] (L : RationalSpace E) (S : Set E),
      μ L ≤ D → conn L S = conn (bin L) S → conn (bin L) S ≤ b →
      Regular (sect (bin L) S) → Regular (proj (bin L) S) →
      ∃ (S' : Type) (_ : Fintype S') (L' : RationalSpace (S' ⊕ ↥(Sᶜ))),
        let A := Set.range (Sum.inl : S' → S' ⊕ ↥(Sᶜ))
        Nat.card S' ≤ M ∧ μ L' = μ L ∧ sdreg (bin L') = sdreg (bin L) ∧
          conn L' A = conn (bin L') A ∧ conn (bin L') A = conn L S ∧
          Unchanged S L L' ∧ Unchanged S (bin L) (bin L') ∧
          Regular (sect (bin L') A) ∧ Regular (proj (bin L') A) := by
  choose size rep using boundedReplacementOfShore_aux_choose D
  refine ⟨(Finset.range (b + 1)).sup size, ?_⟩
  intro E inst L S hμ hcut hb hs hp
  rw [conn_eq, conn_eq, bin_eq] at hcut
  obtain ⟨hs₁, _⟩ := One.exact_of_order_eq L S hcut.symm
  obtain ⟨hs₂, _⟩ := One.exact_of_order_eq L Sᶜ (by
    rw [Binary.cutOrder_compl, Binary.cutOrder_compl, hcut])
  let e := Equiv.Set.sumCompl S
  obtain ⟨P, Q, he, hj, hP, _, hpr, _⟩ := coordinates _ _
    (exact_relabel L S hs₁ hs₂) (rank_relabel L S)
  have hd : Cap.AtMost (P.join Q) D := by
    rw [hj]
    exact (atMost_copies_iff e.surjective).mpr (μ_le_iff.mp hμ)
  have hr : Binary.Regular P.side.space := by
    rw [hpr, modTwo_copies e.surjective, copies_inl_relabel]
    exact hp
  have hpriv : Binary.Regular P.side.privateSpace := by
    rw [P.section_eq, hP, left_relabel, ← hs₁]
    exact hs
  obtain ⟨X, inst', P', hn, hr', hpriv', hrec, hprof⟩ :=
    rep _ P ⟨hr, hpriv, _, inferInstance, Q, he, hd⟩
  have hmag : Schur.magnitudes (P'.matrix Q) = Schur.magnitudes (P.matrix Q) :=
    Set.Subset.antisymm (boundedReplacementOfShore_aux_transfer _ _ _ hrec.le)
      (boundedReplacementOfShore_aux_transfer _ _ _ hrec.ge)
  have hh := boundedReplacementOfShore_aux_join P' Q
  have hb' : Binary.cutOrder L S ≤ b := by rwa [hcut, ← bin_eq, ← conn_eq]
  have hcost : Binary.regularCost (modTwo (P'.join Q)) = Binary.regularCost (modTwo (P.join Q)) := by
    rw [Panel.modTwo_join, Panel.modTwo_join]
    exact le_antisymm (Panel.transfer_minimum Q hr hprof.symm) (Panel.transfer_minimum Q hr' hprof)
  refine ⟨X, inst', P'.join Q, hn.trans (Finset.le_sup (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hb'))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [μ_eq_rho, μ_eq_rho, Panel.join, Display.rho_eq hmag ⟨1, P'.unit_minor Q he⟩]
    change Cap.rho (P.join Q) = _
    rw [hj, rho_copies e.surjective]
  · rw [sdreg_eq, sdreg_eq, bin_eq, bin_eq, hcost, hj, modTwo_copies e.surjective,
      Binary.regularCost_equiv]
  · rw [conn_eq, conn_eq, hh.1, bin_eq, Panel.modTwo_join, Trace.cutOrder_glue, Nat.card_fin]
  · rw [conn_eq, conn_eq, bin_eq, Panel.modTwo_join, Trace.cutOrder_glue, Nat.card_fin]
  · apply boundedReplacementOfShore_aux_unchanged
    · rw [← hj]
      exact le_antisymm (boundedReplacementOfShore_aux_proj _ _ _)
        (boundedReplacementOfShore_aux_proj _ _ _)
    · rw [← hj, hh.2, (boundedReplacementOfShore_aux_join P Q).2]
  · apply boundedReplacementOfShore_aux_unchanged
    · rw [bin_eq, bin_eq, ← modTwo_copies e.surjective, ← hj, Panel.modTwo_join,
        Panel.modTwo_join, Trace.copies_glue_inr, Trace.copies_glue_inr]
    · rw [bin_eq, bin_eq, ← modTwo_copies e.surjective, ← hj, Panel.modTwo_join,
        Panel.modTwo_join]
      ext y
      exact (Trace.mem_glue_right P'.side Q.side y).trans (Trace.mem_glue_right P.side Q.side y).symm
  · rw [regular_iff, sect_eq, bin_eq, Panel.modTwo_join,
      ← Binary.regular_copies_equiv_iff (Trace.inlEquiv _ _), Trace.section_glue_inl]
    exact hpriv'
  · rw [regular_iff, proj_eq, bin_eq, Panel.modTwo_join,
      ← Binary.regular_copies_equiv_iff (Trace.inlEquiv _ _), Trace.project_glue_inl]
    exact hr'

end GroupOptimization.DeltaModularIP
end
