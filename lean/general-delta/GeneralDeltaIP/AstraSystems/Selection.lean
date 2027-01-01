import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaIP.Paper6.SignedMinor

/-! # Lemma 18.1. Extend a private row basis by a subset of the coupling rows. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}


theorem enumerate {α : Type} [Finite α] (S : Set α) :
    ∃ k : ℕ, ∃ i : Fin k → α, Injective i ∧ Set.range i = S := by
  let _ := Fintype.ofFinite S
  let e := (Fintype.equivFin S).symm
  exact ⟨_,Subtype.val ∘ e,Subtype.val_injective.comp e.injective,
    by rw [e.surjective.range_comp,Subtype.range_coe]⟩

def combine (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin t) (Fin n) ℤ) :=
  (M.fromRows P).submatrix finSumFinEquiv.symm id

theorem combine_row (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin t) (Fin n) ℤ) :
    (overQ (combine M P)).row =
      Sum.elim (overQ M).row (overQ P).row ∘ finSumFinEquiv.symm := by
  funext i j
  simp only [combine,overQ,Matrix.row,Function.comp_apply,map_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> rfl

theorem combine_space (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin t) (Fin n) ℤ) :
    Cap.rowSpace (combine M P) = Cap.rowSpace M ⊔ Cap.rowSpace P := by
  change Submodule.span ℚ (Set.range (overQ (combine M P)).row) = _
  rw [combine_row,finSumFinEquiv.symm.surjective.range_comp,Set.Sum.elim_range,
    Submodule.span_union]
  rfl

theorem selection (M : Matrix (Fin h) (Fin n) ℤ) (P : Matrix (Fin t) (Fin n) ℤ) :
    ∃ (r s : ℕ) (a : Fin r → Fin h) (b : Fin s → Fin t),
      Injective a ∧ Injective b ∧ Cap.rowSpace (M.submatrix a id) = Cap.rowSpace M ∧
        Cap.Presents (combine (M.submatrix a id) (P.submatrix b id))
          (Cap.rowSpace M ⊔ Cap.rowSpace P) := by
  let H := (overQ M).row
  let J := (overQ P).row
  let v := Sum.elim H J
  obtain ⟨S,sub,_,p,hs⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ v) (Set.empty_subset (Set.range Sum.inl))
  obtain ⟨T,_,inc,span,ind⟩ := exists_linearIndepOn_extension
    hs (Set.subset_univ S)
  rw [Set.image_univ] at span
  obtain ⟨r,a,ia,ra⟩ := enumerate (Sum.inl ⁻¹' T)
  obtain ⟨s,b,ib,rb⟩ := enumerate (Sum.inr ⁻¹' T)
  let e := Sum.map a b
  have et : Set.range e = T := by
    ext i
    cases i with
    | inl i =>
      change (∃ x, Sum.map a b x = .inl i) ↔ Sum.inl i ∈ T
      simpa [Sum.exists] using (show i ∈ Set.range a ↔ Sum.inl i ∈ T by rw [ra];rfl)
    | inr i =>
      change (∃ x, Sum.map a b x = .inr i) ↔ Sum.inr i ∈ T
      simpa [Sum.exists] using (show i ∈ Set.range b ↔ Sum.inr i ∈ T by rw [rb];rfl)
  have priv : Cap.rowSpace (M.submatrix a id) = Cap.rowSpace M := by
    change Submodule.span ℚ (Set.range (H ∘ a)) = Submodule.span ℚ (Set.range H)
    refine le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    have rel : v '' S ⊆ Set.range (H ∘ a) := by
      rintro _ ⟨j,m,rfl⟩
      obtain ⟨k,rfl⟩ := sub m
      obtain ⟨l,rfl⟩ := (show k ∈ Set.range a by rw [ra]; exact inc m)
      exact ⟨l,rfl⟩
    exact Submodule.span_mono rel (p ⟨_,⟨i,rfl⟩,rfl⟩)
  let B := combine (M.submatrix a id) (P.submatrix b id)
  let f := e ∘ (finSumFinEquiv (m := r) (n := s)).symm
  have cf : (overQ B).row = v ∘ f := by
    unfold B
    rw [combine_row]
    funext i
    dsimp [f, e, v]
    cases finSumFinEquiv.symm i <;> rfl
  have rT : Set.range f = T := by unfold f;rw [finSumFinEquiv.symm.surjective.range_comp,et]
  refine ⟨r,s,a,b,ia,ib,priv,?_,?_⟩
  · have inj : Injective f := (Sum.map_injective.mpr ⟨ia,ib⟩).comp finSumFinEquiv.symm.injective
    let g := Set.rangeFactorization f
    have li : LinearIndependent ℚ (v ∘ (Subtype.val : Set.range f → _)) := by
      change LinearIndepOn ℚ v (Set.range f)
      rw [rT]; exact ind
    change LinearIndependent ℚ (overQ B).row
    rw [cf]
    exact li.comp g (fun _ _ h ↦ inj (congrArg Subtype.val h))
  change Submodule.span ℚ (Set.range (overQ B).row) = _
  rw [cf,Set.range_comp,rT]
  have h : Submodule.span ℚ (v '' T) = Submodule.span ℚ (Set.range v) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr span)
  rw [h,← combine_space]
  change _ = Submodule.span ℚ (Set.range (overQ (combine M P)).row)
  rw [combine_row,finSumFinEquiv.symm.surjective.range_comp]

end GroupOptimization.GeneralDeltaIP.Astra.Systems
