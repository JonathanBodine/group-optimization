import GeneralDeltaChallenges.AstraRegions
import GeneralDeltaIP.Paper6.SignedOutput

/-! # Theorem 11.3. Compact signed catalogues and restriction to a set of sites. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

omit [Fintype I] [DecidableEq I] in
theorem chart (a : Describes P B) (g : Fin m ≃ ((I × Fin 3) ⊕ Empty)) :
    (compact P (0 : Matrix (Fin t) Empty ℚ)).submatrix id g = (overQ (links B g))ᵀ := by
  ext i j
  simp only [compact,links,overQ,transpose_apply,submatrix_apply,map_apply,of_apply,id_eq]
  rcases g j with x|x
  · exact a.chart i x
  exact x.elim

omit [Fintype I] [DecidableEq I] in
theorem simple (a : Describes P B) (g : Fin m ≃ ((I × Fin 3) ⊕ Empty)) (j : Fin m) :
    Simple (links B g j) := by
  change Simple (Sum.elim B Empty.elim (g j))
  rcases g j with x|x
  · exact a.simple x
  exact x.elim

theorem formula (a : Describes P B) : Formula P B := by
  intro m c g C q hc hq
  exact Signed.outputSpectrum P _ a.good a.full _ g (chart a g) (simple a g) C q hc hq

theorem restrict_good (H : Type) [Fintype H] {r : ℕ} (d : Part H r t) (h : d.Good)
    (f : Fin u ↪ Fin t) :
    Part.Good (⟨d.T,d.a,d.b,d.u ∘ f,d.v ∘ f⟩ : Part H r u) := by
  refine ⟨?_,h.2⟩
  rcases d with ⟨T,x,y,a,b⟩
  obtain ⟨hg,_⟩ := h
  change Given T x y a b at hg
  change Given T x y (a ∘ f) (b ∘ f)
  cases hg with
  | none tu full => exact .none tu full
  | edge x v tu full => exact .edge x _ tu full
  | pair x y a b tu full => exact .pair x y _ _ tu full

open Stable.Clause

theorem reunit (f : Fin u ↪ Fin t) (x : Literal (Fin t)) :
    unit x ∘ f = 0 ∨ ∃ i : Literal (Fin u), f i.1 = x.1 ∧ unit x ∘ f = unit i := by
  by_cases h : x.1 ∈ Set.range f
  · obtain ⟨i,hi⟩ := h
    exact .inr ⟨(i,x.2),hi,by ext j; simp [unit,← hi]⟩
  exact .inl (by ext j; simp [unit,show f j ≠ x.1 from fun e ↦ h ⟨j,e⟩])

theorem restrict_simple (f : Fin u ↪ Fin t) {v : Fin t → ℤ} (h : Simple v) :
    Simple (v ∘ f) := by
  rcases h with rfl|⟨x,rfl⟩|⟨x,y,ne,rfl⟩
  · exact Or.inl rfl
  · rcases reunit f x with h|⟨i,_,e⟩
    · exact .inl h
    exact .inr (.inl ⟨_,e⟩)
  change Simple (unit x ∘ f + unit y ∘ f)
  rcases reunit f x with h|⟨i,hi,ei⟩ <;> rcases reunit f y with t|⟨j,hj,ej⟩
  · exact .inl (by rw [h,t,zero_add])
  · exact .inr (.inl ⟨j,by rw [h,zero_add,ej]⟩)
  · exact .inr (.inl ⟨i,by rw [t,add_zero,ei]⟩)
  exact .inr (.inr ⟨i,j,fun e ↦ ne (hi.symm.trans ((congrArg f e).trans hj)),
    by rw [ei,ej]⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
