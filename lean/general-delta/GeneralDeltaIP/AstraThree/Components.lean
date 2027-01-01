import GeneralDeltaIP.AstraThree.Regions

/-! # Theorem 11.3. Full rank and the minor formula on each set of output components. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three.Region

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Gain.Reading Paper.S6

variable {I : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {t m n u : ℕ}
    {P : Parts E p t} {B : (I × Fin 3) → Fin t → ℤ}

theorem sparse {X Y : Type} (A : Fin t → X → ℚ) (h : LinearIndependent ℚ A)
    (f : Fin u ↪ Fin t) (g : Y → X) (outside : ∀ i j, j ∉ Set.range g → A (f i) j = 0) :
    LinearIndependent ℚ (fun i ↦ A (f i) ∘ g) := by
  have li := h.comp f f.injective
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro x z
  apply li x
  ext j
  by_cases inside : j ∈ Set.range g
  · obtain ⟨k,rfl⟩ := inside
    simpa [Finset.sum_apply] using congrFun z k
  simp [Finset.sum_apply,outside _ j inside]

def cast (K : Finset I) : ((↥K × Fin 3) ⊕ Empty) → ((I × Fin 3) ⊕ Empty) :=
  Sum.map (Prod.map Subtype.val id) id

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] in
theorem local_entry (K : Finset I) (f : Fin u ↪ Fin t) (i) (j : ↥K × Fin 3) :
    ports (part P K f) i j = ports P (f i) (j.1,j.2) := by
  rcases j with ⟨j,j'⟩
  fin_cases j' <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem describe (a : Describes P B) (K : Finset I) (f : Fin u ↪ Fin t)
    (h : Closed B K f) : Describes (part P K f) (small B K f) := by
  refine ⟨fun i ↦ restrict_good _ _ (a.good i) f,fun j ↦ restrict_simple _ (a.simple _),
    fun i j ↦ (local_entry K f i j).trans (a.chart _ _),?_⟩
  let D := compact P (0 : Matrix (Fin t) Empty ℚ)
  have e : (compact (part P K f) (0 : Matrix (Fin u) Empty ℚ)).row =
      fun i ↦ D.row (f i) ∘ cast K := by
    ext i j
    rcases j with j|j
    · exact local_entry K f i j
    exact j.elim
  rw [e]
  refine sparse _ a.full f _ ?_
  rintro i (⟨j,l⟩|j) miss
  · have z : B (j,l) (f i) = 0 := by
      by_contra nz
      have hj := (h _ _ nz).mpr ⟨i,rfl⟩
      exact miss ⟨.inl (⟨j,hj⟩,l),rfl⟩
    change ports P (f i) (j,l) = 0
    rw [a.chart,z,Int.cast_zero]
  exact j.elim

theorem each (a : Describes P B) : Each P B :=
  ⟨formula a,fun K f h ↦ formula (describe a K f h)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Three.Region
