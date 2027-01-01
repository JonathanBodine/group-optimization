import GeneralDeltaIP.AstraHost.Cut

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Rank-only form of the protected extension argument

This adapts the upper support path and row argument of SignedFactorization.
The shore can have just three columns. No four-element cardinality
assumption is used in the proof excluding a lower-order split. -/

open SignedSums findingSeparation_aux_search Set

open private
  SignedSums.no_shore_split
  SignedSums.left_piece_bound
  SignedSums.InDirection
  SignedSums.RowBound
  SignedSums.signedDirection
  SignedSums.extension_in_direction
  SignedSums.existing_row
  SignedSums.distinct_directions
  SignedSums.class_of_bound
  SignedSums.original_row_bound
  SignedSums.directionCoefficient
  SignedSums.coefficient_represents
  SignedSums.row_action
  SignedSums.contracted_row
  SignedSums.sign_preserves_direction
  from GroupOptimization.TU.SignedFactorization

variable {r m : ℕ}

theorem shorePath {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = Set.univ)
    (hp : findingSeparation_aux_search.Earlier M 2) (hs : Split M 2 X)
    (red blue : Set (Fin B.topSize)) (hd : Disjoint red blue)
    (u₁ u₂ : Fin B.topSize → ℤ) (v₁ v₂ : ↥(Xᶜ) → ℤ)
    (h₁ : ∀ i ∉ blue, ∀ j, B.C i j = u₁ i * v₁ j)
    (h₂ : ∀ i ∉ red, ∀ j, B.C i j = u₂ i * v₂ j) :
    ∃ P : PathMinor B.D.transpose, P.col 0 ∈ red ∧ P.col (Fin.last _) ∈ blue ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last _ → P.col j ∉ red ∧ P.col j ∉ blue := by
  have ht : B.D.IsTotallyUnimodular := B.tu.submatrix Sum.inl Sum.inl
  rcases path_or_split B.D.transpose ht.transpose red blue hd with h | hT
  · exact h
  exfalso
  obtain ⟨T⟩ := hT
  have hv : VirtualSeparators M ∅ := ⟨by simp,by simp⟩
  refine SignedSums.no_shore_split T.rows hv ⟨hs.1,by simp⟩ hs.2.2.2
    (hs.2.1.2 (by decide)) (hs.2.2.1.2 (by decide)) ?_ ?_ ?_
  · rintro Z ⟨h,h₁,h₂⟩ _
    exact hp 1 (by decide) Z ⟨h.1.1,.findingSeparation_aux_of_rank h₁,.findingSeparation_aux_of_rank h₂,by have := h.2; omega⟩
  · apply SignedSums.left_piece_bound B ground T.cols T.rows (fun i j hij ↦ (T.incidence j i hij).symm) u₁ v₁
    exact fun i hi ↦ h₁ i (fun h ↦ T.blue_outside h hi)
  · apply SignedSums.left_piece_bound B ground T.colsᶜ T.rowsᶜ
      (fun i j h ↦ not_congr (T.incidence j i h).symm) u₂ v₂
    exact fun i hi ↦ h₂ i (fun h ↦ hi (T.red_subset h))

private theorem extension {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = univ)
    (hp : findingSeparation_aux_search.Earlier M 2) (hs : Split M 2 X)
    (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (huv : B.C = U * V) (hl : (leftBlock B.D U triangleMatrix).matrix.IsTotallyUnimodular)
    (t : Fin 3) : ColumnExtension B.E.transpose ((V.transpose * rowDirections).col t) := by
  classical
  by_cases ht : ∃ i, SignedSums.InDirection (U i) t
  · obtain ⟨i,hi⟩ := ht
    exact SignedSums.extension_in_direction _ V (SignedSums.existing_row B U V huv i) hi
  let a := t + 1
  let b := t + 2
  let red : Set (Fin B.topSize) := {i | SignedSums.InDirection (U i) a}
  let blue : Set (Fin B.topSize) := {i | SignedSums.InDirection (U i) b}
  have hd : Disjoint red blue := by
    apply Set.disjoint_left.mpr
    intro i ha hb
    exact SignedSums.distinct_directions ((by decide : ∀ t : Fin 3, t+1 ≠ t+2) t) ha hb
  have hclasses (i) : U i = 0 ∨ i ∈ red ∨ i ∈ blue := by
    rcases SignedSums.class_of_bound _ (SignedSums.original_row_bound B U hl i) with h | hex
    · exact Or.inl h
    obtain ⟨d,hd'⟩ := hex
    rcases (by decide : ∀ t d : Fin 3, d = t ∨ d = t+1 ∨ d = t+2) t d with he | he | he
    · exact False.elim (ht ⟨i,he ▸ hd'⟩)
    · exact Or.inr (Or.inl (show SignedSums.InDirection (U i) (t+1) from he ▸ hd'))
    · exact Or.inr (Or.inr (show SignedSums.InDirection (U i) (t+2) from he ▸ hd'))
  have represent (i) (d : Fin 3) (h : U i = 0 ∨ SignedSums.InDirection (U i) d) (j) :
      B.C i j = SignedSums.directionCoefficient (U i) d * (V.transpose * rowDirections) j d := by
    have he := congrArg ((V.transpose *ᵥ ·)) (SignedSums.coefficient_represents h)
    rw [mulVec_smul] at he
    have hc := SignedSums.row_action U V i
    rw [← huv] at hc
    exact congrFun (hc.trans he) j
  obtain ⟨P,hfirst,hlast,hinner⟩ := shorePath B ground hp hs red blue hd
    (fun i ↦ SignedSums.directionCoefficient (U i) a) (fun i ↦ SignedSums.directionCoefficient (U i) b)
    ((V.transpose * rowDirections).col a) ((V.transpose * rowDirections).col b)
    (fun i hi ↦ represent i a (by rcases hclasses i with h | h | h
                                  · exact Or.inl h
                                  · exact Or.inr h
                                  · exact False.elim (hi h)))
    (fun i hi ↦ represent i b (by rcases hclasses i with h | h | h
                                  · exact Or.inl h
                                  · exact False.elim (hi h)
                                  · exact Or.inr h))
  obtain ⟨u,hext,hbound⟩ := SignedSums.contracted_row B U V huv hl P (fun j h₀ hₙ ↦
    (hclasses (P.col j)).resolve_right (not_or.mpr (hinner j h₀ hₙ)))
  apply SignedSums.extension_in_direction _ V hext
  obtain ⟨s₀,h₀⟩ := SignedSums.sign_preserves_direction hfirst u
  obtain ⟨sₙ,hₙ⟩ := hlast
  change SignedSums.RowBound ((u : ℤ) • U (P.col 0) + U (P.col (Fin.last _))) at hbound
  rw [h₀,hₙ] at hbound ⊢
  exact (by decide : ∀ t : Fin 3, ∀ x y : Bool,
    SignedSums.RowBound (SignedSums.signedDirection (t+1) x + SignedSums.signedDirection (t+2) y) →
      SignedSums.InDirection (SignedSums.signedDirection (t+1) x + SignedSums.signedDirection (t+2) y) t) t s₀ sₙ hbound

theorem rightTU {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = univ)
    (hp : findingSeparation_aux_search.Earlier M 2) (hs : Split M 2 X)
    (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (p : Fin 2 → Fin B.topSize) (hu : IsUnit (U.submatrix p id).det)
    (huv : B.C = U * V) (hl : (leftBlock B.D U triangleMatrix).matrix.IsTotallyUnimodular) :
    (rightBlock V B.E triangleMatrix).matrix.IsTotallyUnimodular :=
  rightBlock_tu_of_rows B U V p hu huv (extension B ground hp hs U V huv hl)

end GroupOptimization.GeneralDeltaIP.Astra.Host
