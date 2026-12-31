import GeneralDeltaChallenges.PortStack
import GeneralDeltaIP.PortAssemble.Results
import GeneralDeltaIP.PortLinks.Results
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.ThreePowers.Results

/-! # Independence and private-block structure of the numbered stack -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor Replication

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {n N f t : ℕ}

private theorem numbered_rows (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)
    (B : Matrix (Fin t) (Labels E Y) ℤ)
    (reading : B.map (Int.castRingHom ℚ) = readingMat P C)
    (ρ : Fin f ≃ Rows p) (e : Fin n ≃ Labels E Y)
    (ind : LinearIndependent ℚ (expanded P C).row) :
    LinearIndependent ℚ ((overQ (B.submatrix id e)).fromRows
      (overQ ((privateMat P Y).submatrix ρ e))).row := by
  let g := (Equiv.refl (Fin t)).sumCongr ρ
  have eq : ((overQ (B.submatrix id e)).fromRows
      (overQ ((privateMat P Y).submatrix ρ e))).row =
      read ℚ e ∘ ((expanded P C).row ∘ g) := by
    funext r j
    cases r with
    | inl i =>
      change B.map (Int.castRingHom ℚ) i (e j) = expanded P C (.inl i) (e j)
      rw [reading]
      cases e j <;> rfl
    | inr i =>
      change (privateMat P Y (ρ i) (e j) : ℚ) = expanded P C (.inr (ρ i)) (e j)
      cases e j with
      | inl l =>
        by_cases h : (ρ i).1 = l.1 <;> simp [privateMat,expanded,privateRows,h]
      | inr y => simp [privateMat,expanded]
  rw [eq]
  exact (ind.comp g g.injective).map' (read ℚ e) (LinearMap.ker_eq_bot.mpr
    (read_injective e.surjective))

private theorem back_eq [∀ i, Fintype (E i)] {D : Boards E p}
    {σ : Fin N ≃ Ports I Y} {e : Fin n ≃ Labels E Y} {F : Panel n N f}
    (ok : panelMatches D σ e F) (A : Matrix (Fin N) (Fin t) ℤ)
    (M : Matrix (Fin t) (Ports I Y) ℚ) :
    F.back A = (PortLinks.expand (parts D M) A σ.symm).submatrix id e := by
  ext r j
  apply Int.cast_injective (α := ℚ)
  have eq : ((F.back A r j : ℤ) : ℚ) =
      ((Aᵀ.map (Int.castRingHom ℚ)).row r ᵥ* overQ F.Y) j :=
    (Int.castRingHom ℚ).map_vecMul F.Y (Aᵀ.row r) j
  rw [eq,ok.2.2,read_apply,submatrix_apply]
  cases e j <;> simp [install,PortLinks.expand,parts]

theorem solid : Solid := by
  classical
  intro I Y _ _ E _ p D n N f t valid σ e F A ok allowedA simple root
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id σ.symm
  have space : copies (Actual.readings ℚ A) σ.symm = Display.space M := by
    rw [copies,Actual.readings,Submodule.map_span,← Set.range_comp]
    rfl
  rw [space] at allowedA
  obtain ⟨good,compact_eq⟩ := assemble valid M allowedA
  have shows : PortLinks.shows (parts D M) (plain M) A σ.symm := by
    intro i j
    rw [compact_eq]
    rfl
  obtain ⟨reading,⟨data⟩⟩ := PortLinks.realize _ _ A σ.symm shows good simple
  obtain ⟨ρ,hρ⟩ := ok.1
  have priv : F.M = (privateMat (parts D M) Y).submatrix ρ e := hρ
  unfold Stack
  rw [priv,back_eq ok A M]
  constructor
  · have li : LinearIndependent ℚ M.row :=
      (ThreeRead.powers A simple root).1.map' (read ℚ σ.symm)
        (LinearMap.ker_eq_bot.mpr (read_injective σ.symm.surjective))
    have ind := (multipleSpectra (parts D M) (plain M) good (by rw [compact_eq]; exact li)).1
    exact numbered_rows _ _ _ reading ρ e ind
  exact ⟨I ⊕ Y,inferInstance,PortLinks.number _ _ _ _ data ρ e⟩

end GroupOptimization.GeneralDeltaIP.PortMap
