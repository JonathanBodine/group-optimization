import GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode

/-! # Certifying the numerical output and the actual private and public matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead

open private allowed_of_respects from GroupOptimization.DeltaModularIP.Shared.PortMap.PortPanelCode

theorem concludeOf (fw : (
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f r : ℕ}
      (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
      panelMatches D σ e F → ∀ (H : Matrix (Fin r) (Fin n) ℤ),
        Cap.rowSpace (H * F.X) = code ℚ D σ (copies (Cap.rowSpace H) e.symm))) (bw : (
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}
      (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f),
      panelMatches D σ e F → ∀ (A : Matrix (Fin N) (Fin t) ℤ),
        F.space A = output D σ e A)) (solid' : (
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f t : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
      (A : Matrix (Fin N) (Fin t) ℤ), panelMatches D σ e F →
        allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) → (∀ i, Gain.Reading.Simple (A i)) →
        Gain.Reading.grounded A → Stack F A)) :
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f r h b : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
      (H : Matrix (Fin r) (Fin n) ℤ), panelMatches D σ e F →
      fits ℚ D (copies (Cap.rowSpace H) e.symm) →
      ∀ y, F.answer h b H y → y = noResult ∨ Success F h (RecoverGraph.limit b) H y := by
  intro I Y _ _ E _ p D n N f r h b valid σ e F H matched fit out ok
  rcases ok with fail|⟨t,A,ans,rfl⟩
  · exact .inl fail.2
  refine .inr ⟨_,A,rfl,ans,?_⟩
  let L := copies (Cap.rowSpace H) e.symm
  rw [fw σ e F matched H] at ans
  have undo : copies (code ℚ D σ L) σ.symm = coefficients ℚ D L :=
    copies_leftInverse _ σ.apply_symm_apply
  have covered : allowed ℚ D (copies (Actual.readings ℚ A) σ.symm) :=
    allowed_of_respects σ (by rw [undo]; exact (roundTrip valid L fit).1) ans.exactAdd
  refine ⟨solid' valid σ e F A matched covered ans.simple ans.root,?_,?_⟩
  · rw [bw σ e F matched A,output,dyadic,spectrum_copies e.surjective,
      (preserve valid _ covered).1,spectrum_copies σ.symm.surjective]
    exact (powers A ans.simple ans.root).2
  rw [bw σ e F matched A]
  have near' := finish valid σ e L A fit ans
  rwa [show copies L e = Cap.rowSpace H from copies_leftInverse _ e.symm_apply_apply] at near'

end GroupOptimization.DeltaModularIP.Shared.PortMap

end

/-! # A strongly polynomial lift from explicit private matrices and integral readers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PortMap

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation
open scoped Classical

theorem conclude :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Replication ThreeRead in
    ∀ {I Y : Type} [Fintype I] [Fintype Y] {E : I → Type} [∀ i, Fintype (E i)]
      {p : I → ℕ} {D : Boards E p} {n N f r h b : ℕ}, (∀ i, (D i).Valid) →
      ∀ (σ : Fin N ≃ Ports I Y) (e : Fin n ≃ Labels E Y) (F : Panel n N f)
      (H : Matrix (Fin r) (Fin n) ℤ), panelMatches D σ e F →
      fits ℚ D (copies (Cap.rowSpace H) e.symm) →
      ∀ y, F.answer h b H y → y = noResult ∨ Success F h (RecoverGraph.limit b) H y := concludeOf forward backward solid

end GroupOptimization.DeltaModularIP.Shared.PortMap

end
