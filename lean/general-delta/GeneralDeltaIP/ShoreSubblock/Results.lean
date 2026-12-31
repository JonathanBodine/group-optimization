import GeneralDeltaIP.ShoreSubblock.Restrict
import GeneralDeltaIP.DisplayRational.Results
import GeneralDeltaIP.PortTagged.Basic
import GeneralDeltaIP.Saturation.RankLoss

/-! # Passing both rational spaces and the triangular extension to a component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open private dual_copies from GeneralDeltaIP.DisplayRational.Results
open private numbering split from GeneralDeltaIP.ShoreSubblock.Restrict

private theorem linkedCopies {m n : ℕ} {U : Rational n} (h : PortSign.linked (dual U))
    (e : Fin m ≃ Fin n) : PortSign.linked (dual (copies U e)) := by
  rw [dual_copies]
  intro X cut
  have closed : stays (dual U) (e.symm ⁻¹' X) := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := mem_copies.mp (cut _ ⟨z,hz,rfl⟩)
    have same : (e.symm ⁻¹' X).indicator z = w := by
      funext i
      simpa [Set.indicator] using (congrFun eq (e.symm i)).symm
    rwa [same]
  rcases h _ closed with empty | full
  · left
    exact Set.eq_empty_of_forall_notMem fun i hi ↦ by
      have mem : e i ∈ e.symm ⁻¹' X := by simpa using hi
      simp [empty] at mem
  right
  exact Set.eq_univ_of_forall fun i ↦ by
    have mem : e i ∈ e.symm ⁻¹' X := full.symm ▸ Set.mem_univ _
    simpa using mem

private theorem descent {m n : ℕ} (U : Rational n) (cap : Cap.rho U = 1)
    (A : Finset (Fin n)) (e : Fin m ≃ Fin A.card) :
    let d := A.orderEmbOfFin rfl ∘ e
    Cap.rho (copies U d) = 1 ∧ modTwo (copies U d) = copies (modTwo U) d := by
  dsimp only
  rw [← copies_comp,← copies_comp,← segment_project,← segment_project,
    rho_copies e.surjective,modTwo_copies e.surjective]
  refine ⟨le_antisymm ((segmentCap U A false).trans cap.le) (Cap.rho_pos _),?_⟩
  unfold DisplayTree.segment DisplayTree.slice
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [modTwo_copies (A.orderIsoOfFin rfl).surjective,
    ← project_modTwo_of_atMost_one (Cap.rho_le_iff.mp cap.le) (↑A)]

theorem subblock : Subblock := by
  intro n L X A Y good piece
  obtain ⟨e,he⟩ := numbering X A (Y := Y) rfl
  let d := A.orderEmbOfFin rfl ∘ e
  have eq := split L X A (Y := Y) rfl d he piece.1
  rw [eq true,eq false]
  obtain ⟨q,qeq⟩ := descent _ good.2.1 A e
  obtain ⟨p,peq⟩ := descent _ good.2.2.1 A e
  refine ⟨⟨⟨Submodule.map_mono good.1,q,p,?_⟩,?_⟩,d,he,qeq⟩
  · rw [show copies (segment L X true) d =
        copies (segment (segment L X true) A false) e by rw [segment_project,copies_comp]]
    exact linkedCopies piece.2 e
  rw [qeq,peq]
  exact PortChart.taggedCopies _ _ d good.2.2.2

end GroupOptimization.GeneralDeltaIP.Shore
