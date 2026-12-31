import GeneralDeltaChallenges.RegularSearch
import GeneralDeltaIP.RegularPiece.Results
import GeneralDeltaIP.RegularShoreCode.Results

/-! # Three ways to finish the search after removing one region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {h : ℕ} {Y : Finset (Fin n)}

private theorem allowance (b h : ℕ) :
    4*h + 100*width (b+1) ≤ terminal (b+1) h :=
  (le_max_right ..).trans (le_max_right ..)

theorem tinyRegion (hr : ready (space B) b Y) (hs : Y.card ≤ 6*width (b+1)) :
    close (space B) (terminal (b+1) h) (down B Yᶜ) := by
  rw [close,(shoreMatrices _ _).2,codimSum_comm,
    codimSum_of_le (shores (space B) Yᶜ).2.2.1]
  refine ⟨hr.2.2,?_⟩
  have rank : finrank (ZMod 2) (lower (space B) Yᶜ) + finrank (ZMod 2)
      (project (space B) (↑Y)) = finrank (ZMod 2) (space B) := by
    unfold lower
    rw [coe_compl]
    have key := Block.Replacement.pad_rank (↑Y : Set (Fin n))ᶜ
      (sectionSpace (space B) (↑Y : Set (Fin n))ᶜ)
    unfold Block.Replacement.pad at key
    rw [key]
    have rel := finrank_sectionSpace_add_finrank_project (space B) ((↑Y : Set (Fin n))ᶜ)
    have eq := congrArg (fun D : Set (Fin n) ↦ finrank (ZMod 2) (project (space B) D))
      (compl_compl (↑Y : Set (Fin n)))
    exact (congrArg (_ + ·) eq.symm).trans rel
  have bound : finrank (ZMod 2) (project (space B) (↑Y)) ≤ Y.card := by
    simpa using (project (space B) (↑Y)).finrank_le
  have := allowance b h
  omega

theorem clearPiece (hc : clear (space B) S) :
    piece (space B) S 0 (space (down B S)) := by
  rw [(shoreMatrices _ _).2]
  exact ⟨hc.2,(shores _ _).2.1,le_of_eq (codimSum_self _)⟩

theorem decreaseRegion (hs : narrow U (width (b+1)) Y S)
    (hc : clear U (Y \ S)ᶜ) :
    ready U b (Y \ S) ∧ (Y \ S).card < Y.card := by
  refine ⟨⟨hs.2.2.2,hc⟩,?_⟩
  rw [card_sdiff_of_subset hs.1]
  have := card_le_card hs.1
  have := hs.2.1.card_pos
  omega

theorem threeParts {D : Mat n} (hr : ready (space B) b Y)
    (hs : narrow (space B) (width (b+1)) Y S)
    (good : piece (space B) S (h + order (space B) S) (space D))
    (hc : clear (space B) (Y \ S)) :
    close (space B) (terminal (b+1) h) (combine (combine D (down B (Y \ S))) (down B Yᶜ)) := by
  rw [close,combine_ok,combine_ok]
  obtain ⟨reg,cost⟩ := split_ok hs.1 good (clearPiece hc) (clearPiece hr.2)
  refine ⟨reg,cost.trans ?_⟩
  have := allowance b h
  have := hr.1
  have := hs.2.2.1
  omega

theorem twoParts (hs : order U S ≤ 6*width (b+1))
    (a : piece U S (h + order U S) (space B))
    (c : piece U Sᶜ (h + order U Sᶜ) (space C)) :
    close U (terminal (b+1) h) (combine B C) := by
  rw [close,combine_ok]
  obtain ⟨reg,cost⟩ := bothSides a c
  refine ⟨reg,cost.trans ?_⟩
  have eq : order U Sᶜ = order U S := by rw [order,coe_compl,cutOrder_compl]; rfl
  have := allowance b h
  omega

theorem failedShore (hc : ¬ clear U Sᶜ) (hs : ¬ cheap U b S) : stuck U b := by
  intro W reg cost
  have neq : ¬ same U W Sᶜ := by
    rintro ⟨a,c⟩
    apply hc
    rw [clear,a,c]
    exact (shores W Sᶜ).2.2.2.2.2 reg
  exact (hs (decrease U W S reg cost neq S le_rfl)).elim

end GroupOptimization.GeneralDeltaIP.RecoverRegular
