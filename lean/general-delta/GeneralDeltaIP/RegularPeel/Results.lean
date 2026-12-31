import GeneralDeltaIP.RegularMarks.Results
import GeneralDeltaIP.RegularShore.Results

/-! # Removing a certified smaller-budget region whenever both shores differ -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

theorem complement (U : Space n) (S : Finset (Fin n)) : RecoverRegular.order U Sᶜ = RecoverRegular.order U S := by
  rw [RecoverRegular.order,coe_compl,cutOrder_compl]
  rfl

theorem empty_same (U W : Space n) : same U W ∅ := by
  have zero (V : Space n) : upper V ∅ = ⊥ := by
    refine bot_unique fun x hx ↦ ?_
    obtain ⟨y,_,rfl⟩ := mem_upper.mp hx
    simp [PathCube.keep,funext_iff]
  have sec (V : Space n) : lower V ∅ = ⊥ :=
    bot_unique ((shores V ∅).2.2.2.1.trans_eq (zero V))
  exact ⟨(zero U).trans (zero W).symm,(sec U).trans (sec W).symm⟩

theorem mismatch_side {m : ℕ} (bad : mismatched U W m) (H : Finset (Fin n)) :
    ∃ P, RecoverRegular.order U P ≤ m ∧ ¬ same U W Pᶜ ∧ H.card ≤ 2 * (H ∩ P).card := by
  obtain ⟨P,hp,left,right⟩ := bad
  by_cases large : H.card ≤ 2 * (H ∩ P).card
  · exact ⟨P,hp,right,large⟩
  have count := card_sdiff_add_card_inter H P
  rw [sdiff_eq_inter_compl] at count
  exact ⟨Pᶜ,by rwa [complement],by rwa [compl_compl],by omega⟩

theorem peel : Peel := by
  intro n b m d U W B L pos sym showU list reg e bad Y small big
  obtain ⟨H,span,count⟩ := mark B Y (by rwa [showU]) big.le
  obtain ⟨P,bound,diff,enough⟩ := mismatch_side bad H
  have out : (Pᶜ : Finset (Fin n)).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h ↦ diff (h.symm ▸ empty_same U W))
  have live : (H ∩ P).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,inside,sub⟩ := list.2 P out bound (H ∩ P) inter_subset_right live
    ((card_le_card inter_subset_left).trans_eq count)
  have hle := list.1 i
  refine ⟨i,⟨inter_subset_left,live.mono (subset_inter
    (inter_subset_left.trans span.1) inside),?_,?_⟩,decrease U W P reg e diff _
      (inter_subset_right.trans sub)⟩
  · have h := crossBound B Y (L i)
    rw [showU,showU,showU] at h
    omega
  have h := markBound B Y H (L i)ᶜ sym span
  rw [showU,showU,complement] at h
  have enough' : (H ∩ P).card ≤ (H ∩ L i).card :=
    card_le_card (subset_inter inter_subset_left inside)
  have card := card_sdiff_add_card_inter H (L i)
  rw [sdiff_eq_inter_compl] at card
  rw [show Y \ (Y ∩ L i) = Y ∩ (L i)ᶜ by ext; simp]
  omega

end GroupOptimization.GeneralDeltaIP.RecoverRegular
