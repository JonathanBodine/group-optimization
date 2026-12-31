import GeneralDeltaChallenges.PathShift
import GeneralDeltaIP.SignRegular.Results

/-! # Selecting pivot coordinates for a subspace of a binary row space -/

namespace GroupOptimization.GeneralDeltaIP.PathShift

open Matrix Module BinaryCode Function
open scoped Classical

private theorem keys_dim {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    (keys A).card = finrank (ZMod 2) (space A) :=
  (basisResult A).2.2.2.trans (rank_eq_finrank_span_row A)

theorem pick_ok : Pick := by
  intro r n t A W sub bound
  let U := W.map (Envelope.takeKeys A)
  let b := finBasis (ZMod 2) U
  let B := Matrix.of (U.subtype ∘ b)
  have eq : space B = U := by
    change Submodule.span (ZMod 2) (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  let read : W →ₗ[ZMod 2] space B :=
    ((Envelope.takeKeys A).domRestrict W).codRestrict (space B)
      (fun x ↦ eq.ge ⟨x.val, x.property, rfl⟩)
  have bij : Bijective read := by
    constructor
    · intro x y h
      have same := (SignTable.order_bijective A).1
        (a₁ := ⟨x.val, sub x.property⟩) (a₂ := ⟨y.val, sub y.property⟩)
        (congrArg Subtype.val h)
      exact Subtype.ext (congrArg (fun z : space A ↦ z.val) same)
    intro y
    obtain ⟨x, hx, hy⟩ := eq.le y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  refine ⟨keys B, ?_, (SignTable.order_bijective B).comp bij⟩
  have dim := (LinearEquiv.ofBijective read bij).finrank_eq
  have total := Finset.card_add_card_compl (keys B)
  rw [Fintype.card_fin] at total
  have := keys_dim A
  have := keys_dim B
  omega

end GroupOptimization.GeneralDeltaIP.PathShift
