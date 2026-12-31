import GeneralDeltaIP.BalancedMatchings.Pairing

/-!
# Routing a valid matching outside a deleted set

After each original arc insert the return arc given by the vertex
pairing. The successor permutation alternates between the two kinds
of arcs. The new arcs add no gain and visit no additional channels.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

variable {P : Channels C V A} {S : Finset A}

private theorem distinct (h : P.Valid S) :
    Function.Injective (Sum.elim (fun a : S ↦ Sum.inl (P.first a.val))
      (fun a : S ↦ Sum.inr (P.last a.val))) := by
  rintro (a | a) (b | b) eq <;> simp at eq ⊢
  · exact Subtype.ext (h.1 a.property b.property eq)
  exact Subtype.ext (h.2.1 a.property b.property eq)

theorem Valid.route [Fintype C] (h : P.Valid S) (tag : A → H) (X : Finset (C ⊕ C))
    (avoid : ∀ i ∈ S, P.first i ∉ X.image forget ∧ P.last i ∉ X.image forget) :
    ∃ Z : CyclePacking ((P.graph tag).deleteVerts X), Z.totalGain = ∑ i ∈ S, tag i := by
  obtain ⟨τ, pair⟩ := h.pair
  have left (i : S) : Sum.inl (P.first i.val) ∉ X :=
    fun hx ↦ (avoid i.val i.property).1 (mem_image.mpr ⟨_, hx, rfl⟩)
  have right (i : S) : Sum.inr (P.last i.val) ∉ X :=
    fun hx ↦ (avoid i.val i.property).2 (mem_image.mpr ⟨_, hx, rfl⟩)
  let back (i : S) : P.Link := ⟨(P.last i.val, P.first (τ i).val), pair i⟩
  let D := P.graph tag
  let R := D.deleteVerts X
  let f : S ⊕ S → {e // D.tail e ∉ X ∧ D.head e ∉ X} := Sum.elim
    (fun i ↦ ⟨Sum.inl i.val, left i, right i⟩)
    (fun i ↦ ⟨Sum.inr (back i), right i, left (τ i)⟩)
  let next := (Equiv.sumComm S S).trans (Equiv.sumCongr τ (Equiv.refl S))
  have inj : Function.Injective (R.tail ∘ f) := by
    intro i j eq
    apply distinct h
    have read (k) : (R.tail (f k)).val =
        Sum.elim (fun a : S ↦ Sum.inl (P.first a.val)) (fun a : S ↦ Sum.inr (P.last a.val)) k :=
      by cases k <;> rfl
    rw [← read, ← read]
    exact congrArg Subtype.val eq
  have succ (i) : R.head (f i) = R.tail (f (next i)) := by cases i <;> rfl
  obtain ⟨Z, gain⟩ := indexed (D := R) f next inj succ
  refine ⟨Z, gain.trans ?_⟩
  rw [Fintype.sum_sum_type]
  change (∑ i : S, tag i.val) + (∑ _ : S, (0 : H)) = _
  rw [sum_const_zero, add_zero, sum_coe_sort]

end GroupOptimization.GeneralDeltaIP.Packing.Channels
