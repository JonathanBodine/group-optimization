import GroupOptimization.DeltaModularIP.SignedSumTrees.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical
open SignedSumTrees

section Gluing

open Set Relation

variable {E ι M : Type} [Fintype E]

omit [Fintype E] in
/-- A potential with zero differences on the edges is constant. -/
theorem gluingAlongCovers_aux_const (T : LabelTree E)
    (f : Fin T.vertices → ZMod 2) (hf : ∀ i : T.edges, f (T.head i) = f (T.tail i))
    (u v : Fin T.vertices) : f u = f v := by
  induction T.connected u v with
  | rel x y h => obtain ⟨e,he,rfl,rfl⟩ := h; exact (hf ⟨e,he⟩).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The edge differences and one vertex value determine an arbitrary potential. -/
theorem gluingAlongCovers_aux_diff (T : LabelTree E) (u : Fin T.vertices) :
    ∃ P : T.edges → Fin T.vertices → ZMod 2, ∀ i j : T.edges,
      P i (T.head j) - P i (T.tail j) = if i = j then 1 else 0 := by
  let f (p : Fin T.vertices → ZMod 2) :=
    (p u, fun e : T.edges ↦ p (T.head e) - p (T.tail e))
  have inj : Function.Injective f := by
    intro p q h
    have hx : p u = q u := congrArg Prod.fst h
    have he (i : T.edges) : p (T.head i) - p (T.tail i) =
        q (T.head i) - q (T.tail i) := congrFun (congrArg Prod.snd h) i
    funext v
    apply sub_eq_zero.mp
    refine (gluingAlongCovers_aux_const T (p-q) ?_ v u).trans (sub_eq_zero.mpr hx)
    intro i
    simp only [Pi.sub_apply]
    linear_combination he i
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Set.fintypeCard_eq_ncard, T.size, pow_succ, mul_comm]⟩).2
  choose P hp using fun i : T.edges ↦ sur (0, fun j ↦ if i = j then 1 else 0)
  exact ⟨P,fun i j ↦ congrFun (congrArg Prod.snd (hp i)) j⟩

end Gluing
end GroupOptimization.DeltaModularIP
end
