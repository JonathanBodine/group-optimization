import GeneralDeltaChallenges.MatesWords
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.List.NodupEquivFin

namespace GroupOptimization.GeneralDeltaIP.Mates

private theorem to_sublist {I : Type} {u v : List I} (h : List.SublistForall₂ Eq u v) :
    u.Sublist v := by
  induction h with
  | nil => exact List.nil_sublist _
  | cons eq _ ih => subst_vars; exact .cons_cons _ ih
  | cons_right _ ih => exact .cons _ ih

theorem words : Words := by
  intro I _ n w
  have finite : (Set.univ : Set I).PartiallyWellOrderedOn Eq :=
    Set.finite_univ.partiallyWellOrderedOn
  have lists := finite.partiallyWellOrderedOn_sublistForall₂ Eq
  obtain ⟨i, j, lt, sub⟩ := lists.exists_lt (f := fun i ↦ List.ofFn (w i))
    (fun _ _ _ ↦ Set.mem_univ _)
  obtain ⟨g, matchAt⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp (to_sublist sub)
  let e (i) := Fin.castOrderIso (List.length_ofFn (f := w i))
  refine ⟨i, j, lt, ((e i).symm.toOrderEmbedding.trans g).trans (e j).toOrderEmbedding, ?_⟩
  intro x
  have eq := matchAt ((e i).symm x)
  rw [List.get_ofFn, List.get_ofFn] at eq
  change w i (e i ((e i).symm x)) = w j (e j (g ((e i).symm x))) at eq
  rw [OrderIso.apply_symm_apply] at eq
  exact eq

theorem orderedWords : OrderedWords := by
  intro I J _ _ V _ pos w head nonempty inj
  let _ : ∀ i, LinearOrder (V i) := fun i ↦ LinearOrder.lift' (pos i) (inj i)
  let n (i) := Fintype.card (V i)
  let order (i) : Fin (n i) ≃o V i := Fintype.orderIsoFinOfCardEq (V i) rfl
  obtain ⟨i, j, lt, f, same⟩ := words n (fun i a ↦ (head i, w i (order i a)))
  obtain ⟨u⟩ := nonempty i
  let e (a : V i) := order j (f ((order i).symm a))
  refine ⟨i, j, lt, congrArg Prod.fst (same ((order i).symm u)), e, ?_, ?_⟩
  · intro a b ab
    exact (order j).strictMono (f.strictMono ((order i).symm.strictMono ab))
  · intro x
    have eq := congrArg Prod.snd (same ((order i).symm x))
    simpa only [OrderIso.apply_symm_apply] using eq

end GroupOptimization.GeneralDeltaIP.Mates
