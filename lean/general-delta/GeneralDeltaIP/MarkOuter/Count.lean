import GeneralDeltaChallenges.MarkOuter
import GeneralDeltaIP.MarkExits.Results

/-! # The sample keeps the old boundary and adds exactly d doors per piece -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Outer

open Finset ExitSelection
open scoped Classical

variable {ι C V : Type} [Fintype C] [Fintype V] {G : Ends ι V}
  {e : C → Fin 3 → ι} {s d : ℕ} {Y : Set ι} {L : C → Set ι} {F T A : Finset C}

theorem keep (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (ex : Exits G s d Y T L) (sub : T ⊆ F) (sel : A ⊆ T) (size : A.card ≤ s) :
    border G Y ⊆ border G (sample Y L A) := by
  induction A using Finset.induction_on with
  | empty => simp [sample]
  | @insert c A hc ih =>
    have eq := (sample_step pool large (sel.trans sub) size hc (fun _ h ↦ ex.count _ (sel h))).1
    rw [eq]
    exact (ih ((subset_insert ..).trans sel)
      ((card_le_card (subset_insert c A)).trans size)).trans Set.subset_union_left

theorem count (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (ex : Exits G s d Y T L) (sub : T ⊆ F) (sel : A ⊆ T) (size : A.card = s) :
    Fintype.card ↥(doors G Y (sample Y L A)) = d * s := by
  have old := keep pool large ex sub sel size.le
  have hi := sample_upper (A := A) (L := L) (fun _ h ↦ ex.count _ (sel h))
  have lo := sample_lower pool large (sel.trans sub) size.le
  rw [size] at hi lo
  have eq := Set.ncard_inter_add_ncard_sdiff_eq_ncard (border G (sample Y L A)) (border G Y)
  rw [Set.inter_eq_self_of_subset_right old] at eq
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  unfold width at hi lo
  unfold doors
  omega

end GroupOptimization.GeneralDeltaIP.Mark.Outer
