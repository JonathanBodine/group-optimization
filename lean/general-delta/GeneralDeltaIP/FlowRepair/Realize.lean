import GeneralDeltaIP.FlowRepair.Projection
import GeneralDeltaIP.FlowRepair.Reduce
import GeneralDeltaIP.FlowRepair.Fill

/-! # Realizing a balanced binary selection at cost at most its weight -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical
open FlowPrivate Terminals ResiduePatterns

variable {G : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {t : ℚ}

namespace Roots

variable {U : Finset E} {S : Finset (J.Edge U)}

private def localItem (R : J.Roots E) (i : Fin J.s) (u : E) : Fin (J.T i).size :=
  if eq : R.table u = i then eq ▸ R.item u else J.x i

private theorem bucket_word (h : J.Ready r)
    (cheap : ∑ u ∈ U, (R.w u : ℚ) ≤ t)
    (bal : (∑ e ∈ S, Values (R.network U) e) = 0)
    (i : Fin J.s) (H : AddSubgroup G)
    (base : R.bucket S i ≠ ∅ → J.baseline t H i) :
    ∃ w, (R.bucket S i = ∅ → w = J.x i) ∧
      J.contrib i w = ∑ u ∈ R.bucket S i, Values R.dart u.val ∧
      QuotientAddGroup.mk' H (J.shift i w) =
        QuotientAddGroup.mk' H (∑ u ∈ R.bucket S i, R.gain u.val) ∧
      J.reduced i w ≤ ∑ u ∈ R.bucket S i, R.w u.val := by
  by_cases ne : R.bucket S i = ∅
  · exact ⟨J.x i,by simp [ne]⟩
  let L := (R.bucket S i).toList.map (fun u ↦ R.localItem i u.val)
  have eq {K : Type} [AddCommMonoid K] (f : ∀ i, Fin (J.T i).size → K) :
      (L.map (f i)).sum = ∑ u ∈ R.bucket S i, f (R.table u.val) (R.item u.val) := by
    unfold L
    rw [List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    apply sum_congr rfl
    intro u hu
    obtain rfl := (mem_filter.mp hu).2
    simp [localItem]
  have em : (L.map (J.move i)).sum =
      ∑ u ∈ R.bucket S i, rootKey (R.plus u.val) (R.minus u.val) := by
    rw [eq J.move]
    simp only [R.key]
  have ew : (L.map (J.weight i)).sum = ∑ u ∈ R.bucket S i, R.w u.val := eq J.weight
  have roots : ∀ u ∈ L, J.IsRoot i u := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain rfl := (mem_filter.mp (Finset.mem_toList.mp hu)).2
    exact ⟨_,_,by simpa [localItem] using R.key u.val⟩
  have small : ((L.map (J.weight i)).sum : ℚ) ≤ t := by
    rw [ew,Int.cast_sum]
    rw [← sum_attach U (fun u ↦ (R.w u : ℚ))] at cheap
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
      by exact_mod_cast weight_nonneg h (R.table u.val) (R.item u.val)) cheap
  obtain ⟨w,mv,sh,cost⟩ := recover h (base ne) L roots
    (by rw [em]; exact fun k ↦ picked_bound i k bal) small
  rw [ew] at cost
  refine ⟨w,fun e ↦ (ne e).elim,?_,?_,cost⟩
  · rw [contrib,mv,eq J.move,emit_sum]
    apply sum_congr rfl
    intro u hu
    obtain rfl := (mem_filter.mp hu).2
    exact R.contrib_eq _
  rw [eq J.shift] at sh
  exact sh

variable [Fintype G]

theorem missing (P : J.Reserve t) (R : J.Roots E) (U : Finset E)
    {y : J.Word} (h : J.Ready r) (opt : J.optimal y) (pos : 0 < t)
    (big : (Fintype.card G + 1 : ℚ) * t < J.excess y)
    (cheap : ∑ u ∈ U, (R.w u : ℚ) ≤ t) (away : ∀ u ∈ U, R.table u ∉ P.S) :
    ∃ a, ∀ S : Finset (J.Edge U), (∑ e ∈ S, Values (R.network U) e) = 0 →
      ∑ e ∈ S, R.label U P.H e ≠ a := by
  refine ⟨QuotientAddGroup.mk' P.H J.goal,?_⟩
  intro S bal gain
  have nil (i) (hi : i ∈ P.S) : R.bucket S i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    exact away _ u.property ((mem_filter.mp hu).2.symm ▸ hi)
  choose w free eff net cost using fun i ↦ bucket_word h cheap bal i P.H
    (fun ne ↦ P.outside i fun hi ↦ ne (nil i hi))
  have collect {K : Type} [AddCommMonoid K] (f : E → K) :
      ∑ i, ∑ u ∈ R.bucket S i, f u.val = ∑ u ∈ picked S, f u.val :=
    sum_fiberwise (picked S) (fun u ↦ R.table u.val) (fun u ↦ f u.val)
  apply P.forbid h opt pos big (w := w) (fun i hi ↦ free i (nil i hi))
  · rw [effect,sum_congr rfl (fun i _ ↦ eff i),collect (Values R.dart)]
    exact picked_values bal
  · rw [picked_gain] at gain
    rw [Instance.net,map_sum,sum_congr rfl (fun i _ ↦ net i),← map_sum,collect R.gain]
    exact gain
  have le := sum_le_sum (s := univ) (fun i _ ↦ cost i)
  rw [collect R.w] at le
  apply le_trans (Int.cast_le.mpr le)
  rw [Int.cast_sum]
  rw [← sum_attach U (fun u ↦ (R.w u : ℚ))] at cheap
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦
    by exact_mod_cast weight_nonneg h (R.table u.val) (R.item u.val)) cheap

end Roots

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
