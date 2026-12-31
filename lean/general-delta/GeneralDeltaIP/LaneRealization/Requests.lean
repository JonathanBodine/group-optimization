import GeneralDeltaIP.LaneRealization.Low
import GeneralDeltaIP.MatrixTables.Requests

/-!
# Requesting the sum of all lanes at a slot

Combine the arcs within each lane first. Each numbered lane has total
transfer in the high subgroup, leaving at most the unnumbered lane
outside. Thus the short-family request lemma applies with k+2 terms.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes.Realization

open Finset Assembly StarRefinement GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k v : ℕ}
  {P : Tables I a G} {D : Graph v a} {N : Network P k A} {S : Finset A}

private theorem combine {L : Type} [Fintype L] {q : ℕ} {T : TransferTable G}
    (f : L → Transfer) (b : L → Tag G) (size : Fintype.card L ≤ q)
    (ok : ∀ j, T.allow (f j) (b j))
    (one : ∀ i j, i ≠ j → f i ∉ T.high → f j ∈ T.high) :
    T.Request q (∑ j, f j) (∑ j, b j) := by
  let e := (Fintype.equivFin L).symm
  rw [← e.sum_comp f, ← e.sum_comp b]
  exact MatrixTables.request size (fun i ↦ ok (e i))
    (fun i j ne ↦ one _ _ (e.injective.ne ne))

theorem requests {q : ℕ} (h : (channels N D).Valid S) (size : k + 2 ≤ q) (i : I) :
    (P.entry i).Request q (transfers N S i) (totals N S i) := by
  let R := S.filter fun e ↦ N.slot e = i
  let lane (l) := R.filter fun e ↦ N.lane e = l
  let f (l) := ∑ e ∈ lane l, root (N.src e) (N.dst e)
  let b (l) := ∑ e ∈ lane l, N.tag e
  have rows (l) (e) (he : e ∈ lane l) : e ∈ S ∧ N.slot e = i ∧ N.lane e = l := by
    obtain ⟨hr, eq⟩ := mem_filter.mp he
    obtain ⟨hs, slot⟩ := mem_filter.mp hr
    exact ⟨hs, slot, eq⟩
  have ok (l) : (P.entry i).allow (f l) (b l) := per_lane h i l _ (rows l)
  have hi (l) (ne : l ≠ none) : f l ∈ (P.entry i).high := by
    refine (P.entry i).high.sum_mem ?_
    intro e he
    obtain ⟨_, slot, eq⟩ := rows l e he
    rw [← slot]
    exact by_contra fun low ↦ ne (eq.symm.trans ((N.low e).mpr low))
  have count : Fintype.card (Option (Fin (k+1))) ≤ q := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact size
  have result := combine f b count ok fun l r different low ↦
    hi r (fun z ↦ low (hi l (fun u ↦ different (u.trans z.symm))))
  unfold f b lane at result
  rw [sum_fiberwise, sum_fiberwise] at result
  exact result

end GroupOptimization.GeneralDeltaIP.Packing.Lanes.Realization
