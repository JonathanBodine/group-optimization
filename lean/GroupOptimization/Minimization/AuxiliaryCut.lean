import GroupOptimization.Minimization.Cut

/-!
# One ordinary directed minimum cut per pinned weighted problem

Paper I, Lemma 5.2. A threshold above the sum of the original
and terminal capacities enforces all the implications and pins. The direct
arc implements the explicit empty-family flag, including on an empty ground set.
-/

namespace GroupOptimization.GroupSFM.Cut

variable {n : ℕ} {X : Finset (Fin n)} {M : ℚ} {d : Presentation (Fin n)}

def implications (d : Presentation (Fin n)) (M : ℚ) : List (Edge n) :=
  d.arcs.map fun a ↦ (a, M)

theorem implications_nonneg (d : Presentation (Fin n)) (hm : 0 ≤ M) :
    Nonnegative (implications d M) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact hm

theorem implications_zero (M) (h : d.Closed X) :
    leaving (implications d M) X = 0 := by
  have he : ∀ a ∈ implications d M, price X a = 0 := by
    intro a ha
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
    exact ite_eq_right (fun hv ↦ hv.2 (h a hmem hv.1))
  unfold leaving
  rw [List.map_congr_left he]
  simp

theorem closed_of_lt (hm : 0 ≤ M) (h : leaving (implications d M) X < M) :
    d.Closed X := by
  intro a ha hv
  by_contra hw
  have he : M ∈ (implications d M).map (price X) :=
    List.mem_map.mpr ⟨(a, M), List.mem_map.mpr ⟨a, ha, rfl⟩, ite_eq_left ⟨hv, hw⟩⟩
  apply not_le_of_gt h (List.single_le_sum ?_ M he)
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact price_nonneg (implications_nonneg d hm _ ha) X

namespace Weighted

variable (W : Weighted n)

/-- Lemma 5.2. Replacing vertex weights by terminal arcs adds the sum of positive weights. -/
def shift := ∑ v, max (W.weight v) 0

/-- Lemma 5.2. The separating capacity c∞ is one more than the total capacity
of the original arcs and the weight arcs. -/
def limit := (W.arcs.map Prod.snd).sum + (∑ v, |W.weight v|) + 1

theorem limit_pos : 0 < W.limit := by
  have h : 0 ≤ (W.arcs.map Prod.snd).sum := by
    refine List.sum_nonneg fun q hq ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact W.nonneg a ha
  exact add_pos_of_nonneg_of_pos (add_nonneg h (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    one_pos

def fee (X : Finset (Fin n)) (v : Fin n) :=
  if v ∈ X then max (-W.weight v) 0 else max (W.weight v) 0

theorem translate (X) : W.cost X + W.shift = leaving W.arcs X + ∑ v, W.fee X v := by
  have he : (∑ v, W.fee X v) = W.shift - ∑ v ∈ X, W.weight v := by
    unfold shift
    have hs : (∑ v ∈ X, W.weight v) = ∑ v, if v ∈ X then W.weight v else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hs, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hx : v ∈ X
    · rcases le_total (W.weight v) 0 with hw | hw
      · simp [fee, hx, max_eq_right hw, max_eq_left (neg_nonneg.mpr hw)]
      · simp [fee, hx, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
    · simp [fee, hx]
  rw [he, cost]
  abel

theorem bounds (X) : 0 ≤ W.cost X + W.shift ∧ W.cost X + W.shift < W.limit := by
  rw [translate]
  have hl (v) : 0 ≤ W.fee X v := by
    unfold fee
    split <;> exact le_max_right ..
  have hu (v) : W.fee X v ≤ |W.weight v| := by
    unfold fee
    split
    · exact max_le (neg_le_abs _) (abs_nonneg _)
    · exact max_le (le_abs_self _) (abs_nonneg _)
  exact ⟨add_nonneg (leaving_nonneg W.nonneg _) (Finset.sum_nonneg fun v _ ↦ hl v),
    (add_le_add (leaving_le W.nonneg _) (Finset.sum_le_sum fun v _ ↦ hu v)).trans_lt
      (lt_add_one _)⟩

/-- Lemma 5.2 with additional inclusions P, exclusions Q and an empty-family flag.
The terminal capacities combine the weight arcs and the membership arcs.
The direct arc has capacity zero unless the flag declares the family empty. -/
def network (d : Presentation (Fin n)) (P Q : Finset (Fin n)) : Network n where
  arcs := W.arcs ++ implications d W.limit
  source := fun v ↦ max (W.weight v) 0 + if v ∈ d.required ∪ P then W.limit else 0
  sink := fun v ↦ max (-W.weight v) 0 + if v ∈ d.excluded ∪ Q then W.limit else 0
  direct := if d.empty then W.limit else 0
  internal_nonneg := by
    intro a ha
    exact (List.mem_append.mp ha).elim (W.nonneg a) (implications_nonneg d W.limit_pos.le a)
  source_nonneg := by
    intro v; exact add_nonneg (le_max_right ..) (by split; exact W.limit_pos.le; rfl)
  sink_nonneg := by
    intro v; exact add_nonneg (le_max_right ..) (by split; exact W.limit_pos.le; rfl)
  direct_nonneg := by split; exact W.limit_pos.le; rfl

end Weighted

end GroupOptimization.GroupSFM.Cut
