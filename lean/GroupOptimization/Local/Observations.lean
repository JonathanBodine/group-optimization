module

public import GroupOptimization.Local.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Reading an ordered observation on one chain

Paper I, Proposition C.4. A threshold with nonempty pass and fail regions
is equivalent, on the family, to membership of one element. The thresholds
used below are exactly the attained values above the minimum. No assumption
on the number of elements of the ambient ordered type is needed.
-/

@[expose] public section

namespace GroupOptimization.Positive.Local

open Finset

variable {V α : Type*} [DecidableEq V] [LinearOrder α] {L : Finset (Finset V)}
variable {b : Finset V → α}

/-- A lattice homomorphism on the family into a total order. -/
structure Observation (L : Finset (Finset V)) (b : Finset V → α) : Prop where
  inter : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → b (X ∩ Y) = min (b X) (b Y)
  union : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → b (X ∪ Y) = max (b X) (b Y)

/-- The order of observations, including equality, is read from the length
of the selected prefix. -/
structure Encodes (L : Finset (Finset V)) (b : Finset V → α) (xs : List V) : Prop where
  distinct : xs.Nodup
  initial : ∀ X ∈ L, ∃ n, X ∩ xs.toFinset = (xs.take n).toFinset
  reads : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L →
    ((X ∩ xs.toFinset).card ≤ (Y ∩ xs.toFinset).card ↔ b X ≤ b Y)

namespace Observation

theorem pin (h : Observation L b) (hL : UnionInterClosed L) {t : α}
    (hp : ∃ X ∈ L, t ≤ b X) (hf : ∃ X ∈ L, b X < t) :
    ∃ v, ∀ X ∈ L, v ∈ X ↔ t ≤ b X := by
  obtain ⟨P, hp, hmin⟩ := (L.filter fun X ↦ t ≤ b X).exists_min_image card
    (by obtain ⟨X, hx⟩ := hp; exact ⟨X, mem_filter.mpr hx⟩)
  obtain ⟨N, hn, hmax⟩ := (L.filter fun X ↦ b X < t).exists_max_image card
    (by obtain ⟨X, hx⟩ := hf; exact ⟨X, mem_filter.mpr hx⟩)
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  obtain ⟨hn, hn'⟩ := mem_filter.mp hn
  have hnot : ¬ P ⊆ N := by
    intro hs
    have he := h.inter hp hn
    rw [inter_eq_left.mpr hs] at he
    exact (not_lt_of_ge (ht.trans (min_eq_left_iff.mp he.symm))) hn'
  obtain ⟨v, hv, hvn⟩ := not_subset.mp hnot
  refine ⟨v, fun X hx ↦ ⟨fun hvx ↦ ?_, fun hxt ↦ ?_⟩⟩
  · by_contra! hxt
    have hu := hmax (N ∪ X) (mem_filter.mpr
      ⟨hL.union hn hx, by rw [h.union hn hx]; exact max_lt hn' hxt⟩)
    exact hvn ((eq_of_subset_of_card_le subset_union_left hu).symm ▸ mem_union_right N hvx)
  · have hi := hmin (P ∩ X) (mem_filter.mpr
      ⟨hL.inter hp hx, by rw [h.inter hp hx]; exact le_min ht hxt⟩)
    exact (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_left hi).symm ▸ hv :
      v ∈ P ∩ X)).2

private theorem initialSegment {ι : Type*} [LinearOrder ι] (f : ι → V) (X : Finset V)
    (mono : ∀ i j, i ≤ j → f j ∈ X → f i ∈ X) (l : List ι) (hs : l.Pairwise (· ≤ ·)) :
    ∃ n, X ∩ (l.map f).toFinset = ((l.map f).take n).toFinset := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, htail⟩ := List.pairwise_cons.mp hs
    by_cases h : f i ∈ X
    · obtain ⟨n, hn⟩ := ih htail
      exact ⟨n+1, by simp [inter_insert_of_mem h, hn]⟩
    refine ⟨0, ?_⟩
    simp only [List.take_zero, List.toFinset_nil]
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hx, hm⟩ := mem_inter.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h hx
    exact h (mono i j (hi j hj) hx)

/-- Represent one observation by actual, distinct elements of the ground set. -/
theorem encode (h : Observation L b) (hL : UnionInterClosed L) :
    ∃ xs : List V, Encodes L b xs := by
  classical
  let s := (L.image b).filter fun t ↦ ∃ X ∈ L, b X < t
  have attained (t : s) : ∃ X ∈ L, b X = t.val :=
    mem_image.mp (mem_filter.mp t.property).1
  have place (t : s) : ∃ v, ∀ X ∈ L, v ∈ X ↔ t.val ≤ b X := by
    obtain ⟨X, hx, he⟩ := attained t
    exact h.pin hL ⟨X, hx, he.ge⟩ (mem_filter.mp t.property).2
  choose f hf using place
  have mono (i j : s) (he : f i = f j) : i ≤ j := by
    obtain ⟨X, hx, ht⟩ := attained j
    have hm : f i ∈ X := he.symm ▸ (hf j X hx).mpr ht.ge
    exact ((hf i X hx).mp hm).trans ht.le
  have inj : Function.Injective f :=
    fun i j he ↦ le_antisymm (mono i j he) (mono j i he.symm)
  let l := (univ : Finset s).sort (· ≤ ·)
  let C := (l.map f).toFinset
  have sub {X Y} (hx : X ∈ L) (hy : Y ∈ L) (hle : b X ≤ b Y) : X ∩ C ⊆ Y ∩ C := by
    intro v hv
    obtain ⟨hvx, hvc⟩ := mem_inter.mp hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvc)
    exact mem_inter.mpr ⟨(hf i Y hy).mpr (((hf i X hx).mp hvx).trans hle), hvc⟩
  refine ⟨l.map f, (sort_nodup _ _).map inj, fun X hx ↦ ?_, ?_⟩
  · exact initialSegment f X (fun i j hij hj ↦
      (hf i X hx).mpr (le_trans hij ((hf j X hx).mp hj))) l (pairwise_sort _ _)
  intro X Y hx hy
  refine ⟨fun hxy ↦ ?_, fun hle ↦ card_le_card (sub hx hy hle)⟩
  by_contra! hlt
  let t : s := ⟨b X, mem_filter.mpr ⟨mem_image_of_mem b hx, Y, hy, hlt⟩⟩
  have hv : f t ∈ X ∩ C :=
    mem_inter.mpr ⟨(hf t X hx).mpr le_rfl,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, by simp [l], rfl⟩)⟩
  have he : Y ∩ C = X ∩ C := eq_of_subset_of_card_le (sub hy hx hlt.le) hxy
  exact hlt.not_ge ((hf t Y hy).mp (mem_inter.mp (he.symm ▸ hv : f t ∈ Y ∩ C)).1)

end Observation

end GroupOptimization.Positive.Local
