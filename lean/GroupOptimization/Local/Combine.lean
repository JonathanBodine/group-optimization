module

public import GroupOptimization.Local.Offers
public import GroupOptimization.Local.Patterns
public import GroupOptimization.Local.Ready

/-!
# Combining independent additions modulo the affordable periods

Starting with defaults at individual extensions, combine them by uncrossing.
The discarded meet options at Y are affordable. Their label changes belong to
the period subgroup at each unreserved table. Thus the total change agrees
modulo the period subgroup with the sum of the recorded changes.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {B D : Finset (Finset V)} {Y : Finset V} {F : Finset V → ℝ}
variable {I J : Finset ι} {j : ι} {α η : ℝ} {π : ι → Finset V → ℝ} {K : AddSubgroup G}

/-- The increments of a modular valuation across independent extensions add. -/
theorem Modular.full_sum {b : Finset V → G} (h : Modular D b) (hD : UnionInterClosed D)
    (hy : Y ∈ D) (hb : B ⊆ ready D Y) :
    b (full Y B) - b Y = ∑ X ∈ B, (b X - b Y) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert X B hx ih =>
    obtain ⟨hx', hb'⟩ := insert_subset_iff.mp hb
    have hval := h (mem_ready.mp hx').1 (full_mem hD hy hb')
    rw [ready_inter_full hD hb' hx' hx] at hval
    rw [full_insert, sum_insert hx, ← ih hb']
    calc
      _ = b Y + b (X ∪ full Y B) - b Y - b Y := by abel
      _ = _ := by rw [hval]; abel

namespace Menu

variable {M : Menu V G ι d}

/-- The preliminary union option at an unreserved table. We charge at most dη
per extension and only use affordability of the discarded meet labels at Y. -/
theorem Efficient.combine (he : M.Efficient D J η π) (h : M.Valid D J F)
    (hD : UnionInterClosed D) (hy : Y ∈ D) (hb : B ⊆ ready D Y) (hj : j ∈ J)
    (hη : 0 ≤ η) (hsize : B.card * ((d : ℝ) * η) ≤ α)
    (hper : ∀ a, M.Cheap j Y α a → a - M.defaultLabel j Y ∈ K) :
    ∃ a, M.Cheap j (full Y B) (B.card * ((d : ℝ) * η)) a ∧
      a - M.defaultLabel j Y - ∑ X ∈ B, (M.defaultLabel j X - M.defaultLabel j Y) ∈ K := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨M.defaultLabel j Y, ?_, by simp⟩
    simpa using h.cheap_default hj hy (le_refl 0)
  | @insert X B hx ih =>
    obtain ⟨hx', hb'⟩ := insert_subset_iff.mp hb
    have hxd := (mem_ready.mp hx').1
    have hu := full_mem hD hy hb'
    have hcost : (B.card : ℝ) * (d * η) ≤ (insert X B).card * ((d : ℝ) * η) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_insert ..)))
        (by positivity)
    obtain ⟨a, ⟨p, hp, hpc⟩, ha⟩ := ih hb' (hcost.trans hsize)
    obtain ⟨u, v, r, s, hr, hs, hav, hc⟩ :=
      he.cross j hj hxd hu (h.defaults j hj hxd) hp
    rw [ready_inter_full hD hb' hx' hx] at hr hc
    have hr0 := h.nonneg j hj hy hr
    have hs0 := h.nonneg j hj (hD.union hxd hu) hs
    have hbound : r + s ≤ (insert X B).card * ((d : ℝ) * η) := by
      rw [card_insert_of_notMem hx]
      push_cast
      linarith [(he.bounds j hj hy).2, (he.bounds j hj hxd).1]
    have hmeet := hper u ⟨r, hr, (le_add_of_nonneg_right hs0).trans (hbound.trans hsize)⟩
    rw [full_insert]
    refine ⟨v, ⟨s, hs, (le_add_of_nonneg_left hr0).trans hbound⟩, ?_⟩
    rw [sum_insert hx]
    have hv : v = M.defaultLabel j X + a - u := by
      rw [← hav]; abel
    rw [hv]
    convert K.sub_mem ha hmeet using 1
    abel

/-- Conservation of total label modulo K, including the modular base labels. -/
theorem Valid.combined_value (h : M.Valid D J F) (hD : UnionInterClosed D) (hy : Y ∈ D)
    (hb : B ⊆ ready D Y) (a : ι → G)
    (hz : ∑ X ∈ B, (M.total J X - M.total J Y) = 0)
    (hk : ∀ j ∈ J, a j - M.defaultLabel j Y -
      ∑ X ∈ B, (M.defaultLabel j X - M.defaultLabel j Y) ∈ K) :
    M.value J (full Y B) a - M.total J Y ∈ K := by
  have he : ∑ X ∈ B, (M.total J X - M.total J Y) =
      M.base (full Y B) - M.base Y +
        ∑ j ∈ J, ∑ X ∈ B, (M.defaultLabel j X - M.defaultLabel j Y) := by
    rw [h.modular.full_sum hD hy hb, sum_comm (s := J), ← sum_add_distrib]
    refine sum_congr rfl fun X _ ↦ ?_
    unfold total value
    rw [sum_sub_distrib]
    abel
  have hsum := K.sum_mem hk
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  rw [← sub_zero (M.value J (full Y B) a - M.total J Y), ← hz, he]
  unfold total value
  convert hsum using 1
  abel

omit [AddCommGroup G] in
theorem Same.between {U X : Finset V} (he : M.Same j U Y) (h1 : Y ⊆ X) (h2 : X ⊆ U) :
    M.Same j X Y := fun i ↦ Subset.antisymm
  ((inter_subset_inter h2 Subset.rfl).trans (he i).le) (inter_subset_inter h1 Subset.rfl)

/-- Combine all table options, then use a reserved correction to restore zero. -/
theorem Efficient.assemble [Fintype G] (he : M.Efficient D J η π) (h : M.Valid D J F)
    (hD : UnionInterClosed D) (hy : Y ∈ D) (hb : B ⊆ ready D Y)
    (hη : 0 ≤ η) (hsize : B.card * ((d : ℝ) * η) ≤ α)
    (hzero : M.Available J Y α 0) (hi : I ⊆ J)
    (hs : ∀ j ∈ I, M.Same j (full Y B) Y)
    (heq : sums (M.gains Y α) I = sums (M.gains Y α) J)
    (hper : ∀ j ∈ J, j ∉ I → ∀ a, M.Cheap j Y α a →
      a - M.defaultLabel j Y ∈ periods (sums (M.gains Y α) J))
    (hz : ∑ X ∈ B, (M.total J X - M.total J Y) = 0) :
    M.Available J (full Y B) α 0 := by
  let K := periods (sums (M.gains Y α) J)
  have hu := full_mem hD hy hb
  have hα : 0 ≤ α := le_trans (by positivity) hsize
  have hex (j : ι) : ∃ a, j ∈ J → M.Cheap j (full Y B) α a ∧
      (j ∈ I → a = M.defaultLabel j Y) ∧
      a - M.defaultLabel j Y - ∑ X ∈ B, (M.defaultLabel j X - M.defaultLabel j Y) ∈ K := by
    by_cases hj : j ∈ J
    · by_cases hji : j ∈ I
      · refine ⟨M.defaultLabel j Y, fun _ ↦
          ⟨(h.cheap_same hj hu hy (hs j hji)).mpr (h.cheap_default hj hy hα),
            fun _ ↦ rfl, ?_⟩⟩
        have hdefault (X) (hx : X ∈ B) : M.defaultLabel j X = M.defaultLabel j Y := by
          obtain ⟨hxd, hyx, _⟩ := mem_ready.mp (hb hx)
          exact (h.depends j hj hxd hy ((hs j hji).between hyx.1
            ((subset_cover hx).trans subset_union_right))).1
        rw [sum_eq_zero (fun X hx ↦ sub_eq_zero.mpr (hdefault X hx))]
        simp
      obtain ⟨a, ⟨p, hp, hpc⟩, hk⟩ := he.combine h hD hy hb hj hη hsize (hper j hj hji)
      exact ⟨a, fun _ ↦ ⟨⟨p, hp, hpc.trans hsize⟩, fun hin ↦ (hji hin).elim, hk⟩⟩
    exact ⟨0, fun hin ↦ (hj hin).elim⟩
  choose a ha using hex
  have hdiff := h.combined_value hD hy hb a hz (K := K) (fun j hj ↦ (ha j hj).2.2)
  have hnew := mem_periods.mp (K.neg_mem hdiff) hzero.negative_total
  rw [show -(M.value J (full Y B) a - M.total J Y) + -M.total J Y =
    -M.value J (full Y B) a by abel, ← heq] at hnew
  exact h.restore hy hu hi hs a (fun j hj ↦ (ha j hj).1)
    (fun j hj ↦ (ha j (hi hj)).2.1 hj) hnew

end Menu

end GroupOptimization.Positive.Local
