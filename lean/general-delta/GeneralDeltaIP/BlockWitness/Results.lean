import GeneralDeltaChallenges.BlockWitness

/-! # One additional witness on at most three sites

A nonzero vector annihilated by a signing uses at least two sites.
Choose a witness using the possible third site whenever it occurs.
For any second signing, either the sum or the difference of the two
signings vanishes except at one site. Testing the two witnesses
therefore suffices to determine whether it vanishes on the block.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {A : Finset V} {σ η t w : V → ℤ} {W : Set (V → ℤ)}

private theorem one_site {u : V → ℤ} (small : A.card ≤ 1) (supp : OnSites A u)
    (total : ∑ i, u i = 0) (i : V) : u i = 0 := by
  by_cases hi : i ∈ A
  · rw [sum_eq_single_of_mem i (mem_univ _)] at total
    · exact total
    exact fun j _ ne ↦ supp j (fun hj ↦ ne (card_le_one.mp small j hj i hi))
  exact supp i hi

private theorem few_zeros (size : A.card ≤ 3) (signs : Signs σ)
    (supp : OnSites A t) (ne : t ≠ 0) (zero : σ ⬝ᵥ t = 0) :
    (A.filter fun i ↦ t i = 0).card ≤ 1 := by
  have count := card_filter_add_card_filter_not (s := A) (fun i ↦ t i = 0)
  by_contra! large
  have small : (A.filter fun i ↦ ¬ t i = 0).card ≤ 1 := by omega
  have outside : OnSites (A.filter fun i ↦ ¬ t i = 0) (fun i ↦ σ i * t i) := by
    intro i hi
    change σ i * t i = 0
    by_cases mem : i ∈ A
    · simp [mem] at hi
      rw [hi, mul_zero]
    rw [supp i mem, mul_zero]
  apply ne
  funext i
  exact (mul_eq_zero.mp (one_site small outside zero i)).resolve_left
    (abs_ne_zero.mp ((signs i).trans_ne one_ne_zero))

private theorem cover (size : A.card ≤ 3) (signs : Signs σ)
    (supp : ∀ x ∈ W, OnSites A x) (ht : t ∈ W) (ne : t ≠ 0) (zero : σ ⬝ᵥ t = 0) :
    ∃ w ∈ W, ∀ x ∈ W, ∀ i, t i = 0 → w i = 0 → x i = 0 := by
  have small := few_zeros size signs (supp _ ht) ne zero
  by_cases extra : ∃ w ∈ W, ∃ j, t j = 0 ∧ w j ≠ 0
  · obtain ⟨w, hw, j, tj, wj⟩ := extra
    refine ⟨w, hw, fun x hx i ti wi ↦ ?_⟩
    by_cases hi : i ∈ A
    · have hj : j ∈ A := by_contra fun miss ↦ wj (supp _ hw j miss)
      have eq := card_le_one.mp small i (mem_filter.mpr ⟨hi, ti⟩) j (mem_filter.mpr ⟨hj, tj⟩)
      exact (wj (eq ▸ wi)).elim
    exact supp _ hx i hi
  exact ⟨t, ht, fun x hx i ti _ ↦ by_contra fun nz ↦ extra ⟨x, hx, i, ti, nz⟩⟩

private theorem test {S : Finset V} {δ : V → ℤ} (small : S.card ≤ 1)
    (supp : ∀ x ∈ W, OnSites A x) (ht : t ∈ W) (hw : w ∈ W)
    (both : ∀ x ∈ W, ∀ i, t i = 0 → w i = 0 → x i = 0)
    (off : ∀ i ∈ A, i ∉ S → δ i = 0) (zt : δ ⬝ᵥ t = 0) (zw : δ ⬝ᵥ w = 0) :
    ∀ x ∈ W, δ ⬝ᵥ x = 0 := by
  have restricted (y) (hy : y ∈ W) : OnSites S (fun i ↦ δ i * y i) := by
    intro i hi
    change δ i * y i = 0
    by_cases mem : i ∈ A
    · rw [off i mem hi, zero_mul]
    rw [supp _ hy i mem, mul_zero]
  intro x hx
  apply sum_eq_zero
  intro i _
  by_cases hi : δ i = 0
  · exact mul_eq_zero_of_left hi _
  have tz := (mul_eq_zero.mp (one_site small (restricted t ht) zt i)).resolve_left hi
  have wz := (mul_eq_zero.mp (one_site small (restricted w hw) zw i)).resolve_left hi
  exact mul_eq_zero_of_right _ (both x hx i tz wz)

theorem blockWitness : BlockWitness := by
  intro V _ A size σ signs W supp t ht
  by_cases zero : ∀ x ∈ W, σ ⬝ᵥ x = 0
  swap
  · push Not at zero
    obtain ⟨w, hw, nz⟩ := zero
    exact ⟨w, hw, fun _ _ _ eq ↦ (nz eq).elim⟩
  by_cases ne : t = 0
  · exact ⟨t, ht, fun _ _ nz ↦ (nz ne).elim⟩
  obtain ⟨w, hw, both⟩ := cover size signs supp ht ne (zero _ ht)
  refine ⟨w, hw, ?_⟩
  intro η unit _ sw et ew x hx
  have count := card_filter_add_card_filter_not (s := A) (fun i ↦ η i = σ i)
  by_cases small : (A.filter fun i ↦ η i = σ i).card ≤ 1
  · have off : ∀ i ∈ A, i ∉ A.filter (fun i ↦ η i = σ i) → (η + σ) i = 0 := by
      intro i hi miss
      simp [hi] at miss
      have a := (abs_eq (by decide)).mp (unit i)
      have b := (abs_eq (by decide)).mp (signs i)
      rw [Pi.add_apply]
      omega
    have eq := test small supp ht hw both off (by rw [add_dotProduct, et, zero _ ht, add_zero])
      (by rw [add_dotProduct, ew, sw, add_zero]) x hx
    rwa [add_dotProduct, zero _ hx, add_zero] at eq
  have few : (A.filter fun i ↦ ¬ η i = σ i).card ≤ 1 := by omega
  have off : ∀ i ∈ A, i ∉ A.filter (fun i ↦ ¬ η i = σ i) → (η - σ) i = 0 := by
    intro i hi miss
    simp [hi] at miss
    exact sub_eq_zero.mpr miss
  have eq := test few supp ht hw both off (by rw [sub_dotProduct, et, zero _ ht, sub_zero])
    (by rw [sub_dotProduct, ew, sw, sub_zero]) x hx
  rwa [sub_dotProduct, zero _ hx, sub_zero] at eq

end GroupOptimization.GeneralDeltaIP.Flow
