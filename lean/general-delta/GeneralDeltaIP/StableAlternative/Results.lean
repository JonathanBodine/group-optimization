import GeneralDeltaIP.StableAlternative.Coefficients
import GeneralDeltaIP.PinGap.Results

/-! # Pins or a bounded perturbation of the active profits -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {G : Graph V}
    {A Y S D P : Finset V} {w p : V → ℤ}

/-- Agreement on active pins makes the symmetric difference avoid
every original pin, since neither set contains inactive vertices. -/
private theorem avoids (sub : Y ⊆ A) (ss : S ⊆ A)
    (agree : S ∩ (P ∩ A) = Y ∩ (P ∩ A)) : Disjoint (flip Y S) P := by
  refine disjoint_left.mpr fun i hi pin ↦ ?_
  rcases mem_union.mp hi with left | right
  · obtain ⟨hy,hs⟩ := mem_sdiff.mp left
    have mem : i ∈ Y ∩ (P ∩ A) := mem_inter.mpr ⟨hy, mem_inter.mpr ⟨pin,sub hy⟩⟩
    rw [← agree] at mem
    exact hs (mem_inter.mp mem).1
  · obtain ⟨hs,hy⟩ := mem_sdiff.mp right
    have mem : i ∈ S ∩ (P ∩ A) := mem_inter.mpr ⟨hs, mem_inter.mpr ⟨pin,ss hs⟩⟩
    rw [agree] at mem
    exact hy (mem_inter.mp mem).1

private theorem change_gain (G : Graph V) (A Y S : Finset V) (w : V → ℤ) :
    (market G A w Y).gain (flip Y S) = (∑ i ∈ S, w i) - ∑ i ∈ Y, w i := by
  have eq := flip_gain Y (flip Y S) w
  rw [flip_twice] at eq
  exact eq.symm

/-- A penalty for removing a member of Y raises its profit. A penalty
for inserting any other vertex lowers its profit. -/
private def adjust (A Y : Finset V) (p : V → ℤ) (i : V) :=
  if i ∈ A then -signed Y p i else 0

private theorem adjusted_price (A Y : Finset V) {W : ℤ}
    (off : ∀ i, i ∉ P → p i = 0) (size : ∀ i, |p i| ≤ 2 * W) :
    priced (P ∩ A) W (adjust A Y p) := by
  constructor
  · intro i h
    by_cases hi : i ∈ A
    · have out : i ∉ P := fun hp ↦ h (mem_inter.mpr ⟨hp,hi⟩)
      simp [adjust, signed, off i out]
    simp [adjust, hi]
  · intro i
    by_cases hi : i ∈ A
    · by_cases hy : i ∈ Y <;> simpa [adjust, signed, hi, hy] using size i
    simpa [adjust, hi] using (abs_nonneg (p i)).trans (size i)

private theorem adjusted_gain (G : Graph V) (Y : Finset V) (w p : V → ℤ) (sub : D ⊆ A) :
    (market G A w Y).net p D = (market G A (w + adjust A Y p) Y).gain D := by
  rw [Market.net, Market.gain, Market.gain, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hy : i ∈ Y <;> simp [market, signed, adjust, sub hi, hy] <;> omega

variable [Fintype V] {K : ℕ}

private theorem pinned (sub : Y ⊆ A) (pins : (market G A w Y).pins K) :
    alternatives G A w Y K := by
  obtain ⟨P, size, opt⟩ := pins
  refine ⟨P ∩ A, inter_subset_right, (card_le_card inter_subset_left).trans size, .inl ?_⟩
  intro S ss ind agree
  have valid : (market G A w Y).F (flip Y S) := ⟨flip_subset sub ss, by rwa [flip_twice]⟩
  have low := opt _ valid (avoids sub ss agree)
  rwa [change_gain, sub_nonpos] at low

private theorem perturbed (sub : Y ⊆ A) (gap : (market G A w Y).gap (budget w) K) :
    alternatives G A w Y K := by
  obtain ⟨P, p, U, size, off, bound, cl, strict⟩ := gap
  refine ⟨P ∩ A, inter_subset_right, (card_le_card inter_subset_left).trans size,
    .inr ⟨U, adjust A Y p, cl, adjusted_price A Y off bound, ?_⟩⟩
  intro S ss ind
  have better := strict (flip Y S) ⟨flip_subset sub ss, by rwa [flip_twice]⟩
  rw [adjusted_gain G Y w p (flip_subset sub ss), adjusted_gain G Y w p cl.1,
    change_gain] at better
  rw [coeff_sum G A]
  omega

theorem stableAlternative : StableAlternative := by
  intro g
  obtain ⟨K, rule⟩ := pinOrGap (12*g+1) (by omega)
  refine ⟨K, ?_⟩
  intro V H _ _ _ _ G A w l Y size best
  exact (rule _ _ (flipRules g G A w l Y size best)).elim (pinned best.1) (perturbed best.1)

end GroupOptimization.GeneralDeltaIP.Stable
