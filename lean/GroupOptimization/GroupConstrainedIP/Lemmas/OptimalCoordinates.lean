import Mathlib

/-!
# Coordinates of an optimal face

Among minimizers, choose one with the fewest tight inequalities. Every
minimizer is tight on those same rows, by taking a midpoint. Conversely
one can extrapolate a short distance from this point away from any
feasible point tight on all those rows.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP
open Finset Filter Topology
open scoped Classical

theorem optimal_coordinates {E I : Type} [Fintype I] (F : E → Prop) (s : E → I → ℝ)
    (c : E → ℝ) (mix : E → E → ℝ → E)
    (closed : ∀ x y t, F x → F y → F (mix x y t))
    (slack : ∀ x y t i, s (mix x y t) i = (1-t) * s x i + t * s y i)
    (cost : ∀ x y t, c (mix x y t) = (1-t) * c x + t * c y)
    (z : E) (hz : F z) (hpos : ∀ i, 0 ≤ s z i)
    (hmin : ∀ y, F y → (∀ i, 0 ≤ s y i) → c z ≤ c y) :
    ∃ x, ∀ y, F y → (∀ i, 0 ≤ s y i) → (c y = c z ↔ ∀ i, s x i = 0 → s y i = 0) := by
  let tight := fun x ↦ univ.filter fun i ↦ s x i = 0
  let P (n : ℕ) := ∃ x, F x ∧ (∀ i, 0 ≤ s x i) ∧ c x = c z ∧ (tight x).card = n
  have hp : ∃ n, P n := ⟨_,z,hz,hpos,rfl,rfl⟩
  obtain ⟨x,hx,hx',he,hc⟩ := Nat.find_spec hp
  refine ⟨x,fun y hy hy' ↦ ⟨?_,?_⟩⟩
  · intro h i hi
    let w := mix x y (1/2)
    have hw (j) : s w j = (s x j + s y j) / 2 := by unfold w; rw [slack]; ring
    have hn : P (tight w).card := by
      refine ⟨w,closed x y _ hx hy, fun j ↦ ?_, ?_, rfl⟩
      · rw [hw]; linarith [hx' j,hy' j]
      · unfold w; rw [cost,h,he];ring
    have sub : tight w ⊆ tight x := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      rw [hw] at hh
      exact mem_filter.mpr ⟨mem_univ _, by linarith [hx' j,hy' j]⟩
    have eq := eq_of_subset_of_card_le sub (hc.le.trans (Nat.find_min' hp hn))
    have hw' : s w i = 0 := (mem_filter.mp (eq.symm ▸
      (show i ∈ tight x from mem_filter.mpr ⟨mem_univ _,hi⟩) : i ∈ tight w)).2
    rw [hw] at hw'
    linarith
  · intro h
    have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ s (mix x y t) i := by
      apply eventually_all.mpr
      intro i
      simp only [slack]
      rcases (hx' i).eq_or_lt with hi|hi
      · simp [← hi,h i hi.symm]
      · have hc : Continuous (fun t : ℝ ↦ (1-t) * s x i + t * s y i) := by fun_prop
        exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hi))).mono
          (fun _ ht ↦ le_of_lt ht)
    obtain ⟨t,ht,hn⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)) (a := 0))).exists
    change t < 0 at hn
    have hh := hmin _ (closed _ _ t hx hy) ht
    rw [cost,he] at hh
    exact le_antisymm (by nlinarith [hmin y hy hy']) (hmin y hy hy')

end GroupOptimization.GroupConstrainedIP
