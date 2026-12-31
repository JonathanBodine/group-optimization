import GeneralDeltaChallenges.SiteConvexity
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Keeping the mean and price while reducing the number of sites

Apply Carathéodory in r+1 coordinates, using the price as one additional
coordinate. The support bound r+2 still fits within half the total mass
4(r+1), and no affine interpolation of prices is needed.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain.Site

open Module

theorem sparse {r : ℕ} {ι : Type} [Fintype ι]
    (v : ι → Fin r → ℤ) (price a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → ι) (b : κ → ℝ), Fintype.card κ ≤ r + 2 ∧
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧
      (∀ j, ∑ i, b i * (v (f i) j : ℝ) = ∑ i, a i * (v i j : ℝ)) ∧
      ∑ i, b i * price (f i) = ∑ i, a i * price i := by
  let p : ι → (Fin r → ℝ) × ℝ := fun i => (fun j => (v i j : ℝ), price i)
  have hh : ∑ i, a i • p i ∈ convexHull ℝ (Set.range p) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) hs
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨κ, hκ, q, b, hq, hi, hb, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  have hle := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (vectorSpan ℝ (Set.range q)).finrank_le 1)
  rw [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at hle
  have hx (i : κ) : ∃ j, p j = q i := hq ⟨i, rfl⟩
  choose f hf using hx
  have hf' : q = p ∘ f := funext fun i => (hf i).symm
  rw [hf'] at he
  refine ⟨κ, hκ, f, b, hle, fun i => (hb i).le, hsum, ?_, ?_⟩
  · intro j
    simpa [Prod.fst_sum, Finset.sum_apply, p] using congrFun (congrArg Prod.fst he) j
  · simpa [Prod.snd_sum, p] using congrArg Prod.snd he

end GroupOptimization.GeneralDeltaIP.Gain.Site
