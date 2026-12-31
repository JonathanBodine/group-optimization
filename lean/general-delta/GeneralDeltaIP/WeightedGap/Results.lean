import GeneralDeltaIP.WeightedGap.Step

/-! # The factor-sixteen packing estimate

All radius choices for the estimate can be made by finite averaging
after clearing denominators. The number of radii has no bearing on
the pricing algorithm. It only uses the resulting inequality.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

private theorem whole (hd : 0 < d) (nn : Nonneg G U a) (large : Girth G U a (2*d))
    (h : Loads G U μ) (pack : Pack G A r) (inside : A ⊆ U) (guard : Guarded G U A a) :
    ∃ S ⊆ A, Independent G S ∧
      (d : ℚ) * (total (mass μ) A - 2*total (mass μ) S) ≤ 16*r*price μ a := by
  induction r generalizing A with
  | zero =>
    obtain ⟨S,sub,ind,le⟩ := colored pack.no_odd (mass μ)
    exact ⟨S,sub,ind,by simpa using
      mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ d by positivity) (sub_nonpos.mpr le)⟩
  | succ r ih =>
    by_cases odd : Odd G A
    · obtain ⟨B,S,sub,safe,left,out,ind,clear,cost⟩ := peelStep pack hd nn large h inside guard odd
      obtain ⟨T,small,free,low⟩ := ih left (sub.trans inside) safe
      have sep : Disjoint S T := disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (out hx)).2 (small hy)
      refine ⟨S ∪ T,union_subset (out.trans sdiff_subset) (small.trans sub),
        ind.combine free (fun x hx y hy ↦ clear x hx y (small hy)),?_⟩
      have totalUnion : total (mass μ) (S ∪ T) = total (mass μ) S + total (mass μ) T := sum_union sep
      rw [totalUnion,Nat.cast_succ]
      linarith
    obtain ⟨S,sub,ind,le⟩ := colored odd (mass μ)
    have nonneg := h.price_nonneg a
    exact ⟨S,sub,ind,(mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr le)).trans (by positivity)⟩

theorem weightedGap : WeightedGap := by
  intro V _ G U r pack a d hd nn large μ h
  exact whole hd nn large h pack (Subset.refl _) (fun _ hx _ _ _ _ ↦ hx)

theorem edgeLoss : EdgeLoss := by
  intro V _ G A r pack a d hd nn large μ h
  obtain ⟨S,sub,ind,le⟩ := weightedGap G A r pack a d hd nn large μ h
  rw [h.deficit ind] at le
  exact ⟨S,sub,ind,by linarith⟩

end GroupOptimization.GeneralDeltaIP.Stable
