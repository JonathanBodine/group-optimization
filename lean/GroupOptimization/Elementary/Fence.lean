module

public import GroupOptimization.Elementary.Ramsey
import all GroupOptimization.Digraph.FenceClosure

/-!
# A common size for both fence closures

We specialize the final step of GroupOptimization.Digraph.FenceClosure at its actual
number of return paths. This parameter feeds the well-linked fence.
-/

namespace GroupOptimization.Elementary

@[expose] public def fence (k : ℕ) := 11*((k-1)*(2*k-1)+1) + (10*k+2) + 4

public theorem Small.fence {α : Type*} {s k : α → ℕ} (h : Small s k) :
    Small s (fun i ↦ fence (k i)) := by
  have r := ((h.sub (fun _ ↦ 1)).mul (((const 2).mul h).sub (fun _ ↦ 1))).add (.const 1)
  exact (((const 11).mul r).add (((const 10).mul h).add (.const 2))).add (.const 4)

end GroupOptimization.Elementary

namespace GroupOptimization.FenceClosure

open GroupOptimization.DirectedPaths GroupOptimization.Elementary

universe u

public theorem explicit :
  ∀ t : ℕ, 1 ≤ t → ∃ s : ℕ, s = fence t ∧ 2 ≤ s ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ (F : AlternatingFence D (2 * s) s) (W : Fin s → DirWalk D),
        ExteriorReturns F W → CongestionAtMost W 9 →
        HasButterflyMinor (F.withReturns W) (CylindricalGrid t)) ∧
      (∀ (r c : ℕ) (F : AlternatingFence D r c) (i₀ j₀ : ℕ) (U : Linkage D s),
        i₀ % 2 = 0 → 2 * s + 2 ≤ i₀ → i₀ + 2 * s + (2 * s + 2) ≤ r → j₀ + s ≤ c →
        U.starts ⊆ F.cols.ends → U.ends ⊆ F.cols.starts →
        (∀ x, U.UsesVertex x → x ∉ CroppedBox F s i₀ j₀) →
        HasButterflyMinor (F.withReturns fun i ↦ (U.paths i).toDirWalk) (CylindricalGrid t)) := by
  intro t ht
  refine ⟨fenceSize t, rfl, by dsimp [fenceSize,middleHeight]; omega, ?_⟩
  intro V _ _ D
  constructor
  · rintro F W ⟨he,ib,ia,hw⟩ cong
    exact close ht F 0 0 rfl (by omega) (by omega) W he ib ia cong (Or.inl hw)
  · intro r c F i₀ j₀ U par _hupper hlower hc bs ts clean
    apply close ht F i₀ j₀ par (by omega) hc (fun i ↦ (U.paths i).toDirWalk)
    · intro i
      exact ⟨bs (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        ts (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    · intro i j he
      change (U.paths i).start = (U.paths j).start at he
      exact unique_row U (start_mem _) (show (U.paths i).start ∈ _ by rw [he]; exact start_mem _)
    · intro i j he
      change (U.paths i).finish = (U.paths j).finish at he
      exact unique_row U (finish_mem _) (show (U.paths i).finish ∈ _ by rw [he]; exact finish_mem _)
    · intro v
      exact (onePath U id Function.injective_id v).trans (by decide)
    · exact Or.inr (fun i v hv ↦ clean v ⟨i,hv⟩)

end GroupOptimization.FenceClosure
