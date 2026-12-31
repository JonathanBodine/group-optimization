import GeneralDeltaChallenges.PathCubeFaces
import GeneralDeltaIP.PathCubeFiber.Results

/-! # Determining both endpoints of a nonzero difference -/

namespace GroupOptimization.GeneralDeltaIP.PathCube

private theorem keep_one {r : ℕ} {x y : Bits r} {i : Fin r} (eq : x i = y i) :
    keep {i} x = keep {i} y := by
  funext j
  by_cases h : j = i <;> simp [keep,h,eq]

private theorem ordered {r : ℕ} {S : Finset (Fin r)} {X : Finset (Bits r)}
    (shape : Shape S X) {x y u v : Bits r} (hx : x ∈ X) (hy : y ∈ X)
    (hu : u ∈ X) (hv : v ∈ X) (eq : y - x = v - u)
    {i : Fin r} (ne : x i ≠ y i) (same : x i = u i) : x = u ∧ y = v := by
  have other : y i = v i := by
    simpa only [Pi.sub_apply,same,sub_left_inj] using congrFun eq i
  have xu : x = u := by
    funext j
    by_contra diff
    have js : j ∈ S := by
      by_contra out
      exact diff ((shape.bounds _ hx j out).trans (shape.bounds _ hu j out).symm)
    have off : j ∉ ({i} : Finset (Fin r)) :=
      fun h ↦ diff ((Finset.mem_singleton.mp h).symm ▸ same)
    have yv : y j ≠ v j := by
      intro e
      exact diff (by simpa only [Pi.sub_apply,e,sub_right_inj] using congrFun eq j)
    have clash := singleFiber shape {i} j js off x hx u hu y hy v hv
      diff (keep_one same) yv (keep_one other)
    exact ne (by simpa [keep] using congrFun clash i)
  exact ⟨xu,by simpa only [xu,sub_left_inj] using eq⟩

private theorem binary : ∀ a b c d : ZMod 2, a ≠ b → b - a = d - c → a = c ∨ a = d := by
  decide

theorem uniquePair : UniquePair := by
  intro r S X shape x hx y hy u hu v hv eq ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  rcases binary _ _ _ _ hi (show y i - x i = v i - u i from congrFun eq i) with h | h
  · exact Or.inl (ordered shape hx hy hu hv eq hi h)
  have rev : y - x = u - v := by
    rw [eq]
    funext j
    simp only [Pi.sub_apply,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
  exact Or.inr (ordered shape hx hy hv hu rev hi h)

end GroupOptimization.GeneralDeltaIP.PathCube
