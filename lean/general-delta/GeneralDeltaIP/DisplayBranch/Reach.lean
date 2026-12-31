import GeneralDeltaChallenges.DisplayBranch

/-! # A branch is a component after cutting its edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable

variable {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b}

theorem reachBranch : ReachBranch := by
  intro b k T j
  have sound (u) (h : CanReach (arcs T j) (T.child j) u) : u ∈ T.branch j := by
    induction h with
    | refl => exact T.inside j
    | @tail x y _ step prev =>
      obtain ⟨l,ne,left|right⟩ := (mem_filter.mp step).2
      · change T.parent l = x ∧ T.child l = y at left
        rw [← left.2]
        exact (T.cut j l ne.symm).mp (left.1.symm ▸ prev)
      change T.child l = x ∧ T.parent l = y at right
      rw [← right.2]
      exact (T.cut j l ne.symm).mpr (right.1.symm ▸ prev)
  apply T.connected
  · exact iff_of_false (T.start j) (mt (sound _) (T.start j))
  intro l
  by_cases he : l = j
  · subst l
    exact iff_of_true (iff_of_false (T.outside j) (mt (sound _) (T.outside j)))
      (iff_of_true (T.inside j) .refl)
  have transport : CanReach (arcs T j) (T.child j) (T.parent l) ↔
      CanReach (arcs T j) (T.child j) (T.child l) :=
    ⟨fun h ↦ .tail h (mem_filter.mpr ⟨mem_univ _,l,he,.inl ⟨rfl,rfl⟩⟩),
      fun h ↦ .tail h (mem_filter.mpr ⟨mem_univ _,l,he,.inr ⟨rfl,rfl⟩⟩)⟩
  rw [T.cut j l (Ne.symm he),transport]

end GroupOptimization.GeneralDeltaIP.DisplayTree
