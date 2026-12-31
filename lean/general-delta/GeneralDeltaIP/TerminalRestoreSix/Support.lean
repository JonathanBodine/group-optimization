import GeneralDeltaChallenges.TerminalFiveTraces
import GeneralDeltaIP.TerminalMatchingPlane.Four
import GeneralDeltaIP.TerminalMoves.Results
import GeneralDeltaIP.TerminalFive.Results

/-! # The four ends of a missing boundary edge

If the omitted word is not simple, each decomposition into two visible
edges must have disjoint ends. The visible edges in these decompositions
span the boundary, so the same four ends support every boundary word.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Restoring

open Relations Function

private theorem ends {M : Type} [Fintype M] {x y : Bits M}
    (sx : Simple x) (sy : Simple y) (bad : ¬ Simple (x+y)) :
    wt (x+y) = 4 ∧ support x ⊆ support (x+y) := by
  have dis : Disjoint (support x) (support y) := by
    apply Set.disjoint_left.mpr
    intro i hx hy
    obtain ⟨a,ha⟩ := Star.end_at sx hx
    obtain ⟨b,hb⟩ := Star.end_at sy hy
    exact bad (.inr ⟨a,b,by rw [ha,hb,show pair b i = pair i b from add_comm ..,pair_chain]⟩)
  have union : support (x+y) = support x ∪ support y := by
    ext i
    by_cases zero : x i = 0
    · simp [mem_support,zero]
    have off : y i = 0 := not_ne_iff.mp (Set.disjoint_left.mp dis
      (show i ∈ support x from zero))
    simp [mem_support,off]
  have nx : x ≠ 0 := by rintro rfl; exact bad (by rwa [zero_add])
  have ny : y ≠ 0 := by rintro rfl; exact bad (by rwa [add_zero])
  rw [wt,union,Set.ncard_union_eq dis]
  exact ⟨congrArg₂ (· + ·) (sx.two nx) (sy.two ny),Set.subset_union_left⟩

theorem support_bound {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {V : Type} [Fintype V] {B : Submodule (ZMod 2) K} {w d : K}
    {h : K →ₗ[ZMod 2] Bits V}
    (span : lin {x ∈ five B w d | x+d ∈ five B w d} = B)
    (hd : d ∈ B) (simple : ∀ x ∈ five B w d, Simple (h x)) (bad : ¬ Simple (h d)) :
    wt (h d) = 4 ∧ ∀ x ∈ B, support (h x) ⊆ support (h d) := by
  let F := {x ∈ five B w d | x+d ∈ five B w d}
  have eq : lin F = B := span
  have bound (x) (hx : x ∈ F) : wt (h d) = 4 ∧ support (h x) ⊆ support (h d) := by
    have sum : h x + h (x+d) = h d := by rw [← map_add,← add_assoc,twice,zero_add]
    exact sum ▸ ends (simple x hx.1) (simple _ hx.2) (sum.symm ▸ bad)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show h d ≠ 0 from fun z ↦ bad (.inl z))
  obtain ⟨r,hr,_⟩ := support_lin (f := h) (eq.ge hd) (show i ∈ support (h d) from hi)
  refine ⟨(bound r hr).1,?_⟩
  intro x hx i hit
  obtain ⟨a,ha,mem⟩ := support_lin (f := h) (eq.ge hx) hit
  exact (bound a ha).2 mem

end GroupOptimization.GeneralDeltaIP.Terminal.Restoring
