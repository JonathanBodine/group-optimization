import GeneralDeltaChallenges.Wave

/-! # Interval containment and the colors of unmarked neighbors -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Wave

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g t : ℕ}
    {R : Roads G A a g} {C : Finset V} {x y z : V}

theorem marked_neighbor (sub : C ⊆ A) (nn : Nonneg G A a)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (mx : R.marked C t x) (neg : a x < 0) : R.marked C t y ∧ 0 ≤ a y := by
  obtain ⟨z, hz, h⟩ := mx
  have cost := nn hx hy edge
  have pos : 0 ≤ a y := by omega
  have left := R.step z (sub hz) x hx y hy edge
  have right := R.step z (sub hz) y hy x hx (G.sym edge)
  unfold length at left right
  refine ⟨⟨z, hz, ?_⟩, pos⟩
  simp only [stripe, abs_of_neg neg, abs_of_nonneg pos] at h ⊢
  omega

private theorem deep (nx : ¬ R.marked C t x) (hz : z ∈ R.balls C t x) :
    4 * (R.dist z x : ℤ) + 4 * |a x| ≤ (g : ℤ) + t := by
  obtain ⟨hc, close⟩ := mem_filter.mp hz
  have miss : ¬ stripe g (R.dist z x) (a x) t := fun h ↦ nx ⟨z, hc, h⟩
  have := abs_nonneg (a x)
  unfold stripe at miss
  omega

private theorem balls_sub (sub : C ⊆ A)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) :
    R.balls C t x ⊆ R.balls C t y := by
  intro z hz
  have hc := (mem_filter.mp hz).1
  have step := R.step z (sub hc) y hy x hx (G.sym edge)
  have left := deep nx hz
  have right : ¬ stripe g (R.dist z y) (a y) t := fun h ↦ ny ⟨z, hc, h⟩
  refine mem_filter.mpr ⟨hc, ?_⟩
  have := le_abs_self (a x)
  have := le_abs_self (a y)
  have := abs_nonneg (a x)
  have := abs_nonneg (a y)
  unfold length at step
  unfold stripe at right
  omega

theorem balls_eq (sub : C ⊆ A)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) :
    R.balls C t x = R.balls C t y :=
  Subset.antisymm (balls_sub sub hx hy edge nx ny) (balls_sub sub hy hx (G.sym edge) ny nx)

theorem color_ne (sub : C ⊆ A) (lt : t < g)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) (hz : z ∈ R.balls C t x) :
    R.color z x ≠ R.color z y := by
  have left := deep nx hz
  have right := deep ny (balls_sub sub hx hy edge nx ny hz)
  apply R.proper z (sub (mem_filter.mp hz).1) x hx y hy edge
  have := le_abs_self (a x)
  have := le_abs_self (a y)
  have := abs_nonneg (a x)
  have := abs_nonneg (a y)
  unfold length
  omega

end GroupOptimization.GeneralDeltaIP.Stable.Wave
