import GeneralDeltaChallenges.AstraPlanarCorners

/-! # Integration and uniqueness of corner coordinates (G.3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical

namespace Corners

variable {p m : ℕ}

variable {H : Field} {x : Arc p m → ℝ}

lemma outside_arc (x : Arc p m → ℝ) (r a : ℕ) (k : Fin 3) (h : p ≤ r ∨ m ≤ a) :
    atArc x r a k = 0 := by
  unfold atArc
  split_ifs <;> first | rfl | omega

lemma at_cell (h : Boundary p m H) (r a : ℕ) :
    atArc (arcs H : Arc p m → ℝ) r a 0 = H r a - H (r+1) a ∧
    atArc (arcs H : Arc p m → ℝ) r a 1 = H r a - H r (a+1) ∧
    atArc (arcs H : Arc p m → ℝ) r a 2 = H r a - H (r+1) (a+1) := by
  by_cases e : p ≤ r ∨ m ≤ a
  · simp [outside_arc _ r a _ e,h r a e,h (r+1) a (by omega),h r (a+1) (by omega),
      h (r+1) (a+1) (by omega)]
  simp [atArc,arcs,show r < p by omega,show a < m by omega]

lemma balanced (h : Boundary p m H) : Circulation (arcs H : Arc p m → ℝ) := by
  intro r a
  rw [(at_cell h r a).1,(at_cell h r a).2.1,(at_cell h r a).2.2,
    (at_cell h (r+1) a).2.1,(at_cell h r (a+1)).1]
  constructor <;> ring

def primitive (x : Arc p m → ℝ) (r a : ℕ) :=
  (∑ i ∈ range p, atArc x i a 0) - ∑ i ∈ range r, atArc x i a 0

lemma horizontal (x : Arc p m → ℝ) (r a) :
    atArc x r a 0 = primitive x r a - primitive x (r+1) a := by
  simp [primitive,sum_range_succ]

lemma primitive_boundary (x : Arc p m → ℝ) : Boundary p m (primitive x) := by
  rintro r a (h|h)
  · induction r,h using Nat.le_induction with
    | base => simp [primitive]
    | succ r hr ih =>
      have e := horizontal x r a
      rw [outside_arc _ _ _ _ (.inl hr),ih] at e
      linarith
  simp [primitive,outside_arc x _ _ _ (.inr h)]

lemma recover (c : Circulation x) : arcs (primitive x) = x := by
  let H := primitive x
  have h := primitive_boundary x
  have hor := horizontal x
  have south (r a) : atArc x r a 1 = H r a - H r (a+1) := by
    let D := fun r ↦ H r a - H r (a+1) - atArc x r a 1
    have same (r) : D r = D 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        obtain ⟨u,v⟩ := c r a
        rw [hor] at u v
        rw [← ih]
        unfold D H
        linarith
    have e := (same r).trans (same p).symm
    unfold D H at e
    rw [outside_arc x p a 1 (.inl le_rfl),h _ _ (.inl le_rfl),h _ _ (.inl le_rfl)] at e
    unfold H
    linarith
  funext e
  rcases e with ⟨r,a,k⟩
  have inside : atArc x r a 2 = H r a - H (r.val+1) (a.val+1) := by
    rw [← (c r a).1,hor,south]
    unfold H
    ring
  have b := hor r a
  have d := south r a
  simp only [H,atArc,dite_eq_left r.isLt,dite_eq_left a.isLt] at inside b d
  fin_cases k <;> simp [arcs,b,d,inside]

lemma unique (h : Boundary p m H) : H = primitive (arcs H : Arc p m → ℝ) := by
  have sum (r a) : (∑ i ∈ range r, atArc (arcs H : Arc p m → ℝ) i a 0) =
      H 0 a - H r a := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ,ih,(at_cell h r a).1]; ring
  funext r a
  rw [primitive,sum,sum,h p a (.inl le_rfl)]
  ring

theorem heights : Heights := by
  intro p m
  refine ⟨fun _ h ↦ balanced h,fun x c ↦ ⟨primitive x,⟨primitive_boundary x,recover c⟩,?_⟩,?_⟩
  · rintro H ⟨h,rfl⟩
    exact unique h
  intro H h
  constructor
  · intro all
    have ints (r a) : ∃ z : ℤ, atArc (arcs H : Arc p m → ℝ) r a 0 = z := by
      unfold atArc
      split_ifs
      · exact all _
      all_goals exact ⟨0,by simp⟩
    choose z eq using ints
    intro r a
    refine ⟨(∑ i ∈ range p, z i a) - ∑ i ∈ range r, z i a,?_⟩
    rw [unique h]
    simp only [primitive,eq,Int.cast_sub,Int.cast_sum]
  intro all e
  choose z eq using all
  rcases e with ⟨r,a,i⟩
  fin_cases i <;> simp [arcs,eq,← Int.cast_sub]

end Corners

end GroupOptimization.GeneralDeltaIP.Astra.Planar
