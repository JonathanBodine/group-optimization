import GeneralDeltaIP.Paper6.ArityFlood

/-! # A constant-size list of prescribed labels for each search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {r n : ℕ} {U : Rows E} {K D : Set E} {p q : E → E}
  {C : Chart F r n} {e : E ≃ Fin n} {b : Bool}

def limit (b : Bool) := if b then 2 else 1

structure Move (U : Rows E) (K : Set E) (b : Bool) (q p : E → E)
    (D : Set E) (x : E) : Prop where
  hit : x ∈ D
  other : ∃ y ∈ D, p x ≠ p y
  whole : Whole p D
  thin : cutOrder U D ≤ limit b
  lower : b = false → One K D
  upper : b = true → Disjoint K D ∧ Triple q D

abbrev Job (E : Type) (n : ℕ) := (E × E × E × E) × Query n

namespace Job

variable (j : Job E n)

def allowed (b : Bool) (q p : E → E) :=
  p j.1.1 ≠ p j.1.2.1 ∧
    (b = true → q j.1.1 ≠ q j.1.2.1 ∧ q j.1.1 ≠ q j.1.2.2.1 ∧ q j.1.2.1 ≠ q j.1.2.2.1)

def left := ({j.1.1,j.1.2.1,j.1.2.2.1} : Set E)

def right (K : Set E) (b : Bool) := if b then K else K \ {j.1.2.2.2}

def accepts (e : E ≃ Fin n) (K : Set E) (b : Bool) (q p : E → E) : Bool :=
  decide (j.allowed b q p) && Flood.accepts j.2 (e '' j.left).toFinset
    (e '' j.right K b).toFinset

def result (e : E ≃ Fin n) :=
  e ⁻¹' (↑(Flood.step j.2 (e '' j.left).toFinset n) : Set (Fin n))

theorem hit : j.accepts e K b q p = true ↔
    j.allowed b q p ∧ j.2.accepts (e '' j.left) (e '' j.right K b) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, Flood.check, Set.coe_toFinset]

theorem value : j.result e = e ⁻¹' j.2.reached (e '' j.left) := by
  rw [result, Flood.reach, Set.coe_toFinset]

theorem valid [Fintype E] (std : Standard C) (made : j.2 ∈ (reduce C (family e p) (limit b)).val)
    (ok : j.accepts e K b q p = true) :
    Move (host C e) K b q p (j.result e) j.1.1 := by
  obtain ⟨⟨pair,tr⟩,ok⟩ := j.hit.mp ok
  obtain ⟨a,d,w,small⟩ := tests_ok (sound std made ok)
  rw [j.value]
  have x := a (show j.1.1 ∈ j.left by simp [left])
  have y := a (show j.1.2.1 ∈ j.left by simp [left])
  have z := a (show j.1.2.2.1 ∈ j.left by simp [left])
  refine ⟨x,⟨_,y,pair⟩,w,small,?_,?_⟩
  · intro h i hi k hk
    have eq : ∀ u, u ∈ K ∩ (e ⁻¹' j.2.reached (e '' j.left)) → u = j.1.2.2.2 := by
      intro u hu
      by_contra ne
      exact d (show u ∈ j.right K b by simpa [right,h,ne] using hu.1) hu.2
    exact (eq i hi).trans (eq k hk).symm
  intro h
  refine ⟨Set.disjoint_left.mpr fun i hi ↦ d ?_,_,x,_,y,_,z,tr h⟩
  simpa [right,h] using hi

end Job

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
