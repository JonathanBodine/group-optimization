import TrimodularIP.BitCode.Tree
import TrimodularIP.SearchCode.Face

/-!
# Correctness of a compatible face LP and objective comparison
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (A : Node)

def choices := A.I.flipped A.F

def compatible := A.I.X.Compatible A.I.J A.I.p A.I.coeff A.choices

theorem incompatible (h : ¬ A.compatible) : A.reply 0 Job.miss :=
  .inr ⟨rfl,fun _ hx hr ↦ h (A.I.onFace hx hr).1⟩

def comparison (x : Vec ℤ A.I.n) : Value :=
  if A.I.t ≤ A.I.w ⬝ᵥ x then .pair (.bit true) (.integerVector x) else Job.miss

theorem compare_correct {x : Vec ℤ A.I.n}
    (h : A.I.X.FaceAnswer A.I.w A.I.J A.choices (some (realVec x))) :
    A.reply 0 (A.comparison x) := by
  change A.I.X.Face A.I.J A.choices (realVec x) ∧ A.I.X.Vertex (realVec x) ∧ _ at h
  rw [comparison]
  split
  next he => exact .inl ⟨x,rfl,h.1.1,he⟩
  next he =>
    refine .inr ⟨rfl,fun y hy hr ↦ ?_⟩
    have hm := h.2.2 _ (A.I.onFace hy hr).2
    rw [← cast_dot_chart,← cast_dot_chart] at hm
    exact he (hy.2.trans (by exact_mod_cast hm))

def solve := FaceLP.solve A.I.X A.I.w A.I.J A.choices

def positive (v : Value) := ∃ (x : Vec ℤ A.I.n) (z : Fractions A.I.n)
    (y : Fractions (A.I.m + A.I.m)),
  v = .pair (.fractions z) (.fractions y) ∧ z.val = intVec ℚ x ∧
  A.reply 0 (A.comparison x)

theorem evaluate (hc : A.compatible) :
    ∃ b v, A.solve = .pair (.pair (.bit b) (.bit b)) v ∧
      (b = false → A.reply 0 Job.miss) ∧ (b = true → A.positive v) := by
  have hbit := A.I.pattern A.F
  rcases FaceLP.reply A.I.X A.I.w A.I.J A.choices A.I.full hbit with
    ⟨y,hy,hn⟩|⟨z,y,hz,ha,_⟩
  · exact ⟨false,_,hy,fun _ ↦ .inr ⟨rfl,fun x hx hr ↦ hn _ (A.I.onFace hx hr).2⟩,
      fun h ↦ by contradiction⟩
  have hfull := A.I.close_computed
  have hc' : A.I.X.Face A.I.J A.choices (liftQ z.val) ∧ A.I.X.Vertex (liftQ z.val) ∧ _ := ha
  obtain ⟨x,he⟩ := compatible_vertex A.I.minors hfull.prime hfull.independent
    hfull.dependence hbit hc hc'.1 hc'.2.1
  refine ⟨true,_,hz,fun h ↦ by contradiction,fun _ ↦ ⟨x,z,y,rfl,?_,?_⟩⟩
  · ext j
    have e := congrFun he j
    change (x j : ℝ) = (z.val j : ℝ) at e
    change _ = (x j : ℚ)
    exact_mod_cast e.symm
  · exact A.compare_correct (by rw [he]; exact ha)

end GroupOptimization.TrimodularIP.Nearby.Node
