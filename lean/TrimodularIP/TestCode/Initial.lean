import TrimodularIP.TestCode.Fractional
import TrimodularIP.Algorithm.OuterProbe
import TrimodularIP.Reduction.Rank

/-!
# Input and initial LP of Lemma 3.5
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical



/-- A trial with no prior bound on its value. -/
structure Test where
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  T : ℕ
  lower : 2 ≤ T
  rank : (overQ X.Q).rank = n
  minors : RankMinors X.Q 3

namespace Test

variable (I : Test)

def data := I.X.encoded I.w
def src := Value.pair (Seed.seed true) (.pair I.data (.pair (.rat I.t) (token I.m I.T)))
def ok (v : Value) := ∃ b, v = .bit b ∧ I.X.TrialAnswer I.w I.t I.T b

theorem full : Full I.X.Q := Short.full_of_rank I.rank

theorem small (f : Fin I.n → Fin I.m) : |(I.X.Q.submatrix f id).det| ≤ 3 :=
  Short.minors_of_rank I.minors I.rank f

theorem face (z : Point I.n) (h : I.X.Feasible z) : I.X.Face ∅ 0 z := ⟨h,by simp⟩

def solve := FaceLP.solve I.X I.w ∅ 0

def reply (v : Value) :=
  ∃ (x : Fractions I.n) (y : Fractions (I.m + I.m)),
    v = .pair (.fractions x) (.fractions y) ∧
      I.X.FaceAnswer I.w ∅ 0 (some (liftQ x.val)) ∧
      SearchLP.Optimal (FaceLP.rows I.X) (FaceLP.rhs I.X ∅ 0) I.w x.val y.val

theorem solve_spec :
    ∃ b v, I.solve = .pair (.pair (.bit b) (.bit b)) v ∧
      (b = false → I.ok (.bit false)) ∧ (b = true → I.reply v) := by
  rcases FaceLP.reply I.X I.w ∅ 0 I.full (by simp [Pattern]) with
    ⟨y,e,h⟩ | ⟨x,y,e,h,g⟩
  · refine ⟨false,_,e,fun _ ↦ ⟨false,rfl,trial_no ?_⟩,by simp⟩
    rintro ⟨x,hx⟩
    exact h _ (I.face _ hx.1)
  exact ⟨true,_,e,by simp,fun _ ↦ ⟨x,y,rfl,h,g⟩⟩

theorem below (x : Fractions I.n) (h : I.X.FaceAnswer I.w ∅ 0 (some (liftQ x.val)))
    (hg : ¬0 ≤ gap I.w I.t (liftQ x.val)) : I.ok (.bit false) := by
  refine ⟨false,rfl,trial_no ?_⟩
  rintro ⟨y,hy⟩
  exact hg (sub_nonneg.mpr (hy.real.trans (h.2.2 _ (I.face _ hy.1))))

theorem accept (x : Fractions I.n) (h : I.X.Vertex (liftQ x.val))
    (hg : 0 ≤ gap I.w I.t (liftQ x.val)) (hi : IntegralPoint (liftQ x.val)) :
    I.ok (.bit true) := by
  obtain ⟨z,hz⟩ := hi
  have hh := sub_nonneg.mp hg
  rw [← hz,← cast_dot_chart] at hh
  exact ⟨true,rfl,trial_yes ⟨z,hz.symm ▸ h.1,by exact_mod_cast hh⟩⟩

end Test

end GroupOptimization.TrimodularIP.UnitBox
