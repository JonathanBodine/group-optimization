import GeneralDeltaChallenges.AstraPlanarNetworks
import GeneralDeltaIP.Paper6.PlanarSolve

/-! # Flattening the zero-tension top and right rails -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
variable (D : Data)

def shrink : Vertex D → D.Corner
  | .inl (r,a) => .inl (D.cell r a)
  | .inr i => .inr i

def pick : D.Corner → Vertex D
  | .inl none => .inl (Fin.last _,Fin.last _)
  | .inl (some (r,a)) => .inl (r.castSucc,a.castSucc)
  | .inr i => .inr i

theorem shrink_pick (v) : shrink D (pick D v) = v := by
  rcases v with (_|⟨r,a⟩) | i <;> simp [pick,shrink,Data.cell]

theorem shrink_first (j) : shrink D (.inl (first D j)) = .inl none := by
  cases j <;> simp [shrink,first,Data.cell]

theorem shrink_last (j) : shrink D (.inl (last D j)) = .inl none := by
  cases j <;> simp [shrink,last,Data.cell]

theorem shrink_anchor (i) : shrink D (.inl (anchor D i)) = .inl (D.anchor i) := by
  simp only [shrink,anchor,Data.anchor,Data.rim]
  by_cases h : D.cut i - D.p ≤ D.m
  · rw [min_eq_left h]
  · rw [min_eq_right (not_le.mp h).le]
    simp [Data.cell,show ¬ D.cut i - D.p < D.m by omega]

theorem shrink_head (j : D.Edge) :
    shrink D ((corners D).h (.inl j)) = D.tension.t j := by
  rcases j with j|i
  · simp [corners,start,shrink,Data.tension,Data.start,Data.cell]
  · exact shrink_anchor D i

theorem shrink_tail (j : D.Edge) :
    shrink D ((corners D).t (.inl j)) = D.tension.h j := by
  rcases j with j|i
  · simp only [corners,Sum.elim_inl,Data.tension,Function.comp_apply,stop,Data.stop]
    generalize D.index.symm j = e
    rcases e with ⟨r,a,k⟩
    fin_cases k <;> simp [shrink]
  · rfl

theorem rails (y : Vertex D → ℤ) (h : ∀ j, (corners D).gradient y (.inr j) = 0)
    (v : Vertex D) : y (pick D (shrink D v)) = y v := by
  have top (a : Fin (D.m+1)) : y (.inl (Fin.last _,a)) = y (.inl (Fin.last _,0)) := by
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih => exact (sub_eq_zero.mp (h (.inl a))).trans ih
  have right (r : Fin (D.p+1)) : y (.inl (r,Fin.last _)) = y (.inl (0,Fin.last _)) := by
    induction r using Fin.induction with
    | zero => rfl
    | succ r ih => exact (sub_eq_zero.mp (h (.inr r))).trans ih
  rcases v with ⟨r,a⟩ | i
  · simp only [shrink,Data.cell]
    split_ifs with hr
    · rfl
    change y (.inl (Fin.last _,Fin.last _)) = _
    rcases not_and_or.mp hr with z | z
    · have e : r = Fin.last _ := Fin.ext (by simp; omega)
      rw [e]
      exact (top _).trans (top _).symm
    · have e : a = Fin.last _ := Fin.ext (by simp; omega)
      rw [e]
      exact (right _).trans (right _).symm
  · rfl

theorem swap_image (y : D.Corner → ℤ) (j) :
    (corners D).gradient (fun v ↦ -y (shrink D v)) (.inl j) = D.tension.gradient y j := by
  simp [Paper.S6.Planar.Graph.gradient,shrink_head,shrink_tail]
  ring

theorem swap_rails (y : D.Corner → ℤ) (j) :
    (corners D).gradient (fun v ↦ -y (shrink D v)) (.inr j) = 0 := by
  change -y (shrink D (.inl (last D j))) - -y (shrink D (.inl (first D j))) = 0
  rw [shrink_first,shrink_last,sub_self]

theorem restored_connected : (corners D).connected := by
  intro y h u v
  have g := rails D y (fun j ↦ congrFun h (.inr j))
  let a := fun w ↦ -y (pick D w)
  have ha : D.tension.gradient a = 0 := by
    funext j
    rw [← swap_image]
    simp only [a,neg_neg,g,h,Pi.zero_apply]
  have eq := D.tension_connected a ha (shrink D u) (shrink D v)
  simpa [a,g] using eq

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
