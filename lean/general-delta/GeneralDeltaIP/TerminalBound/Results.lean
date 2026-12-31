import GeneralDeltaChallenges.TerminalLayout

/-! # Every pair on the supplied list is already a physical edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open Stable.Box (act)
open Stable.Clause (Literal)

variable {n t q f : ℕ}

private theorem flag (x : ℤ) (h : |x| = 1) : ∃ a : Bool, x = sgn a := by
  have := abs_eq_abs.mp (show |x| = |(1 : ℤ)| by simpa using h)
  exact this.elim (fun e ↦ ⟨true,e⟩) (fun e ↦ ⟨false,e⟩)

private theorem ban {A : Matrix (Fin (n*3)) (Fin t) ℤ}
    {i : Fin n} {v w : Fin t} (diff : v ≠ w)
    {a b : Bool} (left : orientation (rows A i) v = sgn a)
    (right : orientation (rows A i) w = sgn b)
    (hit : ∃ j, rows A i j = delta (orientation (rows A i)) v w ∨
      rows A i j = -delta (orientation (rows A i)) v w) :
    (Gain.Reading.physical A).ban (v,a) (w,!b) := by
  have split : delta (orientation (rows A i)) v w =
      unit (v,a) + unit (w,!b) := by
    funext j
    rw [delta,left,right]
    cases a <;> cases b <;> simp [unit,act,sgn,sub_eq_add_neg] <;> split_ifs <;> norm_num
  obtain ⟨j,h|h⟩ := hit
  · exact ⟨diff,((Shore.ports n).symm (.inl (i,j)),true),h.trans split⟩
  refine ⟨diff,((Shore.ports n).symm (.inl (i,j)),false),?_⟩
  change -rows A i j = _
  rw [h,neg_neg,split]

theorem pairBoundOf (choice : Assign) (full : Complete) : PairBound := by
  intro n t q A packing ok m sets dis bad
  refine packing sets dis fun k good ↦ bad k ?_
  obtain ⟨c,valid⟩ := good
  refine ⟨fun j ↦ sgn (c j),fun j ↦ (by decide : ∀ b, |sgn b| = 1) (c j),?_⟩
  intro i v hv w hw av aw
  by_cases same : v = w
  · rw [same]
  have sign := (choice (ok i)).2.1
  obtain ⟨a,ha⟩ := flag _ (sign v)
  obtain ⟨b,hb⟩ := flag _ (sign w)
  have ne : (c v == a) ≠ (c w == !b) :=
    valid _ _ hv hw (ban same ha hb (full (ok i) v av w aw same))
  rw [ha,hb]
  exact (by decide : ∀ x y i j : Bool, (x == i) ≠ (y == !j) →
    sgn x * sgn i = sgn y * sgn j) _ _ _ _ ne

end GroupOptimization.GeneralDeltaIP.Terminals
