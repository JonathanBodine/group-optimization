import GeneralDeltaChallenges.RailPlanEqual

/-! # Tying the chosen marks and orienting the second track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

private theorem covers {v : Bits Arm} {a : Fin 3} (h : derivativeAt v a ≠ 0)
    (x : ZMod 2) : ∃ b, v (a,b) = x := by
  have exhaustive : ∀ a b c : ZMod 2, a + b ≠ 0 → a = c ∨ b = c := by decide
  rcases exhaustive _ _ x h with hit | hit
  · exact ⟨false,hit⟩
  · exact ⟨true,hit⟩

theorem equalOf (target : Target) (pin : Ties) : Equal := by
  intro n k T a eq close q D L g pos hd hl
  obtain ⟨t,ord,same,reads⟩ := target q D L g pos hd hl
  choose u hu using fun i ↦ covers (hd (q.pins i)) 1
  choose v hv using fun i ↦ covers (hd (q.pins i)) (1 + L (q.pins i, u i))
  refine ⟨chain k q.small q.pins u v t, ?_,ord,
    pin q.small D L hl q.pins u v t (fun i ↦ ⟨hu i,hv i⟩) reads⟩
  constructor
  · exact fun i ↦ eq.trans (close (t i).2.1 (t i).2.2) (same i)
  · exact fun i ↦ eq.trans (close _ (u i)) (eq.symm (close _ (v i)))
  · exact fun i h ↦ q.other i (eq.trans (eq.symm (close _ (u i))) h)
  · exact fun i j d h ↦ q.split i j d
      (eq.trans (eq.symm (close _ (u i))) (eq.trans h (close _ (u j))))
  · intro i h
    have e : i.val = i.val + 1 := congrArg Fin.val h
    omega

private theorem diff_eq (f g : Bits Arm) (a : Fin 3) :
    derivativeAt (f-g) a = derivativeAt f a - derivativeAt g a := by
  simp [derivativeAt]
  abel

theorem bottomOf (pick : SettingExists) (steady : Equal) (flip : Unequal) : Bottom := by
  intro T D H L eq close diag
  by_cases same : ∀ b, derivativeAt (L - H) b = 0
  · obtain ⟨a,k,⟨q⟩⟩ := pick T eq
    refine ⟨a,k,?_⟩
    intro rev n g d pos
    refine steady eq close q d (L-H) g pos (fun b ↦ ?_) same
    rw [show d = D - (if rev then L else H) from rfl, diff_eq,sub_ne_zero]
    have e : derivativeAt L b = derivativeAt H b := sub_eq_zero.mp
      ((diff_eq _ _ b).symm.trans (same b))
    cases rev <;> simpa [e] using diag b
  push Not at same
  obtain ⟨a,change⟩ := same
  refine ⟨a,0,?_⟩
  intro rev n g d pos
  exact flip T a d _ g pos (close a) change

end GroupOptimization.GeneralDeltaIP.RailPlan
