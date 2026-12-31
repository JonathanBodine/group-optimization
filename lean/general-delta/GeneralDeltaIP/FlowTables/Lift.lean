import GeneralDeltaIP.FlowTables.Project

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


variable {t : ℕ} (P : Path t)

def raised : Option (Stable.Clause.Literal (Fin t)) → Stable.Clause.Literal (Fin (t+1))
  | none => (0,true)
  | some (v,a) => (v.succ,a)

def path : Path (t+1) := fun i ↦ if live P i then some (raised (P i)) else none

theorem pin_inj : Function.Injective (Terminals.pin (t := t)) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) h
  · rfl
  · have := congrFun h j
    cases b <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act] at this
  · have := congrFun h i
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act] at this
  have e := congrFun h i
  by_cases eq : i = j
  · subst j
    cases a <;> cases b <;> simp_all [Terminals.pin,Gain.Reading.unit,Stable.Box.act]
  cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act,eq] at e

theorem atGround (i) : Terminals.pin (path P i) 0 = if live P i ∧ P i = none then 1 else 0 := by
  by_cases h : live P i
  · cases e : P i with
    | none => simp_all [path,Terminals.pin,raised,Gain.Reading.unit,Stable.Box.act]
    | some x => rcases x with ⟨j,b⟩; simp [path,h,e,Terminals.pin,raised,Gain.Reading.unit,Ne.symm (Fin.succ_ne_zero j)]
  simp [path,h,Terminals.pin]

theorem atReal (i) (v : Fin t) :
    Terminals.pin (path P i) v.succ = if live P i then Terminals.pin (P i) v else 0 := by
  by_cases h : live P i
  · simp only [path,ite_eq_left h]
    cases P i with
    | none => simp [Terminals.pin,raised,Gain.Reading.unit]
    | some x => rcases x with ⟨j,b⟩; simp [Terminals.pin,raised,Gain.Reading.unit]
  simp [path,h,Terminals.pin]

theorem realEmit (x : Triple) (v : Fin t) :
    Tables.emit (path P) (fuse P x) v.succ = Tables.emit P x v := by
  have e := sum_fuse P x (fun i ↦ Terminals.pin (P i) v) (fun i j h ↦ by rw [h.2])
  simp only [Tables.emit,Finset.sum_apply,Pi.smul_apply,atReal]
  rw [← e]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : live P i
  · rw [ite_eq_left h]
  simp [fuse_apply,bin,h]

theorem missing {i} (e : path P i = none) (x : Triple) : fuse P x i = 0 := by
  have h : ¬ live P i := by simp [path] at e; exact e
  simp [fuse_apply,bin,h]

theorem separate {B : Trio t} (ok : Placed B P) (i j v a b)
    (x : path P i = some (v,a)) (y : path P j = some (v,b)) : i = j := by
  simp [path] at x y
  have eq : P i = P j := by
    have hv : (raised (P i)).1 = (raised (P j)).1 := congrArg Prod.fst (x.2.trans
      (show (v,a) = (v,a) from rfl)) |>.trans (congrArg Prod.fst y.2).symm
    cases e : P i with
    | none => cases f : P j <;> simp [e,f,raised] at hv ⊢; exact Fin.succ_ne_zero _ hv.symm
    | some u =>
      rcases u with ⟨w,c⟩
      cases f : P j with
      | none => simp [e,f,raised] at hv
      | some z =>
        rcases z with ⟨l,d⟩
        simp [e,f,raised] at hv
        subst l
        rw [ok.same e f]
  exact le_antisymm (x.1 _ eq.symm) (y.1 _ eq)


end Wire
end GroupOptimization.GeneralDeltaIP.Flow
