import GeneralDeltaIP.Paper6.PotentialInterval
import GeneralDeltaIP.Paper6.PotentialPublic

/-! # Extending the encoded source inequalities and objective -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WalkLP

namespace Component

variable {Ω : Type} {E : Env Ω} {t K : Ω → ℕ} {J : Ω → Component}
  {a b : ∀ i, Literal (Fin ((J i).n + t i))}

theorem cutCode (size : SP E (fun i ↦ .idx ((J i).n+t i)))
    (key : SP E (fun i ↦ (states ((J i).n+t i)).key (a i)))
    (h : ∀ i, (a i).1.val < (J i).n) :
    SP E (fun i ↦ (states (J i).n).key ((J i).cut (t i) (a i) (h i))) := by
  obtain ⟨j,b⟩ := nodeParts size key
  exact (Run.const E 2).packIndex (i := fun i ↦ ((J i).cut (t i) (a i) (h i)).1) j b

theorem unaryCode (arg : SP E (fun i ↦ (J i).data)) (cap : SP E (fun i ↦ .rat (K i)))
    (size : SP E (fun i ↦ .idx ((J i).n+t i)))
    (key : SP E (fun i ↦ (states ((J i).n+t i)).key (a i))) :
    SP E (fun i ↦ .rat (((J i).publicRows (t i) (K i)).unary (a i))) := by
  let p := fun i ↦ (a i).1.val < (J i).n
  refine ((nodeParts size key).1.lt arg.snd.fst.len).branch ?_ ?_
  · let l := E.on_lift p
    let c := fun i : Subtype p ↦ (J i.1).cut (t i.1) (a i.1) i.2
    have k := cutCode (E := E.on p) (J := fun i ↦ J i.1) (t := fun i ↦ t i.1) (size.pull l) (key.pull l) (fun i ↦ i.2)
    refine ((arg.fst.snd.fst.pull l).get
      (i := fun i ↦ (states (J i.1).n).e.symm (c i)) k).congr fun i ↦ ?_
    change Value.rat ((J i.1).C.upper ((states (J i.1).n).e ((states (J i.1).n).e.symm (c i)))) = _
    rw [Equiv.apply_symm_apply,publicRows]
    simp only [dite_eq_left (show (a i.1).1.val < (J i.1).n from i.2)]
    rfl
  exact ((capZ cap).pull (E.on_lift (fun i ↦ ¬ p i))).congr fun i ↦ by
    have e : ¬ (a i.1).1.val < (J i.1).n := i.2
    simp [publicRows,e]

theorem pairCode (arg : SP E (fun i ↦ (J i).data)) (cap : SP E (fun i ↦ .rat (K i)))
    (size : SP E (fun i ↦ .idx ((J i).n+t i)))
    (key : SP E (fun i ↦ (states ((J i).n+t i)).key (a i)))
    (key' : SP E (fun i ↦ (states ((J i).n+t i)).key (b i))) :
    SP E (fun i ↦ .rat (((J i).publicRows (t i) (K i)).pair (a i) (b i))) := by
  let p := fun i ↦ (a i).1.val < (J i).n ∧ (b i).1.val < (J i).n
  have n := arg.snd.fst.len
  refine (((nodeParts size key).1.lt n).conj ((nodeParts size key').1.lt n)).branch ?_ ?_
  · let l := E.on_lift p
    let c := fun i : Subtype p ↦ (J i.1).cut (t i.1) (a i.1) i.2.1
    let d := fun i : Subtype p ↦ (J i.1).cut (t i.1) (b i.1) i.2.2
    have k := cutCode (E := E.on p) (J := fun i ↦ J i.1) (t := fun i ↦ t i.1) (size.pull l) (key.pull l) (fun i ↦ i.2.1)
    have z := cutCode (E := E.on p) (J := fun i ↦ J i.1) (t := fun i ↦ t i.1) (size.pull l) (key'.pull l) (fun i ↦ i.2.2)
    have u := (arg.fst.snd.snd.pull l).get (i := fun i ↦ (states (J i.1).n).e.symm (c i)) k
    have val : SP (E.on p) (fun i ↦ .rat ((J i.1).C.bound (c i) (d i))) := by
      refine (u.get (i := fun i ↦ (states (J i.1).n).e.symm (d i)) z).congr fun i ↦ ?_
      change Value.rat ((J i.1).C.bound ((states (J i.1).n).e ((states (J i.1).n).e.symm (c i)))
        ((states (J i.1).n).e ((states (J i.1).n).e.symm (d i)))) = _
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    have flag := (val.ltQ (twice (arg.fst.fst.pull l))).iff fun _ ↦ Int.cast_lt
    refine (branchZ flag val ((twice cap).pull l)).congr fun i ↦ ?_
    have e : (a i.1).1.val < (J i.1).n ∧ (b i.1).1.val < (J i.1).n := i.2
    simp only [publicRows,dite_eq_left e]
    rfl
  exact ((twice cap).pull (E.on_lift (fun i ↦ ¬ p i))).congr fun i ↦ by
    have e : ¬ ((a i.1).1.val < (J i.1).n ∧ (b i.1).1.val < (J i.1).n) := i.2
    simp [publicRows,e]

theorem publicCode (arg : SP E (fun i ↦ (J i).data)) (cap : SP E (fun i ↦ .rat (K i)))
    (size : SP E (fun i ↦ .idx ((J i).n+t i))) :
    SP E (fun i ↦ ((J i).publicRows (t i) (K i)).input) := by
  have count := statesCount size
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · refine count.vector fun D l j ↦ ?_
    have i := atKey (E := D) (fun i ↦ states ((J i.1).n + t i.1)) j
    exact unaryCode (arg.pull l) (cap.pull l) (size.pull l) i
  · refine count.vec fun D l j ↦ (count.pull l).vec fun F r k ↦ ?_
    have i := atKey (E := D) (fun i ↦ states ((J i.1).n + t i.1)) j
    have z := atKey (E := F) (fun i ↦ states ((J i.1.1).n + t i.1.1)) k
    exact pairCode (arg.pull (r.trans l)) (cap.pull (r.trans l)) (size.pull (r.trans l)) (i.pull r) z
  refine size.vector fun D l j ↦ ?_
  let p := fun i : Steps (fun i ↦ (J i).n+t i) ↦ i.2.val < (J i.1).n
  refine (j.lt (arg.snd.fst.len.pull l)).branch ?_ ?_
  · let b := D.on_lift p
    let k := fun i : Subtype p ↦ (⟨i.1.2.val,i.2⟩ : Fin (J i.1.1).n)
    refine ((arg.snd.fst.pull (b.trans l)).get (i := k) (j.pull b)).congr fun i ↦ ?_
    change Value.rat ((J i.1.1).w (k i)) = Value.rat (Fin.append (J i.1.1).w (0 : Fin (t i.1.1) → ℤ) i.1.2 : ℤ)
    exact congrArg (fun x : ℤ ↦ Value.rat x) (Fin.append_left _ _ (k i)).symm
  refine (zeroZ _).congr fun i ↦ ?_
  let v : Fin (t i.1.1) := ⟨i.1.2.val-(J i.1.1).n,by
    have h : ¬ i.1.2.val < (J i.1.1).n := i.2
    omega⟩
  have e : i.1.2 = v.natAdd (J i.1.1).n := by
    have h : ¬ i.1.2.val < (J i.1.1).n := i.2
    ext
    simp [v]
    omega
  simp [publicRows,e]

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
