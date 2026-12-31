import GeneralDeltaIP.Uniform.Basic
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase
import TrimodularIP.Program

/-! # Charging for the multiplication of both sides of the equations -/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data}

theorem tripleEquations_code (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (tripleEquations (J i)).input) := by
  have u := Run.oneQ E
  have three : SP E (fun _ ↦ .rat (↑(3 : ℤ))) :=
    ((u.addQ u).addQ u).congr fun _ ↦ by norm_num
  have mat : SP E (fun i ↦ .integerMatrix ((3 : ℤ) • (J i).sys.T)) := by
    refine arg.snd.fst.len.vec fun _ l hi ↦ ?_
    exact (three.pull l).timesHeights ((arg.snd.fst.pull l).get (i := fun k ↦ k.2) hi)
  exact arg.fst.both (mat.both ((three.timesHeights arg.snd.snd.fst).both arg.snd.snd.snd))

/-- Full row rank forces both equation arrays to be empty when there are
no columns. Otherwise a cost denominator provides the numerical unit. -/
theorem tripleEquations_act (arg : Act E (fun i ↦ (J i).input))
    (h : ∀ i, LinearIndependent ℚ (overQ (J i).sys.T).row) :
    Act E (fun i ↦ (tripleEquations (J i)).input) := by
  refine arg.snd.snd.snd.snd.snd.fst.len.byZero ?_ ?_
  · refine actCongr (actOn arg fun i ↦ (J i).n = 0) fun i ↦ ?_
    have hp := rank_le_card_width (overQ (J i.val).sys.T)
    rw [uniform_rank (h i.val),Fintype.card_fin,i.property] at hp
    have he (k : Fin (J i.val).p) : False := by have := k.isLt; omega
    have hm : (3 : ℤ) • (J i.val).sys.T = (J i.val).sys.T := by
      ext k
      exact (he k).elim
    have hb : (3 : ℤ) • (J i.val).sys.b = (J i.val).sys.b :=
      funext fun k ↦ (he k).elim
    simp only [Center.Data.input,tripleEquations,hm,hb]
  have a := actOn arg fun i ↦ (J i).n ≠ 0
  have seed := seedOfFractions a.snd.snd.snd.snd.snd (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact mapAct seed a fun _ hx ↦
    tripleEquations_code (J := fun i : {i // (J i).n ≠ 0} ↦ J i.val) hx

end GroupOptimization.GeneralDeltaIP.Pricing
