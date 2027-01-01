import GeneralDeltaIP.Paper6.BalanceBidsCode
import GeneralDeltaIP.Paper6.AssemblyRun

/-! # Strong table optimization under the componentwise packing promise -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical



open Certificates TrimodularIP.Program TrimodularIP.Margin
open private tabulate from GeneralDeltaIP.Paper6.AssemblyRun

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}


    {p g : ℕ}

theorem sizeCode (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ .idx (J i).size) := by
  have a := arg.snd.snd.snd.fst
  exact (((arg.snd.snd.snd.snd.len.add a.len).add arg.snd.fst.fst.len).add
    (a.len.sumIdx (x := fun i j ↦ ((J i).T j).size)
      (fun _ l j ↦ ((a.pull l).get (i := fun u ↦ u.2) j).len)))

theorem time (arg : Act E (fun i ↦ (J i).input)) : Time E.N (fun i ↦ (J i).size) :=
  indexBound (mapAct arg.fst arg (fun _ u ↦ sizeCode (J := J) u))

def Task.row (K : Task) (b : K.Piece) (v : Value) : Prop :=
  ∃ y, v = .vec K.L.m y ∧ ∀ t, (K.part b t).reply (y t)

theorem rowRun {b : ∀ i, (J i).Piece}
    (ok : ∀ i, (J i).Suitable p g)
    (arg : Act E (fun i ↦ (J i).input)) (w : Act E (fun i ↦ .idx (b i).val)) :
    Computes E (fun i ↦ (J i).row (b i)) := by
  let P := fun i t ↦ ((J i).part (b i) t).reply
  have all : ∃ y : ∀ i, Fin (J i).L.m → Value, Act E (fun i ↦ .vec (J i).L.m (y i)) ∧
      ∀ i t, P i t (y i t) := by
    refine tabulate (p := P) (arg.pair w) arg.snd.fst.fst.len ?_
    intro F u t
    let K := fun i : Steps (fun i ↦ (J i).L.m) ↦ (J i.1).part (b i.1) i.2
    have data : Act F (fun i ↦ (K i).input) :=
      mapAct u.fst.fst (u.pair t) fun D z ↦
        partCode (E := D) (J := fun i ↦ J i.1) (b := fun i ↦ b i.1) (t := fun i ↦ i.2)
          z.fst.fst z.fst.snd z.snd
    exact global_execute (J := K) (fun i ↦ (ok i.1).order)
      (fun i ↦ (J i.1).part_valid _ (ok i.1)) (time data) data
  obtain ⟨y,out,h⟩ := all
  exact ⟨_,out,fun i ↦ ⟨y i,rfl,h i⟩⟩

theorem bidRun (ok : ∀ i, (J i).Suitable p g)
    (arg : Act E (fun i ↦ (J i).input)) :
    ∃ R : ∀ i, Bids (J i), Act E (fun i ↦ (R i).encode) ∧ ∀ i, (R i).Correct := by
  let P := fun i ↦ (J i).row
  have n : Act E (fun i ↦ .idx ((J i).n+1)) :=
    mapAct arg.fst arg fun F x ↦ x.snd.snd.snd.snd.len.add (Run.one F)
  obtain ⟨y,out,h⟩ := tabulate (p := P) arg n fun F u w ↦
    rowRun (E := F) (J := fun i ↦ J i.1) (b := fun i ↦ i.2) (fun i ↦ ok i.1) u w
  choose z eq a using h
  choose yes x he hv using a
  let R := fun i ↦ (⟨yes i,x i⟩ : Bids (J i))
  refine ⟨R,actCongr out ?_,hv⟩
  intro i
  exact congrArg (Value.vec ((J i).n+1)) (funext fun b ↦
    (eq i b).trans (congrArg (Value.vec (J i).L.m) (funext (he i b))))

theorem execute (ok : ∀ i, (J i).Suitable p g)
    (arg : Act E (fun i ↦ (J i).input)) : Computes E (fun i ↦ (J i).reply) := by
  obtain ⟨R,x,c⟩ := bidRun ok arg
  have data := mapAct arg.fst (arg.pair x) fun _ z ↦
    finalCode (J := J) (R := R) z.fst z.snd
  obtain ⟨y,out,a⟩ := global_execute (J := fun i ↦ (R i).final)
    (fun i ↦ (ok i).order) (fun i ↦ (R i).valid) (time data) data
  choose yes pick eq h using a
  have code := mapAct arg.fst (arg.pair (x.pair (actCongr out eq))) fun F z ↦
    joinCode (J := J) (R := R) (yes := yes) (y := pick) z.fst z.snd.fst z.snd.snd
  exact ⟨_,code,fun i ↦ ⟨_,_,rfl,(R i).recover (c i) (h i)⟩⟩

theorem strongSolver : StrongSolver := fun p g ↦
  uniform (B := fun J ↦ J.Suitable p g) (fun {_ J _} ok _ ↦ execute (J := J) ok)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
