import GeneralDeltaIP.Paper2.CommonTask
import GeneralDeltaIP.Encoding.Table

/-! # Uniform algorithm returning both short matrices, order and labelled group -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

open GroupSFM GroupSFM.Machine GroupConstrainedIP.Certificates TrimodularIP.Program

variable {D k : ℕ}

namespace Task

def stage (i : Task D k) (out : Value) : Prop :=
  ∃ (F : Matrix (Fin (gap i.L i.R)) (Fin i.n) ℤ)
    (W U : Matrix (Fin (gap i.R i.L)) (Fin i.n) ℤ),
    out = .pair (.pair (.integerMatrix F) (.integerMatrix W)) (.integerMatrix (W * Uᵀ)) ∧
    ShortFlag.Equations i.R (i.L ⊔ i.R) F ∧ ShortFlag.Equations i.L (i.L ⊔ i.R) W ∧
    ShortFlag.Extends (i.L ⊓ i.R) i.R U

variable {E : Env (Task D k)}

theorem matrices (arg : Act E (@src D k)) : Computes E stage := by
  refine Gain.Reading.Core.chooseAct arg.fst arg fun A data ↦ ?_
  have c : SP A (fun i ↦ .idx i.n) := data.snd.fst
  have x : SP A (fun i ↦ .integerMatrix i.H) := data.snd.snd.fst
  have y : SP A (fun i ↦ .integerMatrix i.K) := data.snd.snd.snd
  obtain ⟨t,_,s,h⟩ := sum_code aP bP x y
  obtain ⟨l,_,m,g⟩ := meet_code aP bP c x y
  let a := fun i : Task D k ↦ gap i.L i.R
  let b := fun i : Task D k ↦ gap i.R i.L
  obtain ⟨F,f,hf⟩ := ShortFlag.equation_code (r := a) bP h (fun _ ↦ le_sup_right)
    right_bound (fun i ↦ i.bounds.2.2) c y s (fun i ↦ by
      rw [← (h i).dim,← i.bP.dim,joint_dimension])
  obtain ⟨W,w,hw⟩ := ShortFlag.equation_code (r := b) aP h (fun _ ↦ le_sup_left)
    left_bound (fun i ↦ i.bounds.2.2) c x s (fun i ↦ by
      rw [← (h i).dim,← i.aP.dim,sup_comm,joint_dimension])
  obtain ⟨U,u,hu⟩ := ShortFlag.extend_code (r := b) g bP (fun _ ↦ inf_le_right)
    (fun i ↦ i.bounds.2.1) right_bound c m y (fun i ↦ by
      rw [← i.bP.dim,← (g i).dim,inf_comm]; rfl)
  have q := Terminals.PanelProof.prodCode w (u.transposed c) w.len
  exact ⟨_,(f.both w).both q,fun i ↦ ⟨F i,W i,U i,rfl,hf i,hw i,hu i⟩⟩

theorem procedure (arg : Act E (@src D k)) : Computes E accept := by
  obtain ⟨o,v,t⟩ := matrices arg
  choose F W U H using t
  have data := actCongr v fun i ↦ (H i).1
  have n := data.fst.snd.len
  have z := TrimodularIP.Lineality.labels arg.fst n
  have bound : Act E (fun _ ↦ .idx (upper D k)) :=
    mapAct arg.fst n fun A _ ↦ Run.const A _
  obtain ⟨q,d,e,run⟩ := Lattice.tableProgram
  have sz := ((indexBound n).add (.const 1)).add (.const (upper D k))
  have det (i : Task D k) := Common.size (H i).2.2.1 (H i).2.2.2
  obtain ⟨out,code,ok⟩ := subroutine ((z.pair data.snd).pair bound) sz fun i ↦
    run (upper D k) _ (TrimodularIP.Short.trivialLabels _) (W i * (U i)ᵀ)
      (det i).1 ((det i).2.trans_le i.bounds.1)
  choose T h using ok
  have tab := (actCongr code fun i ↦ (h i).1).snd
  refine ⟨_,data.fst.pair (tab.fst.len.pair tab),fun i ↦ ?_⟩
  obtain ⟨_,hf,hw,hu⟩ := H i
  exact ⟨F i,W i,T i,rfl,decode hw hu (h i).2,hf,hw,
    fun r j ↦ (hf.1 r j).trans (Nat.add_le_add (Nat.sub_le_sub_right i.bounds.2.2 _)
      (Nat.mul_le_mul i.gl i.right)),
    fun r j ↦ (hw.1 r j).trans (Nat.add_le_add (Nat.sub_le_sub_right i.bounds.2.2 _)
      (Nat.mul_le_mul i.gr i.left))⟩

end Task

theorem program : Program := by
  intro D k _
  let E := make (@Task.size D k) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := Task.procedure arg
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.size D k) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun {_ _ _} H K a b x y l r ↦ run ⟨_,_,_,H,K,a,b,x,y,l,r⟩⟩

theorem commonLatticeQuotient : CommonLatticeQuotient :=
  ⟨magnitudes,codimensions,coordinate,program⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
