import GeneralDeltaIP.Paper6.PlanarTerms
import GeneralDeltaIP.Paper6.PlanarPrices

/-! # The two planar realizations and their common construction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open Certificates TrimodularIP.Program

variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

theorem represents (v : L.gadget.Valid T) (h : Given T R lo hi C)
    (F : Triple → ((data L).Edge → ℤ) → Prop) (f : Triple)
    (eq : ∀ x q, F q x ↔ (data L).matchesKey x q f) :
    (data L).realizes lo hi C F := by
  constructor
  · intro q x ok
    obtain ⟨b,e,_⟩ := ((data L).body_iff x q f).mp ((eq x q).mp ok)
    subst q
    have a := key_inside v h b
    rw [Data.body_cost]
    exact ⟨a.1,sub_le_sub a.2 le_rfl⟩
  intro q box
  obtain ⟨y,ok,e,c⟩ := key_reached v h box
  let x : (data L).Edge → ℤ := Sum.elim y f
  refine ⟨x,(eq x q).mpr (((data L).body_iff x q f).mpr ⟨ok,e,fun _ ↦ rfl⟩),?_⟩
  rw [Data.body_cost]
  exact congrArg (· - (data L).K) c

theorem correct (h : Given T R lo hi C) (f : L.Fits T) (eq : L.C = C)
    (sub : ∀ q, L.inside q → Tables.Box lo hi q) (d : ∀ i, L.d i ≤ 2*R) :
    (data L).Correct R lo hi C := by
  have v := body_valid f (plucker f sub (eq.symm ▸ h.roots))
  obtain ⟨a,b⟩ := size f d
  exact ⟨(flow_ring f).planar,flow_connected L,(data L).flow_loopless L.loopless,a,
    (data L).width_one _,represents v h _ _ (fun x q ↦ (data L).inflow_iff x q (base_zero f)),
    (compact_tension L).symm.planar,(data L).tension_connected,(data L).tension_loopless,b,
    (data L).width_one _,represents v h _ _ (potential_iff f)⟩

theorem dataCode {Ω : Type} {E : Env Ω} {T : Ω → Table} {L : Ω → Layout}
    (f : ∀ i, (L i).Fits (T i)) (arg : SP E (fun i ↦ input (T i))) :
    SP E (fun i ↦ (data (L i)).encode) := by
  let e := fun _ : Ω ↦ Equiv.ofUnique (Fin 1) PUnit
  have read := Layout.readCode (e := e) f arg.snd
  have body := Layout.networkCode (e := e) f arg.snd
  have d : SP E (fun i ↦ .vec 3 fun j ↦ .idx ((L i).d j)) := Run.fixedVector read.d
  exact read.p.both (read.m.both (d.both body))

structure Job where
  T : Table
  R : ℕ
  lo : Triple
  hi : Triple
  C : Triple → ℤ
  h : Given T R lo hi C

namespace Job

def n (i : Job) := i.T.size
def src (i : Job) := input i.T
def reply (i : Job) (out : Value) := ∃ D : Data, out = D.encode ∧ D.Correct i.R i.lo i.hi i.C

theorem words : Time n (fun i ↦ i.src.words) := by
  have a : Time n n := Small.base
  refine (((a.mul (.const 20)).add a).add (.const 10)).mono fun i ↦ ?_
  have zero (v : PUnit.{1}) : ((Equiv.ofUnique (Fin 1) PUnit).symm v).val = 0 :=
    congrArg Fin.val (Fin.eq_zero _)
  simp only [src,input,Menu.input,Value.integerVector,Value.groupIndex,Value.words,
    Value.rats_words,zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,n]
  omega

end Job

theorem realizations : Realizations := by
  let E := make Job.n Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  choose L f eq sub d using fun i : Job ↦ fits i.h
  have out := mapAct arg.fst arg fun _ z ↦ dataCode f z
  have ok (i : Job) : i.reply (data (L i)).encode :=
    ⟨_,rfl,correct i.h (f i) (eq i) (sub i) (d i)⟩
  obtain ⟨p,a,b,run⟩ := Act.finish (N := Job.n) (src := Job.src) (h := Job.words)
    (accept := Job.reply) out ok
  exact ⟨p,a,b,fun T R l u C h ↦ run ⟨T,R,l,u,C,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
