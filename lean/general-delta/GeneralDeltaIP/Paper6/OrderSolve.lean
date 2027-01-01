import GeneralDeltaIP.Paper6.OrderDAG

/-! # A strong uniform construction of the shrinking-state diagram -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Orders

open Finset Flow.Orders GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open scoped Classical


open Certificates TrimodularIP.Program NetworkOpt

variable {Ω : Type} {E : Env Ω} {n e : Ω → ℕ}
    {u v : ∀ i, Fin (e i) → Fin (n i)} {w : ∀ i, Fin (e i) → ℚ}

theorem labelsCode (size : SP E (fun i ↦ .idx (e i))) :
    SP E (fun i ↦ (labels (e i)).input) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_
    (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · exact Run.fixedVector fun _ ↦ Run.fixedVector fun _ ↦ Run.zero E
  · exact size.vec fun F _ _ ↦ Run.zero F
  exact Run.zero E

def build {n e : ℕ} (u v : Fin e → Fin n) (w : Fin e → ℚ) (h : 0 ≤ w) (C : ℕ) :=
  Flow.Orders.make (Flow.Tolls.network u v (labels e)) (twice w) (nonneg h) (formulas C)

theorem code (C : ℕ) (h : ∀ i, 0 ≤ w i)
    (arg : SP E (fun i ↦ input (u i) (v i) (w i))) :
    SP E (fun i ↦ (build (u i) (v i) (w i) (h i) C).input (labels (e i)).e) := by
  have weights := arg.snd.snd.snd.snd
  have scaled : SP E (fun i ↦ .rats (twice (w i))) := by
    refine weights.len.vector fun F l j ↦ ?_
    have a := (weights.pull l).entry (j := fun i ↦ i.2) j
    exact (a.addQ a).congr fun _ ↦ by simp [twice,two_mul]
  exact encode (tail := u) (head := v) (L := fun i ↦ labels (e i)) (w := fun i ↦ twice (w i))
    (formulas C) (fun i ↦ nonneg (h i)) arg.snd.fst arg.snd.snd.fst arg.snd.snd.snd.fst
    (labelsCode weights.len) scaled

structure Job where
  n : ℕ
  e : ℕ
  u : Fin e → Fin n
  v : Fin e → Fin n
  w : Fin e → ℚ
  h : 0 ≤ w

namespace Job

def size (i : Job) := i.n + i.e
def src (i : Job) := input i.u i.v i.w

def reply (C : ℕ) (i : Job) (out : Value) := ∃ P : Plan i.n PUnit,
  out = P.input (labels i.e).e ∧ DAG P (Flow.Tolls.network i.u i.v (labels i.e)) i.w C

theorem words : Time size (fun i ↦ i.src.words) := by
  have t : Time size size := Small.base
  refine ((((t.mul t).mul (.const 2)).add (t.mul (.const 6))).add (.const 20)).mono fun i ↦ ?_
  have le (f : Fin i.e → Fin i.n) : ∑ j, (f j).val ≤ i.e * i.n := by
    simpa using sum_le_sum (s := univ) (fun j _ ↦ (f j).isLt.le)
  simp only [src,input,Value.words,Value.rats_words,size,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith [le i.u,le i.v]

end Job

theorem diagrams : Diagrams := by
  intro C pos
  let E := Certificates.make Job.size Job.src Job.words
  have arg : Act E Job.src := Act.arg _ rfl
  have out := mapAct arg.fst arg fun _ a ↦
    code (u := Job.u) (v := Job.v) (w := Job.w) C Job.h a
  have ok (i : Job) : Job.reply C i ((build i.u i.v i.w i.h C).input (labels i.e).e) :=
    ⟨_,rfl,dag _ pos i.h⟩
  obtain ⟨q,a,b,run⟩ := Act.finish (N := Job.size) (src := Job.src) (h := Job.words)
    (accept := Job.reply C) out ok
  exact ⟨q,a,b,fun {n e} u v w h ↦ run ⟨n,e,u,v,w,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Orders
