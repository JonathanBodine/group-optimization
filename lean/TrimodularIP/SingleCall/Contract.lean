import TrimodularIP.SingleCall.Plan

/-! # Two programs and at most one short request -/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

/-- The operational statement of Proposition 2.3. The first machine
computes the entire optional request before the reply is known. Every
permitted reply to that same request works with the second machine.
Its input is just the original instance paired with the reply. -/
def Timed : Prop :=
  ∃ (prepare decode : ICode) (d e f g k : ℕ), ∀ I : TrimodularIP.Instance,
    RankMinors I.A 3 → ∃ q : Option Query,
      fits (7 * I.m * I.n) q ∧ width q ≤ (I.m + I.n + 2)^k ∧
      Runs prepare d e (I.m + I.n) I.input (fun request ↦ request = message q) ∧
      ∀ v, reply q v →
        Solves decode f g (I.m + I.n) (.pair I.input v) I.Correct

theorem reply_words {b : ℕ} {q : Option Query} {v : Value}
    (h : fits b q) (hv : reply q v) : v.words ≤ b + b + 3 := by
  cases q with
  | none =>
    change v = noResult at hv
    simp [hv,noResult,Value.words]
  | some q =>
    have hn : q.n ≤ b := h.2.1
    rcases hv with ⟨rfl,_⟩ | ⟨x,rfl,_⟩
    · simp [noResult,Value.words]
    have tag (v : Value) : withResult v = .pair (.bit true) v := rfl
    simp only [tag,Value.words,Value.integerVector,Value.rats_words]
    omega

/-- Exact dimension and time parameters of the original problem. -/
abbrev Input := {I : TrimodularIP.Instance // RankMinors I.A 3}

def size (i : Input) := i.val.m + i.val.n

def limit (i : Input) := 7 * i.val.m * i.val.n

def answer (i : Input) (v : Value) :=
  ∃ a, v = Value.ipAnswer a ∧ i.val.Correct a

def source (i : Input) := i.val.input

theorem limit_time : Time size limit := by
  have hm : Time size (fun i ↦ i.val.m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time size (fun i ↦ i.val.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact ((Small.const 7).mul hm).mul hn

theorem source_words : Time size (fun i ↦ (source i).words) :=
  inputWords.pull (fun i : Input ↦ i.val)

def initial : Env Input := make size source source_words

theorem timed_of_once (h : Once initial limit answer) : Timed := by
  obtain ⟨q,hq,hf,hw,next⟩ := h
  obtain ⟨k,hk⟩ := hw.bound
  obtain ⟨prepare,d,e,hpre⟩ := Act.finish (N := size) (src := source) (h := source_words)
    (accept := fun i v ↦ v = message (q i)) hq (fun _ ↦ rfl)
  let Δ := {a : Input × Value // reply (q a.1) a.2}
  let π : Δ → Input := fun a ↦ a.1.1
  let v : Δ → Value := fun a ↦ a.1.2
  let data : Δ → Value := fun j ↦ .pair (source (π j)) (v j)
  have bound : Time (size ∘ π) (fun j ↦ (v j).words) :=
    (((limit_time.add limit_time).add (.const 3)).pull π).mono fun j ↦
      reply_words (hf (π j)) j.2
  have words : Time (size ∘ π) (fun j ↦ (data j).words) :=
    ((source_words.pull π).add bound).add (.const 1)
  let D := make (size ∘ π) data words
  have arg : Act D (fun j ↦ .pair (source (π j)) (v j)) := Act.arg _ rfl
  have l : Access D initial π := by
    refine ⟨rfl,?_,arg.fst⟩
    exact fun j B h ↦ (le_max_left _ (v j).width).trans h
  obtain ⟨z,hz,ok⟩ := next D π l arg.snd (fun j ↦ j.2)
  obtain ⟨decode,f,g,hpost⟩ := Act.finish (N := size ∘ π) (src := data) (h := words)
    (accept := fun j ↦ answer (π j)) hz ok
  refine ⟨prepare,decode,d,e,f,g,k,fun I h ↦ ?_⟩
  let i : Input := ⟨I,h⟩
  exact ⟨q i,hf i,hk i,hpre i,fun v hv ↦ hpost ⟨(i,v),hv⟩⟩

end GroupOptimization.TrimodularIP.SingleCall
