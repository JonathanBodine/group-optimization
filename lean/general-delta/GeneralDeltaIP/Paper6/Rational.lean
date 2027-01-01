import GeneralDeltaIP.Paper6.ExchangeCorrect
import GeneralDeltaIP.Paper6.Concave
import GroupOptimization.GroupConstrainedIP.Programs.InputSize

/-! # Lemma 6.2, uniform rational algorithm and combined statement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program
open scoped Classical

namespace Peel

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {v : ∀ i, Fractions (n i)}
    {u w : ∀ i, Vec ℤ (n i)} {V : ∀ i, Mat ℤ (n i) (n i)}

theorem startCode (a : SP E (fun i ↦ .fractions (v i)))
    (z : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ (start (v i) (u i)).view) := by
  have f := factors a
  have c := clearProgram a
  refine Run.both (z.len.vector fun _ l j ↦ ?_) (f.congr fun i ↦ by simp [start])
  have y := (f.pull l).mulQ (entryCode (z.pull l) j)
  exact (y.subQ (entryCode (c.pull l) j)).congr fun _ ↦ by simp [start]

theorem combineCode (x : SP E (fun i ↦ .integerMatrix (V i)))
    (a : SP E (fun i ↦ .integerVector (u i))) (b : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (combine (V i) (u i) (w i))) := by
  have t : SP E (fun i ↦ .integerMatrix (V i)ᵀ) := x.transposed a.len
  have d : SP E (fun i ↦ .integerVector (u i - w i)) := by
    refine a.len.vector fun _ l j ↦ ?_
    exact (entryCode (a.pull l) j).subZ (entryCode (b.pull l) j)
  simp_rw [combine_matrix]
  exact t.matrixVecZ d

structure Job where
  m : ℕ
  n : ℕ
  Δ : ℕ
  A : Mat ℤ m n
  h : BlockBound A Δ
  C : Covering A Δ
  L : Labelling.{0} n
  φ : Vec ℤ n →+ L.G
  lab : ∀ x, φ x = evaluate L.γ x
  v : Fractions n
  z : Vec ℤ n

namespace Job

def input (J : Job) := exchangeInput J.C J.L J.v J.z

def size (J : Job) := J.m + J.n + J.L.m

def result (J : Job) := answer J.L (vectors J.C (start J.v J.z)) (counts J.C (start J.v J.z))

def accept (J : Job) (out : Value) := ∃ d, out = .integerVector d ∧
  GoodExchange J.A J.Δ J.φ (ratVec ℝ J.v.val) J.z d

theorem words : Time size (fun J ↦ J.input.words) := by
  have m : Time size Job.m := Small.base.mono fun i ↦ by unfold size; omega
  have n : Time size Job.n := Small.base.mono fun i ↦ by unfold size; omega
  have k : Time size (fun i ↦ i.L.m) := Small.base.mono fun i ↦ by unfold size; omega
  have l : Time size (fun i ↦ (labelInput i.L).words) :=
    WordCost.pair (WordCost.vec k (WordCost.vec (k.pull Sigma.fst)
      (WordCost.index ((k.pull Sigma.fst).pull Sigma.fst))))
      (WordCost.vec n (WordCost.index (k.pull Sigma.fst)))
  have r : Time (fun i : Steps Job.m ↦ size i.1) (fun i ↦ (i.1.C.block i.2).r) :=
    (m.pull Sigma.fst).mono fun i ↦ by simpa using Fintype.card_le_of_embedding (i.1.C.block i.2).R
  have s : Time (fun i : Steps Job.m ↦ size i.1) (fun i ↦ (i.1.C.block i.2).s) :=
    (n.pull Sigma.fst).mono fun i ↦ by simpa using Fintype.card_le_of_embedding (i.1.C.block i.2).C
  have c : Time size (fun i ↦ i.C.data.words) :=
    WordCost.vec m (WordCost.pair
      (WordCost.vec r (WordCost.index ((m.pull Sigma.fst).pull Sigma.fst)))
      (WordCost.vec s (WordCost.index ((n.pull Sigma.fst).pull Sigma.fst))))
  exact WordCost.pair (.const 4) (WordCost.pair l (WordCost.pair c (WordCost.pair
    (WordCost.vec m (WordCost.vec (n.pull Sigma.fst) (.const 1)))
    (WordCost.pair (WordCost.fractions n) (WordCost.vec n (.const 1))))))

theorem run : Act (make size input words) (fun i ↦ .integerVector i.result) := by
  let F := make size input words
  have arg : Act F input := Act.arg _ rfl
  have seed : Act F (fun _ ↦ Seed.seed true) := arg.fst
  have lab : Act F (fun i ↦ labelInput i.L) := arg.snd.fst
  have h := arg.snd.snd.snd
  have a : Act F (fun i ↦ (start i.v i.z).view) :=
    mapAct seed h.snd fun _ data ↦ startCode data.fst data.snd
  have b := decompose (C := Job.C) seed arg.snd.snd.fst h.fst a
  have c := Prune.retainAct seed lab b.fst b.snd
  exact mapAct seed (b.pair c) fun _ data ↦ combineCode data.fst.fst data.fst.snd data.snd

end Job

end Peel

theorem rationalExchange : RationalExchange := by
  obtain ⟨q,d,e,run⟩ := Act.finish (accept := Peel.Job.accept) Peel.Job.run
    (fun i ↦ ⟨i.result,rfl,Peel.correct i.h i.C i.L i.φ i.lab i.v i.z⟩)
  exact ⟨q,d,e,fun {m n Δ} A h C L φ lab v z ↦ run ⟨m,n,Δ,A,h,C,L,φ,lab,v,z⟩⟩

theorem exchangeAndProximity : ExchangeAndProximity :=
  ⟨realExchange,rationalExchange,concaveProximity⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
