import GeneralDeltaIP.AstraApprox.Pad
import GeneralDeltaIP.SignFinish.Results
import GeneralDeltaIP.PathSize.Results

/-! # Claim E.B. The program on binary tables and its full-row-rank TU output. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Replication Module BinaryCode

variable {X Y I : Type} {m n r s k : ℕ}

open TrimodularIP.Margin TrimodularIP.Program GroupConstrainedIP.Certificates

theorem mergeCode {Ω : Type} {E : Env Ω} {m k r s : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (m i + k i)) (ZMod 2)}
    {B : ∀ i, Matrix (Fin (s i)) (Fin (m i + k i)) (ZMod 2)}
    (n : SP E (fun i ↦ .idx (m i))) (p : SP E (fun i ↦ .idx (m i + k i)))
    (a : SP E (fun i ↦ matrix (A i))) (b : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ matrix (merge (m := m i) (k := k i) (A i) (B i))) := by
  have d := dualCode p (RecoverRegular.combineCode (dualCode p a) (dualCode p b))
  refine p.vec fun _ l j ↦ ?_
  have row := (d.pull l).get (i := fun i ↦ i.2) j
  refine (n.pull l).vec fun _ t u ↦ ?_
  exact (row.pull t).get (i := fun i ↦ i.2.castAdd (k i.1.1)) u

structure Task where
  m : ℕ
  k : ℕ
  r : ℕ
  s : ℕ
  A : Matrix (Fin (r+(m+k))) (Fin (m+k)) (ZMod 2)
  B : Matrix (Fin (s+(m+k))) (Fin (m+k)) (ZMod 2)

namespace Task

def dim (i : Task) := i.m+i.k+i.r+i.s
def src (i : Task) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx i.m) (.pair (.idx (i.m+i.k))
    (.pair (matrix i.A) (matrix i.B))))
def merged (i : Task) := merge (m := i.m) (k := i.k) i.A i.B
def ans (i : Task) := Value.integerMatrix (SignTable.witness i.merged)

theorem time : Time dim (fun i ↦ size i.src) := by
  have nr : Time dim Task.r := Small.base.mono fun i ↦ by unfold dim; omega
  have ns : Time dim Task.s := Small.base.mono fun i ↦ by unfold dim; omega
  have nm : Time dim Task.m := Small.base.mono fun i ↦ by unfold dim; omega
  have nk : Time dim Task.k := Small.base.mono fun i ↦ by unfold dim; omega
  have nc := nm.add nk
  exact PathSize.pair (.const _) (PathSize.pair (PathSize.idx nm) (PathSize.pair
    (PathSize.idx nc) (PathSize.pair (PathSize.mat (A := Task.A) (nr.add nc) nc)
      (PathSize.mat (A := Task.B) (ns.add nc) nc))))

theorem run : ∃ (q : ICode) (d b : ℕ), ∀ i : Task,
    Runs q d b i.dim i.src (fun z ↦ z = i.ans) := by
  have arg : Binary src src := Act.arg _ rfl
  have rows : Binary src (fun i ↦ matrix i.merged) :=
    Binary.map arg.fst arg.snd fun _ h ↦
      mergeCode (m := m) (k := k) (A := Task.A) (B := Task.B)
        h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd
  have sol := SignTable.answerCode (A := merged) (arg.fst.pair (arg.snd.fst.pair rows))
  have words : Time dim (fun i ↦ i.src.words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make dim src words) ans := sol.snd.rescale time
  exact Act.finish active (fun _ ↦ rfl)

end Task

theorem tuJoin : TUJoin := by
  obtain ⟨q,d,b,run⟩ := Task.run
  refine ⟨q,d,b,?_⟩
  intro X Y _ _ m r s k e T S ht hs h
  let i : Task := ⟨m,k,r,s,pad (west e k) T,pad (east e k) S⟩
  have he : space i.merged = copies (join (rowSpace T) (rowSpace S)) e :=
    presentation e T S
  have reg : Regular (space i.merged) := by
    rw [he]
    exact Replication.regular _ (regularJoin ⟨_,T,ht,rfl⟩ ⟨_,S,hs,rfl⟩ h)
  obtain ⟨t,z,ex,c,tb,bb,hz⟩ := run i
  refine ⟨t,z,ex,c,tb,bb,_,SignTable.witness i.merged,hz,?_⟩
  rw [← he]
  exact (SignTable.witness_ok i.merged).mp reg

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary
