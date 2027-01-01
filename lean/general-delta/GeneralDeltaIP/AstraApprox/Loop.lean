import GeneralDeltaIP.AstraApprox.Movement

/-! # Theorem B. Iterate down each label path for at most the ground-set size. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Route

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication Cuts
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)


variable {n : ℕ} {K : Type} [Field K] {U : Submodule K (Fin n → K)}

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n r a : Ω → ℕ}
    {s : ∀ i, Position (n i)} {X : ∀ i, Finset (Fin (s i).m)}
    {p : Ω → Bool}

def follow (u : Request) (j : Fin u.n) (s : Position u.n) :=
  advance j (turn u s)

def walk (u : Request) (j : Fin u.n) (s : Position u.n) (k : ℕ) :=
  (follow u j)^[k] s

def Turn.payload {u : Request} {s : Position u.n} : Turn u s → Value
  | .stop z _ => z
  | .split X p q _ => Value.pair (.mask X) (.pair (.bit p) (.bit q))

theorem Turn.shape {u : Request} {s : Position u.n} (t : Turn u s) :
    ∃ b, t.encode = .pair (.bit b) t.payload := by
  cases t <;> exact ⟨_,rfl⟩

def result (u : Request) (s : Position u.n) : Value :=
  .pair (.mask (univ.image s.live)) (turn u s).payload

def atLabel (u : Request) (j : Fin u.n) :=
  result u (walk u j (Position.root (Nat.zero_lt_of_lt j.isLt)) u.n)

theorem positionSize {N : Ω → ℕ} (cols : Time N n) :
    Time N (fun i ↦ size (s i).encode) := by
  have a : Time N (fun i ↦ (s i).m) := cols.mono fun i ↦ by
    simpa using Fintype.card_le_of_injective _ (s i).ordered.injective
  have words : Time N (fun i ↦ (Value.mask (s i).free).words) := by
    simp only [Value.mask,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    exact (cols.add cols).add (.const 1)
  exact PathSize.pair (PathSize.pts (c := fun i ↦ (s i).live) a cols)
    (words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl))

theorem rootCode (cols : SP E (fun i ↦ .idx (n i))) (h : ∀ i, 0 < n i) :
    SP E (fun i ↦ (Position.root (h i)).encode) := by
  have all : SP E (fun i ↦ .mask (univ : Finset (Fin (n i)))) :=
    cols.mask fun F _ _ ↦ (Run.yes F).congr fun i ↦ by simp
  exact (cols.vec fun _ _ j ↦ j).both all

variable {u : Ω → Request} {v : ∀ i, Position (u i).n} {j : ∀ i, Fin (u i).n}

theorem walkCode (arg : Binary src (fun i ↦ (u i).src))
    (idx : Binary src (fun i ↦ .idx (j i).val)) (pos : Binary src (fun i ↦ (v i).encode)) :
    Binary src (fun i ↦ (walk (u i) (j i) (v i) (u i).n).encode) := by
  let l i := (u i).n
  let P := fun i k ↦ walk (u i) (j i) (v i) k
  let z := fun i k ↦ (P i k).encode
  have count : Binary src (fun i ↦ .idx (l i)) := arg.fst.snd.fst
  refine Binary.loop (v := z) count pos ?_ ?_
  · exact positionSize (s := fun i : Steps l ↦ P i.1 i.2.val) ((indexBound count).pull Sigma.fst)
  let a := Binary.arg (fun i : Steps l ↦ src i.1) (fun i ↦ .pair (.idx i.2.val) (z i.1 i.2.val))
  let state (i : Steps l) := P i.1 i.2.val
  have orig := a.fst.seq (arg.pull Sigma.fst)
  have key := a.fst.seq (idx.pull Sigma.fst)
  have step := turnCode (u := fun i : Steps l ↦ u i.1) (s := state) orig a.snd.snd
  refine (Binary.map orig.fst.fst (a.snd.snd.pair (key.pair step)) fun _ b ↦
    advanceCode (u := fun i : Steps l ↦ u i.1) (s := state) (j := fun i ↦ j i.1)
      (t := fun i ↦ turn (u i.1) (state i)) b.fst b.snd.fst b.snd.snd).congr fun i ↦ ?_
  unfold z P walk
  rw [Function.iterate_succ_apply']
  rfl

theorem resultCode (arg : Binary src (fun i ↦ (u i).src))
    (pos : Binary src (fun i ↦ (v i).encode)) :
    Binary src (fun i ↦ result (u i) (v i)) := by
  have sheet : Binary src (fun i ↦ .mask (univ.image (v i).live)) := by
    refine Binary.map arg.fst.fst pos fun _ b ↦ ?_
    exact imageCode (s := v) (X := fun _ ↦ univ) b (b.fst.len.mask fun F _ _ ↦
      (Run.yes F).congr fun i ↦ by simp)
  choose flag eq using fun i ↦ (turn (u i) (v i)).shape
  exact sheet.pair ((turnCode (u := u) (s := v) arg pos).congr eq).snd

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Route
