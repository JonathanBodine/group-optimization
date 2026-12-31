import GeneralDeltaIP.SignTest.Results
import GeneralDeltaIP.SignTrial.Results
import GeneralDeltaIP.SignReplyCode.Results

/-! # Tabulating pair tests and computing the chosen signs -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {S : ∀ i, Finset (Fin (n i))} {a b : ∀ i, Fin (n i)}

private theorem testCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i)))
    (left : Binary src (fun i ↦ .idx (a i).val))
    (right : Binary src (fun i ↦ .idx (b i).val)) (t : ZMod 2) :
    Binary src (fun i ↦ .bit (decide (Test (B i) (S i) (a i) (b i) t))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  refine testTU (A := fun i ↦ trial (B i) (S i) (a i) (b i) t) width ?_
  exact Binary.map seed (mat.pair (live.pair (left.pair right))) fun _ h ↦
    trialCode t h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd

private theorem rowCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i)))
    (left : Binary src (fun i ↦ .idx (a i).val)) :
    Binary src (fun i ↦ .vec (n i) fun j ↦
      .pair (.bit (decide (Test (B i) (S i) (a i) j 0)))
        (.bit (decide (Test (B i) (S i) (a i) j 1)))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  refine Binary.tab width ?_
  let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have check := testCode (b := fun i ↦ i.2) (d.fst.seq (seed.pull Sigma.fst))
    (d.fst.seq (mat.pull Sigma.fst)) (d.fst.seq (live.pull Sigma.fst))
    (d.fst.seq (left.pull Sigma.fst)) d.snd
  exact (check 0).pair (check 1)

theorem chooseCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (mat : Binary src (fun i ↦ .integerMatrix (B i)))
    (live : Binary src (fun i ↦ marks (S i))) :
    Binary src (fun i ↦ .integerVector (choose (B i) (S i))) := by
  have width : Binary src (fun i ↦ .idx (n i)) := Binary.map seed live fun _ h ↦ h.len
  have table : Binary src (fun i ↦ results (Test (B i) (S i))) := by
    unfold results
    refine Binary.tab width ?_
    let d := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
    have row := rowCode (a := fun i ↦ i.2) (d.fst.seq (seed.pull Sigma.fst))
      (d.fst.seq (mat.pull Sigma.fst)) (d.fst.seq (live.pull Sigma.fst)) d.snd
    exact row
  exact Binary.map seed (live.pair table) fun _ h ↦
    replyCode (T := fun i ↦ Test (B i) (S i)) h.fst h.snd

end GroupOptimization.GeneralDeltaIP.SignTable
