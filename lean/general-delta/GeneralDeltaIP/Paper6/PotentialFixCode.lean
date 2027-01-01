import GeneralDeltaIP.Paper6.PotentialFix

/-! # Computing the restricted inputs and translating their answers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω}

namespace Sparse

theorem indexCode {m : Ω → ℕ} {v : ∀ i, Fin (m i + 1)} {j : ∀ i, Fin (m i)}
    (size : SP E (fun i ↦ .idx (m i))) (a : SP E (fun i ↦ .idx (v i).val))
    (b : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .idx (index (v i) (j i)).val) := by
  exact ((a.lt size).ite a b).congr fun i ↦ by unfold index; split_ifs <;> rfl

theorem lockCode {T : Ω → Rows} {v : ∀ i, Fin ((T i).m + 1)}
    (arg : SP E (fun i ↦ (T i).input)) (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ (lock (T i) (v i)).input) := by
  refine arg.len.vec fun F l j ↦ ?_
  have z := indexCode (E := F) (m := fun i ↦ (T i.1).m) (arg.len.pull l) (key.pull l) j
  have row := (arg.pull l).get z
  exact row.fst.both (j.both row.snd.snd)

end Sparse

namespace Component

variable {J : Ω → Component} {v : ∀ i, (J i).Guess}

theorem guessesCode (t : ℕ) (arg : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ .list (Sparse.code (J i).widths) (Sparse.guesses (J i).widths t)) := by
  apply Sparse.guessCode
  exact arg.snd.snd.fst.len.vec fun _ l k ↦ ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k).len

theorem restrictCode (arg : SP E (fun i ↦ (J i).data))
    (key : SP E (fun i ↦ Sparse.code (J i).widths (v i))) :
    SP E (fun i ↦ ((J i).restrict (v i)).data) := by
  refine arg.fst.both (Q := fun _ _ ↦ True) (arg.snd.fst.both (Q := fun _ _ ↦ True)
    (Run.both (P := fun _ _ ↦ True) ?_ arg.snd.snd.snd))
  refine key.len.vec fun F l k ↦ ?_
  exact Sparse.lockCode (E := F) (T := fun i ↦ (J i.1).T i.2) (v := fun i ↦ v i.1 i.2)
    ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k) ((key.pull l).get (i := fun i ↦ i.2) k)

theorem restoreCode {x : ∀ i, ((J i).restrict (v i)).Point}
    (arg : SP E (fun i ↦ (J i).data))
    (key : SP E (fun i ↦ Sparse.code (J i).widths (v i)))
    (code : SP E (fun i ↦ ((J i).restrict (v i)).code (x i))) :
    SP E (fun i ↦ (J i).code ((J i).restore (v i) (x i))) := by
  refine code.fst.both (Q := fun _ _ ↦ True) (key.len.vec fun F l k ↦ ?_)
  exact Sparse.indexCode (E := F) (m := fun i ↦ (J i.1).widths i.2) (v := fun i ↦ v i.1 i.2)
    (j := fun i ↦ (x i.1).2 i.2) ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k).len
    ((key.pull l).get (i := fun i ↦ i.2) k) ((code.snd.pull l).get (i := fun i ↦ i.2) k)

theorem translateCode {X : ∀ i, List ((J i).restrict (v i)).Point}
    (arg : SP E (fun i ↦ (J i).data))
    (key : SP E (fun i ↦ Sparse.code (J i).widths (v i)))
    (rows : SP E (fun i ↦ .list ((J i).restrict (v i)).code (X i))) :
    SP E (fun i ↦ .list (J i).code ((X i).map ((J i).restore (v i)))) := by
  refine rows.listMap (d := fun i ↦ (J i).code) (f := fun i ↦ (J i).restore (v i)) ?_
  intro F l z
  exact restoreCode (J := fun i ↦ J i.1) (v := fun i ↦ v i.1) (E := F)
    (x := fun i ↦ (X i.1).get i.2) (arg.pull l) (key.pull l) z

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
