import GroupOptimization.Minimization.ScanProgram
import GroupOptimization.Minimization.GreedyPrograms
import GroupOptimization.Minimization.Compress

/-!
# Compiling rational Carathéodory reduction
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver SchrijverSFM RationalTape

variable {Ω : Type*} {E : Env Ω} {n k : Ω → ℕ}
variable {x : ∀ u, Fin (n u) → ℚ} {a : Ω → ℚ}
variable {P : ∀ u, Pack (n u) (k u)} {f : ∀ u, ValueFunction (n u)}

namespace Run

theorem consQ (ha : SP E (fun u ↦ .rat (a u))) (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (Fin.cons (a u) (x u))) := by
  refine (hx.len.add (.one E)).vector fun D l hi ↦ ?_
  have h0 := hi.eq (zero D)
  refine h0.branchOn ?_ ?_
  · intro F r
    exact (ha.pull (r.trans l)).congr fun i ↦ by
      rw [show i.1.2 = 0 from Fin.ext i.2, Fin.cons_zero]
  · intro F r
    let j := fun i : {i : Steps fun u ↦ n u + 1 // ¬ i.2.val = 0} ↦
      (⟨i.1.2.val - 1, by
        have : i.1.2.val < n i.1.1 + 1 := i.1.2.isLt
        have := i.2
        omega⟩ : Fin (n i.1.1))
    have hj := (hi.pull r).sub (.one F)
    refine ((hx.pull (r.trans l)).entry (j := j) hj).congr fun i ↦ ?_
    have h : (j i).succ = i.1.2 := by
      apply Fin.ext
      have := i.2
      simp only [Fin.val_succ, j]
      omega
    rw [← h, Fin.cons_succ]

theorem columns (ht : SP E (fun u ↦ .mat ((P u).table (f u)))) :
    SP E (fun u ↦ .mat ((P u).columns (f u))) :=
  ht.len.vec fun D l hi ↦ (oneQ D).consQ ((ht.pull l).line hi)

theorem lookupColumn {U : Ω → Type*} {e : ∀ u, U u → Value}
    {v : ∀ u, Fin (k u) → U u} {w : ∀ u, U u} {s : ∀ u, Option (Fin (k u))}
    (hs : SP E (fun u ↦ .column (s u))) (hw : SP E (fun u ↦ e u (w u)))
    (hv : SP E (fun u ↦ .vec (k u) fun j ↦ e u (v u j))) :
    SP E (fun u ↦ e u ((s u).elim (w u) (v u))) := by
  refine hs.fst.holds.branchOn ?_ ?_
  · intro D l
    let j := fun u : {u // (s u).isSome} ↦ (s u.1).get u.2
    have hj : SP D (fun u ↦ .idx (j u).val) := by
      refine (hs.snd.pull l).congr fun u ↦ ?_
      unfold j
      have he := Option.some_get u.2
      exact congrArg Value.idx (congrArg (fun z ↦ z.elim 0 Fin.val) he.symm)
    exact ((hv.pull l).get (i := j) hj).congr fun u ↦ by
      have he := Option.some_get u.2
      exact congrArg (e u.1) (congrArg (fun z ↦ z.elim (w u.1) (v u.1)) he)
  · intro D l
    refine (hw.pull l).congr fun u ↦ ?_
    have h : s u.1 = none := by simpa using u.2
    rw [h]
    rfl

theorem extract {b : ∀ u, Frame (n u + 1) (k u)}
    (hn : SP E (fun u ↦ .idx (n u))) (hp : SP E (fun u ↦ .pack (P u)))
    (hb : SP E (fun u ↦ .frame (b u))) :
    SP E (fun u ↦ .pack ((P u).extract (b u))) := by
  refine both (P := fun _ _ ↦ True) ?_ hb.snd.snd
  refine hb.fst.len.vec fun D l hi ↦ ?_
  have hs := (hb.fst.pull l).get (i := fun i ↦ i.2) hi
  exact hs.lookupColumn (U := fun i ↦ Order (n i.1)) (e := fun _ ↦ Value.order)
    (w := fun i ↦ Equiv.refl (Fin (n i.1))) (v := fun i ↦ (P i.1).ord)
    (hn.idOrder.pull (π := Sigma.fst) l) (hp.fst.pull (π := Sigma.fst) l)

theorem compress (hn : SP E (fun u ↦ .idx (n u))) (hp : SP E (fun u ↦ .pack (P u)))
    (ht : SP E (fun u ↦ .mat ((P u).table (f u)))) (h : ∀ u i, 0 ≤ (P u).wt i) :
    SP E (fun u ↦ .pack ((P u).compress (f u))) :=
  hn.extract hp ((hn.add (.one E)).reduceBasis ht.columns hp.snd h)

end Run

end GroupOptimization.GroupSFM.Machine
