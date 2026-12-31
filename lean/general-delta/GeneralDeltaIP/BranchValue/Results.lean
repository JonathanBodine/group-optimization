import GeneralDeltaIP.BranchValue.Credit

/-! # Tabulating branch credits and selecting their maximum -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset GroupSFM.Machine TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ} {a : ∀ i, Fin (m i) → Cut (Fin (n i))}

theorem anyReady (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i))) :
    Binary src (fun i ↦ .bit (decide (∃ j, (a i j).ready))) := by
  refine Binary.map seed data fun _ h ↦ ?_
  exact h.len.any (R := fun i j ↦ (a i j).ready)
    fun _ l j ↦ ((h.pull l).get (i := fun i ↦ i.2) j).fst

private theorem maxCode {E : Env Ω} {v : ∀ i, Fin (m i) → ℤ} {b : Ω → ℤ}
    (data : SP E (fun i ↦ Value.integerVector (v i)))
    (upper : ∀ i j, v i j ≤ b i) (hit : ∀ i, ∃ j, v i j = b i) :
    SP E (fun i ↦ .rat (b i)) := by
  let best := fun i j ↦ ∀ k, v i k ≤ v i j
  have ex (i) : ∃ j, best i j := by
    obtain ⟨j, hj⟩ := hit i
    exact ⟨j, fun k ↦ (upper i k).trans hj.ge⟩
  have index := data.len.selectIndex (R := best) ex ?_
  · refine (data.get index).congr fun i ↦ ?_
    obtain ⟨j, hj⟩ := hit i
    have eq : v i (pick (ex i)) = b i :=
      le_antisymm (upper _ _) (hj.ge.trans (pick_spec (ex i) j))
    exact congrArg (fun z : ℤ ↦ Value.rat z) eq
  · intro _ l j
    refine (data.len.pull l).all (R := fun i k ↦ v i.1 k ≤ v i.1 i.2) fun _ r k ↦ ?_
    have arr := data.pull (r.trans l)
    have one := arr.get (i := fun i ↦ i.1.2) (j.pull r)
    have two := arr.get (i := fun i ↦ i.2) k
    exact (two.leQ one).iff fun _ ↦ Int.cast_le

theorem readyValue {r : ℕ} (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)))
    (pack : ∀ i, Pack (G i) (A i) (r+1))
    (list : ∀ i, Shortlist (G i) (A i) (w i) (a i))
    (pos : ∀ i, ∃ j, (a i j).ready) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  let v := fun i j ↦ credit (G i) (A i) (w i) (a i j)
  have count : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map seed data fun _ h ↦ h.len
  have credits : Binary src (fun i ↦ Value.integerVector (v i)) := by
    refine Binary.tab (v := fun i j ↦ .rat (v i j)) count ?_
    let d := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
    have base := d.fst.seq (arg.pull Sigma.fst)
    have items := d.fst.seq (data.pull Sigma.fst)
    have item := Binary.map (d.fst.seq (seed.pull Sigma.fst)) (items.pair d.snd)
      (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact creditCode code base item (fun i ↦ pack i.1) (fun i ↦ (list i.1).sound i.2)
  have facts (i) := branchMaximum _ _ _ _ (list i)
  refine Binary.map seed credits fun _ h ↦ maxCode h (fun i ↦ (facts i).1) ?_
  intro i
  obtain ⟨j, _, eq⟩ := (facts i).2.2 (pos i)
  exact ⟨j, eq⟩

end GroupOptimization.GeneralDeltaIP.Stable
