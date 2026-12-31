import GeneralDeltaIP.BranchCode.Contract
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.Tape.Tables

/-! # Listing panel right sides

Dimension zero has one row, the empty tuple. Each further dimension
pairs the previous row index with one coordinate in the signed interval.
A finite branch on the input dimension selects among the programs up
to the fixed rank bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

namespace Tuples

def values (m : ℕ) : (j : ℕ) → Fin ((m+m+1)^j) → Fin j → ℤ
  | 0, _ => Fin.elim0
  | j+1, a => Fin.cons ((Graphic.Grid.col a).val - (m : ℤ))
      (values m j (Graphic.Grid.row a))

theorem covers {m j : ℕ} (y : Fin j → ℤ) (hy : ∀ a, |y a| ≤ (m : ℤ)) :
    ∃ b, values m j b = y := by
  induction j with
  | zero => exact ⟨⟨0,by simp⟩,funext fun i ↦ Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih (fun i ↦ y i.succ) (fun i ↦ hy i.succ)
    have h := abs_le.mp (hy 0)
    let a : Fin (m+m+1) := ⟨(y 0 + m).toNat,by omega⟩
    refine ⟨Graphic.Grid.pack b a,?_⟩
    change Fin.cons ((Graphic.Grid.col (Graphic.Grid.pack b a)).val - (m : ℤ))
      (values m j (Graphic.Grid.row (Graphic.Grid.pack b a))) = y
    rw [Graphic.Grid.row_pack,Graphic.Grid.col_pack,hb]
    funext i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; dsimp only [a]; omega
    | succ i => rw [Fin.cons_succ]

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ}

theorem code (bound : SP E (fun i ↦ .idx (m i))) (j : ℕ) :
    SP E (fun i ↦ .integerMatrix (Matrix.of (values (m i) j))) := by
  induction j with
  | zero =>
    refine (Run.one E).vec fun D _ _ ↦ ?_
    exact (Run.zero D).vector fun F _ _ ↦ (Run.zeroQ F).congr fun i ↦ Fin.elim0 i.2
  | succ j ih =>
    have side := (bound.add bound).add (Run.one E)
    refine (ih.len.mul side).vec fun _ l a ↦ ?_
    have row := (ih.len.pull l).gridRow (side.pull l) a
    have col := (side.pull l).unpackVertex (ih.len.pull l) a
    have tail := (ih.pull l).get row
    have head := col.castQ.subQ (bound.pull l).castQ
    refine (head.consQ tail).congr fun i ↦ congrArg Value.rats ?_
    funext t
    induction t using Fin.cases with
    | zero =>
      change ((Graphic.Grid.col i.2).val : ℚ) - m i.1 =
        (((Graphic.Grid.col i.2).val - (m i.1 : ℤ) : ℤ) : ℚ)
      simp
    | succ t => rfl

end Tuples

theorem tuplesCode {Ω : Type} {src : Ω → Value} {j m : Ω → ℕ}
    (k : ℕ) (hj : ∀ i, j i ≤ k)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (dim : Binary src (fun i ↦ .idx (j i))) (bound : Binary src (fun i ↦ .idx (m i))) :
    ∃ (l : Ω → ℕ) (v : ∀ i, Fin (l i) → Fin (j i) → ℤ),
      Binary src (fun i ↦ .integerMatrix (Matrix.of (v i))) ∧
        ∀ i (y : Fin (j i) → ℤ), (∀ a, |y a| ≤ (m i : ℤ)) → ∃ b, v i b = y := by
  refine ⟨fun i ↦ (m i+m i+1)^(j i),fun i ↦ Tuples.values (m i) (j i),?_,
    fun _ ↦ Tuples.covers⟩
  refine Binary.map seed (dim.pair bound) fun D h ↦ ?_
  let key := fun i ↦ (⟨j i,Nat.lt_succ_of_le (hj i)⟩ : Fin (k+1))
  refine Run.finiteBranch (key := key)
    (body := fun a i ↦ .integerMatrix (Matrix.of (Tuples.values (m i) a.val)))
    (fun a ↦ ?_) (fun a ↦ Tuples.code h.snd a.val)
  exact (h.fst.eq (Run.const D a.val)).iff fun _ ↦
    ⟨fun e ↦ Fin.ext e,fun e ↦ congrArg Fin.val e⟩

end GroupOptimization.GeneralDeltaIP.Gain.Panel
