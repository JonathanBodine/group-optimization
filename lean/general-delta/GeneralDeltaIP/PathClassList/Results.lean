import GeneralDeltaChallenges.PathClassCode
import GeneralDeltaIP.PathVoteCode.Results
import GeneralDeltaIP.PathClassCode.Results
import GeneralDeltaIP.SmallSets.Results

/-! # Joint enumeration of witnesses and endpoint tables -/

namespace GroupOptimization.GeneralDeltaIP.PathClass

open GroupSFM GroupSFM.Machine Stable Graphic.Grid
open scoped Classical

private theorem smallMask (k : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin ((n i + 1)^k)} (size : SP D (fun i ↦ .idx (n i)))
    (idx : SP D (fun i ↦ .idx (a i).val)) :
    SP D (fun i ↦ .mask (smallSet (Numbering.fin (n i)) k (a i))) := by
  have code := smallCode k (L := fun i ↦ Numbering.fin (n i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (n i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem listCode_of (ok : Good) (place : Placement) : ListCode := by
  intro t Ω D r n s F R src bound
  let cnt := fun i ↦ (r i + 1)^(height t) * (n i + 1)^(3*2^t) * Fintype.card (Table t)
  let B := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (r i)) (height t) (row (row j))
  let E := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (n i)) (3*2^t) (col (row j))
  let T := fun i (j : Fin (cnt i)) ↦ (Fintype.equivFin (Table t)).symm (col j)
  refine ⟨cnt, fun i j ↦ plan t (F i) (R i) (B i j) (T i j),
    fun i j ↦ data t (F i) (R i) (B i j) (E i j) (T i j), ?_,
    fun i _ ↦ ok _ _ (bound i) _ _ _, ?_⟩
  · have rows : SP D (fun i ↦ .idx (r i)) := src.fst.snd.snd.len
    have cols : SP D (fun i ↦ .idx (n i)) := src.fst.snd.fst
    have bs := smallCount (height t) rows
    have es := smallCount (3*2^t) cols
    have pair := bs.mul es
    have tables := Run.const D (Fintype.card (Table t))
    have count : SP D (fun i ↦ .idx (cnt i)) := pair.mul tables
    refine count.vec fun H l j ↦ ?_
    have both := (pair.pull l).gridRow (tables.pull l) j
    have b := (bs.pull l).gridRow (es.pull l) both
    have e := (es.pull l).unpackVertex (bs.pull l) both
    have tab : SP H (fun i ↦ tableIndex t (T i.1 i.2)) := by
      refine ((tables.pull l).unpackVertex (pair.pull l) j).congr fun i ↦ ?_
      simp only [tableIndex,T,Equiv.apply_symm_apply]
      rfl
    exact dataCode_of planCode t (src.pull l)
      (smallMask (height t) (a := fun i : Steps cnt ↦ row (row i.2)) (rows.pull l) b)
      (smallMask (3*2^t) (a := fun i : Steps cnt ↦ col (row i.2)) (cols.pull l) e) tab
  intro i fits
  obtain ⟨U,V,W,hu,hv,h⟩ := place (F i) (R i) (bound i) fits
  obtain ⟨u,eu⟩ := smallSet_covers (Numbering.fin (r i)) (height t) U hu
  obtain ⟨v,ev⟩ := smallSet_covers (Numbering.fin (n i)) (3*2^t) V hv
  change Fin ((r i + 1)^(height t)) at u
  change Fin ((n i + 1)^(3*2^t)) at v
  refine ⟨pack (pack u v) ((Fintype.equivFin (Table t)) W),?_⟩
  dsimp only [B,E,T]
  erw [row_pack (pack u v),row_pack u v,col_pack u v,col_pack (pack u v),
    Equiv.symm_apply_apply,eu,ev]
  exact h

end GroupOptimization.GeneralDeltaIP.PathClass
