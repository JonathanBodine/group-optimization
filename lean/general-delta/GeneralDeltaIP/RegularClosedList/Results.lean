import GeneralDeltaChallenges.RegularCutCode
import GeneralDeltaIP.SlotRoster.Results
import GeneralDeltaIP.SmallSets.Results

/-! # Listing closures of small sets under bounded-rank predictions -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine Stable Graphic.Grid BinaryCode
open scoped Classical

private theorem smallMask (h : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ}
    {a : ∀ i, Fin ((n i + 1)^h)} (size : SP D (fun i ↦ .idx (n i)))
    (idx : SP D (fun i ↦ .idx (a i).val)) :
    SP D (fun i ↦ .mask (smallSet (Numbering.fin (n i)) h (a i))) := by
  have code := smallCode h (L := fun i ↦ Numbering.fin (n i)) (a := a) size idx
  refine code.congr fun i ↦ ?_
  apply congrArg (Value.vec (n i))
  funext j
  exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

private theorem prediction_rank {n m : ℕ} (B : Mat n) (a c : Fin m → Fin n) (F : Mat m) :
    (predict B a c F).rank ≤ m := by
  unfold predict
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (F.rank_le_card_width.trans (Fintype.card_fin _).le))

theorem closedList_of (pred : Predict) (propagate : Flood) (pc : PredictCode)
    (fc : FloodCode) : ClosedList := by
  intro m h Ω E n B U data shown
  obtain ⟨e,read⟩ := PathSlots.roster (Fin m)
  let M := Fintype.card (Fin m)
  let cnt := fun i ↦ (n i ^ M * n i ^ M) * (Fintype.card (Mat m) * (n i + 1)^h)
  let a := fun i (j : Fin (cnt i)) ↦ e (n i) (row (row j))
  let c := fun i (j : Fin (cnt i)) ↦ e (n i) (col (row j))
  let F := fun i (j : Fin (cnt i)) ↦ (Fintype.equivFin (Mat m)).symm (row (col j))
  let X := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (n i)) h (col (col j))
  let C := fun i j ↦ predict (B i) (a i j) (c i j) (F i j)
  let L := fun i j ↦ flood (B i) (C i j) (X i j)
  refine ⟨cnt,L,fun i ↦ ⟨?_,?_⟩,?_⟩
  · intro j
    rw [← shown i]
    exact (propagate (B i) (C i j) (X i j)).2.1.trans (prediction_rank _ _ _ _)
  · intro S nonempty bound Y sub live small
    rw [← shown i] at bound
    obtain ⟨u,v,H,_,_,ok⟩ := pred (B i) S Sᶜ (live.mono sub) nonempty bound
    obtain ⟨t,eq⟩ := smallSet_covers (Numbering.fin (n i)) h Y small
    change Fin ((n i + 1)^h) at t
    let left := pack ((e (n i)).symm u) ((e (n i)).symm v)
    let right := pack ((Fintype.equivFin (Mat m)) H) t
    have same : L i (pack left right) = flood (B i) (predict (B i) u v H) Y := by
      dsimp only [L,C,X,F,a,c]
      erw [row_pack left right,col_pack left right]
      unfold left right
      erw [row_pack,col_pack,row_pack,col_pack,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
        Equiv.symm_apply_apply,eq]
    refine ⟨pack left right,?_⟩
    rw [same]
    have laws := propagate (B i) (predict (B i) u v H) Y
    exact ⟨laws.1,laws.2.2 S sub ok⟩
  have size : SP E (fun i ↦ .idx (n i)) := data.len
  have digits := PathSlots.power M size
  have matrices := Run.const E (Fintype.card (Mat m))
  have sets := smallCount h size
  have left := digits.mul digits
  have right := matrices.mul sets
  have total : SP E (fun i ↦ .idx (cnt i)) := left.mul right
  refine total.vec fun D l j ↦ ?_
  have x := (left.pull l).gridRow (right.pull l) j
  have y := (right.pull l).unpackVertex (left.pull l) j
  have first := (digits.pull l).gridRow (digits.pull l) x
  have second := (digits.pull l).unpackVertex (digits.pull l) x
  have mat : SP D (fun i ↦ .idx ((Fintype.equivFin (Mat m)) (F i.1 i.2)).val) := by
    refine ((matrices.pull l).gridRow (sets.pull l) y).congr fun i ↦ ?_
    simp only [F,Equiv.apply_symm_apply]
    rfl
  have seed := (sets.pull l).unpackVertex (matrices.pull l) y
  have guess := pc (Ω := Steps cnt) (B := fun i ↦ B i.1)
    (a := fun i ↦ a i.1 i.2) (c := fun i ↦ c i.1 i.2) (F := fun i ↦ F i.1 i.2)
    (data.pull l) (read (j := fun i : Steps cnt ↦ row (row i.2)) (size.pull l) first)
    (read (j := fun i : Steps cnt ↦ col (row i.2)) (size.pull l) second) mat
  exact fc (data.pull l) guess
    (smallMask h (a := fun i : Steps cnt ↦ col (col i.2)) (size.pull l) seed)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
