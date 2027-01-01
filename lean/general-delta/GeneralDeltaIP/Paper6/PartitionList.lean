import GeneralDeltaIP.Paper6.PartitionLockCode

/-! # A deterministic polynomial list of whole shores of bounded order

The bounded-rank predictions and enumeration follow RegularClosedList.
We close under the current classes too. The shore may be the entire set.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

open Stable Graphic.Grid
open private smallMask prediction_rank from GeneralDeltaIP.RegularClosedList.Results

structure Roster (m : ℕ) where
  count : ℕ → ℕ
  table : ∀ {n : ℕ}, Mat n → (Fin n → Fin n) → Fin (count n) → Finset (Fin n)

structure Lists (L : Roster m) : Prop where
  valid : ∀ {n : ℕ} (B : Mat n) (p : Fin n → Fin n) (j),
    let S := L.table B p j
    Whole p (↑S) ∧ (rect B S Sᶜ).rank ≤ m
  covers : ∀ {n : ℕ} (B : Mat n) (p : Fin n → Fin n) (S : Finset (Fin n)),
    Whole p (↑S) → (rect B S Sᶜ).rank ≤ m → ∀ X ⊆ S, X.Nonempty → X.card ≤ 5 →
    ∃ j, X ⊆ L.table B p j ∧ L.table B p j ⊆ S
  code : ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {B : ∀ i, Mat (n i)}
    {p : ∀ i, Fin (n i) → Fin (n i)}, SP E (fun i ↦ matrix (B i)) →
    SP E (fun i ↦ classes (p i)) →
    SP E (fun i ↦ .vec (L.count (n i)) fun j ↦ .mask (L.table (B i) (p i) j))

theorem enumeration (m : ℕ) : ∃ L : Roster m, Lists L := by
  obtain ⟨e,read⟩ := PathSlots.roster (Fin m)
  let h := 5
  let M := Fintype.card (Fin m)
  let num := fun n : ℕ ↦ (n ^ M * n ^ M) * (Fintype.card (Mat m) * (n + 1)^h)
  let l : Roster m := ⟨num,fun {n} B p j ↦ close p B
    (predict B (e n (row (row j))) (e n (col (row j)))
      ((Fintype.equivFin (Mat m)).symm (row (col j))))
    (smallSet (Numbering.fin n) h (col (col j)))⟩
  refine ⟨l,?_,?_,?_⟩
  · intro n B p j
    have c := closed p B
      (predict B (e n (row (row j))) (e n (col (row j)))
        ((Fintype.equivFin (Mat m)).symm (row (col j))))
      (smallSet (Numbering.fin n) h (col (col j)))
    exact ⟨c.1,c.2.trans (prediction_rank ..)⟩
  · intro n B p S w bound Y sub live small
    obtain ⟨u,v,H,ok⟩ : ∃ (u v : Fin m → Fin n) (H : Mat m),
        ∀ i ∈ S, ∀ j ∈ Sᶜ, B i j = predict B u v H i j := by
      by_cases nonempty : (Sᶜ : Finset _).Nonempty
      · obtain ⟨u,v,H,_,_,ok⟩ := predict_ok B S Sᶜ (live.mono sub) nonempty bound
        exact ⟨u,v,H,ok⟩
      obtain ⟨z,_⟩ := live
      exact ⟨fun _ ↦ z,fun _ ↦ z,0,fun _ _ j hj ↦ (nonempty ⟨j,hj⟩).elim⟩
    obtain ⟨t,eq⟩ := smallSet_covers (Numbering.fin n) h Y small
    change Fin ((n + 1)^h) at t
    let left := pack ((e n).symm u) ((e n).symm v)
    let right := pack ((Fintype.equivFin (Mat m)) H) t
    have same : l.table B p (pack left right) = close p B (predict B u v H) Y := by
      dsimp only [l]
      erw [row_pack left right,col_pack left right]
      unfold left right
      erw [row_pack,col_pack,row_pack,col_pack,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
        Equiv.symm_apply_apply,eq]
    refine ⟨pack left right,?_⟩
    rw [same]
    exact fits w sub ok
  intro Ω E n B p data part
  let cnt := fun i ↦ (n i ^ M * n i ^ M) * (Fintype.card (Mat m) * (n i + 1)^h)
  let a := fun i (j : Fin (cnt i)) ↦ e (n i) (row (row j))
  let c := fun i (j : Fin (cnt i)) ↦ e (n i) (col (row j))
  let F := fun i (j : Fin (cnt i)) ↦ (Fintype.equivFin (Mat m)).symm (row (col j))
  let X := fun i (j : Fin (cnt i)) ↦ smallSet (Numbering.fin (n i)) h (col (col j))
  let C := fun i j ↦ predict (B i) (a i j) (c i j) (F i j)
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
  have guess := predictCode (Ω := Steps cnt) (B := fun i ↦ B i.1)
    (a := fun i ↦ a i.1 i.2) (c := fun i ↦ c i.1 i.2) (F := fun i ↦ F i.1 i.2)
    (data.pull l) (read (j := fun i : Steps cnt ↦ row (row i.2)) (size.pull l) first)
    (read (j := fun i : Steps cnt ↦ col (row i.2)) (size.pull l) second) mat
  exact floodCode (data.pull l) (lockedCode (data.pull l) guess (part.pull l))
    (smallMask h (a := fun i : Steps cnt ↦ col (col i.2)) (size.pull l) seed)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
