import GroupOptimization.DeltaModularIP.Shared.PairDual.Count
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.BoundedSiteCountHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

namespace UniqueMinor

open Shared

variable {n h : ℕ} {S T : Type} [Fintype S] [Fintype T]

theorem cyclicBreaks (M : Mates.Matching n) :
    (brokenAdjacencies M.mate).ncard ≤ (Mates.breaks M).ncard + 4 := by
  let src : Fin n × Bool → Terminal (n+1) :=
    fun u ↦ (if u.2 then u.1.succ else u.1.castSucc,u.2)
  let ends := pathEnds n
  have few : ends.ncard ≤ 4 := pathEnds_card
  have edge {x y : Terminal (n+1)} (a : Mates.adjacent x y) : Follows x y ∨ Follows y x := by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    obtain ⟨bc,adj⟩ := a
    change b = c at bc
    subst c
    change i.val + 1 = j.val ∨ j.val + 1 = i.val at adj
    cases b <;> simp only [Follows,cyclicIndex,Bool.false_eq_true,↓reduceIte]
    all_goals
      rcases adj with a|a <;> first | (left; rw [Nat.mod_eq_of_lt] <;> omega)
                                    | (right; rw [Nat.mod_eq_of_lt] <;> omega)
  have sub : brokenAdjacencies M.mate ⊆ src '' Mates.breaks M ∪ ends := by
    rintro ⟨i,b⟩ ⟨⟨j,c⟩,f,miss⟩
    rcases follows_or_end (.inl f) with ⟨bc,adj⟩|endpt
    · change b = c at bc
      subst c
      change i.val + 1 = j.val ∨ j.val + 1 = i.val at adj
      have e := cyclicStep _ _ f
      left
      cases b
      · simp only [cyclicIndex,Bool.false_eq_true,↓reduceIte] at e
        let t : Fin n := ⟨i.val,by omega⟩
        have l : t.castSucc = i := rfl
        have r : t.succ = j := Fin.ext (by simp only [Fin.val_succ,t]; omega)
        refine ⟨(t,false),fun a ↦ miss (edge ?_),rfl⟩
        change Mates.adjacent (M.mate (t.castSucc,false)) (M.mate (t.succ,false)) at a
        rwa [l,r] at a
      · simp only [cyclicIndex,↓reduceIte] at e
        let t : Fin n := ⟨j.val,by omega⟩
        have l : t.castSucc = j := rfl
        have r : t.succ = i := Fin.ext (by simp only [Fin.val_succ,t]; omega)
        refine ⟨(t,true),fun a ↦ miss (Or.symm (edge ?_)),?_⟩
        · change Mates.adjacent (M.mate (t.castSucc,true)) (M.mate (t.succ,true)) at a
          rwa [l,r] at a
        simp [src,r]
    right
    cases b <;> simp [ends,pathEnds] at endpt ⊢ <;> tauto
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_image_le (Set.toFinite _)) few))

theorem readingBreaks (M : Mates.Matching n) :
    (Mates.breaks M).ncard = (brokenReadings M.mate).ncard := by
  let src : Fin n × Bool → Reading (n+1) := fun u ↦ (u.1.castSucc,u.2)
  have inj : Injective src := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    simpa [src] using eq
  rw [← Set.ncard_image_of_injective (Mates.breaks M) inj]
  apply congrArg Set.ncard
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i,b⟩,br,rfl⟩
    exact ⟨(i.succ,b), Fin.castSucc_lt_succ, ⟨rfl,.inl rfl⟩,br⟩
  rintro ⟨i,b⟩ ⟨⟨j,c⟩,lt,⟨bc,adj⟩,miss⟩
  change b = c at bc
  subst c
  change i < j at lt
  change i.val + 1 = j.val ∨ j.val + 1 = i.val at adj
  let t : Fin n := ⟨i.val,by omega⟩
  have li : t.castSucc = i := rfl
  have lj : t.succ = j := Fin.ext (by simp only [Fin.val_succ,t]; omega)
  refine ⟨(t,b),?_,rfl⟩
  change ¬ NeighborReadings (M.mate (t.castSucc,b)) (M.mate (t.succ,b))
  rwa [li,lj]

theorem readingDifferences (P : PathData (n+1) S T) (M : Mates.Matching n)
    (Q : Signal.Road n (Fin h) (Fin h)) (base : Q.base = (asTimed P).base)
    (jump : Q.jump = (asTimed P).jump) :
    Set.range (pairSum P M.mate) = PairDual.differences Q M := by
  have eq (i) : (readingArray P).row i = PairDual.row Q i := by
    funext j
    simp [readingArray,PairDual.row,Timed.reading,base,jump,asTimed,Data.A₁]
  apply congrArg Set.range
  funext i
  exact congrArg₂ (· + ·) (eq i) (eq (M.mate i))

end UniqueMinor
end GroupOptimization.DeltaModularIP
end
