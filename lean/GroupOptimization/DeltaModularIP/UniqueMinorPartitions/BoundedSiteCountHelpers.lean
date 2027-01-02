import GroupOptimization.DeltaModularIP.Shared.Mates.Order
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.PathsAcrossStrandCutHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

namespace UniqueMinor

open Shared

variable {n h : ℕ} {S T : Type} [Fintype S] [Fintype T]

/-- Pad the two borders without changing either reading of any site. -/
theorem numberedPath (P : PathData (n+1) S T) (good : AdmissiblePath h P) :
    ∃ Q : Signal.Road n (Fin h) (Fin h), Timed.path Q ∧ Timed.admissible Q ∧
      Q.base = (asTimed P).base ∧ Q.jump = (asTimed P).jump := by
  obtain ⟨u⟩ : Nonempty (S ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using good.1.1)
  obtain ⟨v⟩ : Nonempty (T ↪ Fin h) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using good.1.2.1)
  let B := asTimed P
  let Q : Signal.Road n (Fin h) (Fin h) :=
    ⟨B.base,B.jump,fun i ↦ extend u (B.out i) 0,fun j ↦ extend v (B.feed j) 0⟩
  refine ⟨Q,?_,?_,rfl,rfl⟩
  · intro i j
    change P.jump i j = _
    rw [good.2]
    simp [Ψ, Fin.ext_iff]
  intro I J _ _ i j x y
  exact Timed.preserve (Timed.table B i j x y) (Timed.table Q i j x y) u v
    (admissibleTimed P good.1.2.2 i j x y) rfl
    (fun t ↦ u.injective.extend_apply (B.out (i t)) 0)
    (fun t ↦ v.injective.extend_apply (B.feed (j t)) 0)

def pathEnds (n : ℕ) : Set (Terminal (n+1)) :=
  {(0,false),(0,true),(Fin.last n,false),(Fin.last n,true)}

theorem pathEnds_card : (pathEnds n).ncard ≤ 4 := by
  unfold pathEnds
  exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
    ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
      ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (Set.ncard_singleton _).le)))))

theorem cyclicStep (u v : Terminal (n+1)) (f : Follows u v) :
    cyclicIndex u + 1 = cyclicIndex v ∨ cyclicIndex u + 1 = 2*(n+1) ∧ cyclicIndex v = 0 := by
  unfold Follows at f
  have bound : cyclicIndex u + 1 ≤ 2*(n+1) := by unfold cyclicIndex; split <;> omega
  rcases bound.eq_or_lt with eq | lt
  · rw [eq,Nat.mod_self] at f
    exact .inr ⟨eq,f.symm⟩
  rw [Nat.mod_eq_of_lt lt] at f
  exact .inl f

/-- Cyclic adjacency differs from horizontal adjacency only at the two ends. -/
theorem follows_or_end {x y : Terminal (n+1)} (next : Follows x y ∨ Follows y x) :
    NeighborReadings x y ∨ x.1 = 0 ∨ x.1 = Fin.last n := by
  rcases x with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  replace next := next.imp (cyclicStep _ _) (cyclicStep _ _)
  cases b <;> cases c <;>
    simp only [cyclicIndex,NeighborReadings, Bool.false_eq_true, ↓reduceIte,
      Fin.ext_iff, Fin.val_zero, Fin.val_last, not_false_eq_true, true_and,
      Bool.true_eq_false, false_and] at next ⊢ <;> omega

omit [Fintype S] in
theorem discrepancyCount {a : ℕ} (P : PathData (n+1) S T) (M : Mates.Matching n)
    (Q : Signal.Road n (Fin h) (Fin h))
    (base : Q.base = (asTimed P).base) :
    MatchedCodimension P M.mate a ↔ (Mates.discrepancies Q M).ncard ≤ 2^a := by
  let L : (Fin (n+1) → ZMod 2) →ₗ[ZMod 2] (Terminal (n+1) → ZMod 2) :=
    { toFun := fun x i ↦ Signal.ends Q x 0 i + Signal.ends Q x 0 (M.mate i)
      map_add' := by
        intro x y
        have e := (Signal.endRules Q).1 x y 0 0
        rw [add_zero] at e
        funext i
        simp only [e, Pi.add_apply]
        ac_rfl
      map_smul' := by
        intro c x
        rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
        · ext i
          simp [Signal.ends,Signal.offset,Signal.integrate,Border.evaluate]
        simp }
  have ends (x i) : Signal.ends Q x 0 i = terminalValues P x 0 i := by
    simp only [Signal.ends,Signal.offset,Signal.integrate,base,terminalValues,
      zero_vecMul,add_zero,zero_dotProduct]
    rfl
  have ker (x) : x ∈ LinearMap.ker L ↔
      ∀ i, terminalValues P x 0 i = terminalValues P x 0 (M.mate i) := by
    rw [LinearMap.mem_ker,funext_iff]
    change (∀ i, Signal.ends Q x 0 i + Signal.ends Q x 0 (M.mate i) = 0) ↔ _
    simp only [ends,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  have dim := L.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at dim
  change _ ↔ Nat.card (LinearMap.range L) ≤ _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  constructor
  · rintro ⟨X,small,eq⟩
    have sub : X ≤ LinearMap.ker L := fun x hx ↦ (ker x).mpr ((eq x).mp hx)
    have := Submodule.finrank_mono sub
    omega
  intro le
  exact ⟨LinearMap.ker L,by omega,ker⟩

end UniqueMinor
end GroupOptimization.DeltaModularIP
end
