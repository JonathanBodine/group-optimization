import GeneralDeltaIP.GridLoss.Reps

/-! # Counting losses by the flat where they occur

Incidences account for flats discarded directly. For the remaining
losses, sum first over the resulting flat. Each such flat has at least
one collision, and only its own representatives can contribute.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block Finset
open scoped Classical

namespace Loss

variable {E : Type} [Fintype E] {U : Space E} {D Q : Set E} {F : Set (Set E)} {j : ℕ}

theorem card {α : Type} (S : Set α) [Fintype S] : S.toFinset.card = S.ncard := by
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

theorem incidences (D : Set E) (F : Set (Set E)) :
    ∑ e ∈ D.toFinset, {P ∈ F | e ∈ P}.ncard = ∑ P ∈ F.toFinset, (D ∩ P).ncard := by
  have count (e : E) : {P ∈ F | e ∈ P}.ncard =
      ∑ P ∈ F.toFinset, if e ∈ P then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card,sum_boole,Nat.cast_id]
    congr 1
    ext
    simp
  simp_rw [count]
  rw [sum_comm]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

theorem fiber_bound (level : Level U j F) (rep : Simplifies U D)
    (hq : Q ∈ above U j F) :
    (∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)) ≤ flatCost (j+1) := by
  have inside {e P} (hp : P ∈ overFlat U F e Q) : P ⊆ Q ∧ e ∈ Q := by
    rw [← hp.2.2,hull_center]
    exact ⟨Set.subset_union_left.trans (sub_hull U _),sub_hull U _ (.inr rfl)⟩
  have limit (e : E) : (overFlat U F e Q).ncard ≤ 2 ^ (2 ^ (j+1)) := by
    have sub : overFlat U F e Q ⊆ {P : Set E | Flat U P ∧ P ⊆ hull U Q} :=
      fun _ hp ↦ ⟨(level _ hp.1).1,(inside hp).1.trans (sub_hull U _)⟩
    have pts := pts_le_pow U Q
    rw [hq.2.1] at pts
    exact (Set.ncard_le_ncard sub).trans ((flats_le_pow U Q).trans
      (Nat.pow_le_pow_right (by decide) pts))
  have size := reps_bound rep hq.1
  rw [hq.2.1] at size
  calc
    _ ≤ ∑ _e ∈ (D ∩ Q).toFinset, 2 ^ (2 ^ (j+1)) := by
      rw [← sum_subset (s₁ := (D ∩ Q).toFinset) (s₂ := D.toFinset) ?sub ?away]
      · exact sum_le_sum fun e _ ↦ (Nat.sub_le _ _).trans (limit e)
      case sub => exact fun e he ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp he).1
      case away =>
        intro e he off
        have empty : overFlat U F e Q = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hp ↦
            off (Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp he,(inside hp).2⟩)
        simp [empty]
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,card,flatCost]
      exact Nat.mul_le_mul_right _ size

end Loss

theorem lossBounds_of_formula (h : Collide) (l : LossFormula) : LossBounds := by
  intro E _ U j F D level rep
  let A := above U j F
  let c (Q : Set E) := ∑ e ∈ D.toFinset, ((overFlat U F e Q).ncard - 1)
  have formula : totalLoss U F D =
      (∑ P ∈ F.toFinset, (D ∩ P).ncard) + ∑ Q ∈ A.toFinset, c Q := by
    rw [← Loss.incidences]
    unfold c
    rw [sum_comm (s := A.toFinset),← sum_add_distrib]
    refine sum_congr rfl fun e he ↦ ?_
    have eq := l U j F e level (rep_live rep (Set.mem_toFinset.mp he))
    unfold A
    omega
  have lo (Q) (hq : Q ∈ A.toFinset) : 1 ≤ c Q := by
    obtain ⟨e,he,big⟩ := (h U j F D level rep Q).mp (Set.mem_toFinset.mp hq)
    exact (show 1 ≤ (overFlat U F e Q).ncard - 1 by omega).trans
      (single_le_sum (f := fun i ↦ (overFlat U F i Q).ncard - 1)
        (fun _ _ ↦ Nat.zero_le _) (Set.mem_toFinset.mpr he))
  rw [formula]
  constructor
  · refine le_trans ?_ (Nat.le_add_left _ _)
    simpa only [sum_const,smul_eq_mul,mul_one,Loss.card,A]
      using sum_le_sum lo
  refine Nat.add_le_add ?_ ?_
  · have up (P) (hP : P ∈ F.toFinset) : (D ∩ P).ncard ≤ 2 ^ j := by
      obtain ⟨flat,rank⟩ := level _ (Set.mem_toFinset.mp hP)
      exact (reps_bound rep flat).trans_eq (by rw [rank])
    simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm]
      using sum_le_sum up
  have up (Q) (hq : Q ∈ A.toFinset) : c Q ≤ flatCost (j+1) :=
    Loss.fiber_bound level rep (Set.mem_toFinset.mp hq)
  simpa only [sum_const,smul_eq_mul,Loss.card,mul_comm,A]
    using sum_le_sum up

end GroupOptimization.GeneralDeltaIP.Grid
