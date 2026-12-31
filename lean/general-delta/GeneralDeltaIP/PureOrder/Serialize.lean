import GeneralDeltaIP.PureOrder.Ramsey
import GeneralDeltaIP.Lanes.Basic

/-! # Listing the endpoints of uniform families in increasing order

Separated pairs occupy adjacent positions. The two blocks of endpoints
in the other cases match by a half shift or by a full reversal.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PureOrder

variable {m w k : ℕ} {M : Ports m w} {d : Bool}

/-- Every selected position has an equally labelled partner on this line. -/
def Complete (M : Ports m w) (d : Bool) (a : Fin (8*k) → Fin w) : Prop :=
  StrictMono a ∧ ∀ i, ∃ j, lane k j = lane k i ∧ Paired M d (a i) (a j)

private theorem adjacent (L : Line M d (4*k))
    (sep : ∀ i j, i < j → L.hi i < L.lo j) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  let q (i : Fin (8*k)) : Fin (4*k) := ⟨i.val / 2, by omega⟩
  let a (i : Fin (8*k)) := if i.val % 2 = 0 then L.lo (q i) else L.hi (q i)
  refine ⟨a, ?_, ?_⟩
  · intro i j lt
    by_cases eq : q i = q j
    · have same : i.val / 2 = j.val / 2 := congrArg Fin.val eq
      have even : i.val % 2 = 0 := by omega
      have odd : j.val % 2 ≠ 0 := by omega
      simpa [a, even, odd, eq] using L.lt (q j)
    have le : q i < q j := by
      have ne : i.val / 2 ≠ j.val / 2 := fun e ↦ eq (Fin.ext e)
      exact Fin.mk_lt_mk.mpr (by omega)
    have hi : a i ≤ L.hi (q i) := by unfold a; split <;> first | exact le_rfl | exact (L.lt _).le
    have lo : L.lo (q j) ≤ a j := by unfold a; split <;> first | exact le_rfl | exact (L.lt _).le
    exact hi.trans_lt ((sep _ _ le).trans_le lo)
  intro i
  by_cases even : i.val % 2 = 0
  · let j : Fin (8*k) := ⟨i.val + 1, by omega⟩
    have eq : j.val / 2 = i.val / 2 := by dsimp [j]; omega
    have same : q j = q i := Fin.ext eq
    have odd : j.val % 2 ≠ 0 := by dsimp [j]; omega
    exact ⟨j, lane_pair j i eq, by simpa [a, even, odd, same] using L.paired (q i)⟩
  let j : Fin (8*k) := ⟨i.val - 1, by omega⟩
  have eq : j.val / 2 = i.val / 2 := by dsimp [j]; omega
  have same : q j = q i := Fin.ext eq
  have other : j.val % 2 = 0 := by dsimp [j]; omega
  exact ⟨j, lane_pair j i eq, by simpa [a, even, other, same] using (L.paired (q i)).symm⟩

private theorem blocks (L : Line M d (4*k)) (bound : ∀ i j, L.lo i < L.hi j)
    (order : StrictMono L.hi ∨ StrictAnti L.hi) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  classical
  let a (i : Fin (8*k)) := if h : i.val < 4*k then L.lo ⟨i, h⟩ else
    if inc : StrictMono L.hi then L.hi ⟨i.val - 4*k, by omega⟩
    else L.hi ⟨8*k - 1 - i.val, by omega⟩
  refine ⟨a, ?_, ?_⟩
  · intro i j lt
    unfold a
    split_ifs with hi hj inc inc' hj
    all_goals first
      | exact bound _ _
      | apply L.ordered; omega
      | omega
      | apply inc'; simp only [Fin.mk_lt_mk]; omega
      | apply (order.resolve_left inc'); simp only [Fin.mk_lt_mk]; omega
  intro i
  by_cases inc : StrictMono L.hi
  · by_cases low : i.val < 4*k
    · let j : Fin (8*k) := ⟨i.val + 4*k, by omega⟩
      have high : ¬ j.val < 4*k := by dsimp [j]; omega
      refine ⟨j, (lane_half i j rfl).symm, ?_⟩
      simp only [a, dite_eq_left low, dite_eq_right high, dite_eq_left inc]
      simpa [j] using L.paired ⟨i.val, low⟩
    let j : Fin (8*k) := ⟨i.val - 4*k, by omega⟩
    have small : j.val < 4*k := by dsimp [j]; omega
    refine ⟨j, lane_half j i (by dsimp [j]; omega), ?_⟩
    simp only [a, dite_eq_right low, dite_eq_left small, dite_eq_left inc]
    exact (L.paired _).symm
  refine ⟨i.rev, lane_rev i, ?_⟩
  unfold a
  simp only [dite_eq_right inc, Fin.val_rev]
  split_ifs with low high <;> try omega
  · have eq : 8*k - 1 - (8*k - (i.val + 1)) = i.val := by omega
    simp only [eq]
    exact L.paired _
  have eq : 8*k - 1 - i.val = 8*k - (i.val + 1) := by omega
  simp only [eq]
  exact (L.paired _).symm

theorem serialize (L : Line M d (4*k)) (shape : L.Uniform) :
    ∃ a : Fin (8*k) → Fin w, Complete M d a := by
  rcases shape with sep | ⟨bound, order⟩
  · exact adjacent L sep
  exact blocks L bound order

end GroupOptimization.GeneralDeltaIP.Flow.PureOrder
