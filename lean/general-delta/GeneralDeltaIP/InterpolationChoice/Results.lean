import GeneralDeltaChallenges.InterpolationUndo
import GeneralDeltaIP.RepairBasics.Results

/-! # Finding a one- or two-coordinate reversal -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair
open scoped Classical

/-- Unless one active column already misses many rows, every two active
columns have many common hits. A smallest nonempty column support and a
column separating two of its hits then have incomparable supports. -/
theorem findUndo : FindUndo := by
  intro J _ v D R X n _ live distinct large
  let H := fun a ↦ {i ∈ X | v i a = 1}
  let Z := fun a ↦ {i ∈ X | v i a = 0}
  let F := {a ∈ R \ D | (H a).Nonempty}
  have bits : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases single : ∃ a ∈ F, n < (Z a).ncard
  · obtain ⟨a, ⟨ha, i, hi, one⟩, many⟩ := single
    exact Or.inl ⟨i, hi, a, ha, one, many⟩
  push Not at single
  obtain ⟨u, hu⟩ := (Set.ncard_pos X.toFinite).mp (show 0 < X.ncard by omega)
  obtain ⟨c, hc, nonzero⟩ := live u hu
  have start : F.Nonempty := ⟨c, hc, u, hu, bits _ nonzero⟩
  obtain ⟨a, ha, least⟩ := Set.exists_min_image F (fun a ↦ (H a).ncard) F.toFinite start
  have few := single a ha
  have many : 2*n+2 < (H a).ncard := by
    have cover : X ⊆ H a ∪ Z a := by
      intro i hi
      by_cases eq : v i a = 0
      · exact .inr ⟨hi, eq⟩
      exact .inl ⟨hi, bits _ eq⟩
    have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have split : ∃ b ∈ F, ∃ i ∈ H a, v i b = 0 := by
    by_contra! all
    have same : (H a).Subsingleton := by
      intro i hi j hj
      apply distinct i hi.1 j hj.1
      intro b hb
      by_cases used : b ∈ F
      · exact (bits _ (all b used i hi)).trans (bits _ (all b used j hj)).symm
      have zero (k) (hk : k ∈ X) : v k b = 0 :=
        by_contra fun ne ↦ used ⟨hb, k, hk, bits _ ne⟩
      exact (zero i hi.1).trans (zero j hj.1).symm
    have := Set.ncard_le_one_iff_subsingleton.mpr same
    omega
  obtain ⟨b, hb, i, hi, ib⟩ := split
  have other : ∃ j ∈ H b, v j a = 0 := by
    by_contra! all
    have strict : H b ⊂ H a :=
      ⟨fun j hj ↦ ⟨hj.1, bits _ (all j hj)⟩, fun sub ↦ zero_ne_one (ib.symm.trans (sub hi).2)⟩
    exact (Set.ncard_lt_ncard strict).not_ge (least b hb)
  obtain ⟨j, hj, ja⟩ := other
  refine Or.inr ⟨i, hi.1, j, hj.1, a, ha.1, b, hb.1, hi.2, ib, ja, hj.2, ?_⟩
  have cover : H a ⊆ {l ∈ X | v l a = 1 ∧ v l b = 1} ∪ Z b := by
    intro l hl
    by_cases eq : v l b = 0
    · exact .inr ⟨hl.1, eq⟩
    exact .inl ⟨hl.1, hl.2, bits _ eq⟩
  have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have := single b hb
  omega

/-- A chart separates the old unit rows. Their common coordinates in
the two charts all vanish, so the new coordinates alone distinguish them. -/
theorem undo_of_move (move : MakeUndo) : Undo := by
  intro J _ W v D R X n row basis sub large
  have off (i) (hi : i ∈ X) (a) (ha : a ∈ R) (hd : a ∈ D) : v i a = 0 := by
    have ne : a ≠ i := fun eq ↦ (sub hi).2 (eq ▸ ha)
    exact ((row.2 i (sub hi).1).2 a hd).trans (ite_eq_right ne)
  have atSelf (i) (hi : i ∈ X) : v i i = 1 :=
    ((row.2 i (sub hi).1).2 i (sub hi).1).trans (ite_eq_left rfl)
  apply move W v D R X n row sub
  refine findUndo v D R X n sub ?_ ?_ large
  · intro i hi
    by_contra! zero
    have eq : v i = 0 := by
      apply basis.1 _ (row.2 i (sub hi).1).1
      intro a ha
      by_cases hd : a ∈ D
      · exact off i hi a ha hd
      exact zero a ⟨ha, hd⟩
    exact one_ne_zero ((atSelf i hi).symm.trans (congrFun eq i))
  intro i hi j hj same
  have eq : v i = v j := by
    apply basis.1.agree (row.2 i (sub hi).1).1 (row.2 j (sub hj).1).1
    intro a ha
    by_cases hd : a ∈ D
    · exact (off i hi a ha hd).trans (off j hj a ha hd).symm
    exact same a ⟨ha, hd⟩
  by_contra ne
  have read := congrFun eq i
  rw [atSelf i hi, (row.2 j (sub hj).1).2 i (sub hi).1, ite_eq_right ne] at read
  exact one_ne_zero read

end GroupOptimization.GeneralDeltaIP.Interpolation
