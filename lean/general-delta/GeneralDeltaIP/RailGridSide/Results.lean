import GeneralDeltaChallenges.RailGridSide
import GeneralDeltaIP.ArcsLevel.Results
import GeneralDeltaIP.ArcsDepth.Results

/-! # Intervals of perimeter slots and their grid vertices -/

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Grid SquareTest Records Arcs

variable {n h : ℕ} {a b c : Rim n}

private theorem base_safe (i : Rim n) : safe 0 i :=
  ⟨Nat.zero_le _, Nat.le_of_lt_succ (pos i).isLt⟩

private theorem side_slot (i : Rim n) : slot (side i) (pos i) = i :=
  finProdFinEquiv.apply_symm_apply _

private theorem index (i : Rim n) :
    i.val = (side i).val * (n+1) + (pos i).val := by
  simpa only [side_slot] using (rimLabels.2 (side i) (pos i)).2.2

private theorem pin {S : Set (Vertex n)} (le : a ≤ b)
    (sub : ∀ i ∈ Set.Icc a b, rimCell i ∈ S) (x : Relations.Bits (Vertex n))
    (flatS : flat S x) : x (rimCell a) = x (rimCell b) := by
  have inc : band a b 0 ⊆ S := by
    rintro _ ⟨i,hi,_,rfl⟩
    rw [ground]
    exact sub i hi
  rw [← ground, ← ground]
  exact level le (base_safe a) (base_safe b) x (fun e l r ↦ flatS e (inc l) (inc r))

private theorem predecessor (lt : a < b) (same : side a = side b) :
    ∃ i, a ≤ i ∧ i < b ∧ adjacent (rimCell i) (rimCell b) := by
  have ha := index a
  rw [same] at ha
  have hb := index b
  rw [Fin.lt_def] at lt
  have less : (pos a).val < (pos b).val := by omega
  let k : Fin (n+1) := ⟨(pos b).val - 1, by omega⟩
  have step : k.val + 1 = (pos b).val := by simp [k]; omega
  have hi := (rimLabels.2 (side b) k).2.2
  refine ⟨slot (side b) k, Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega), ?_⟩
  simpa only [ground, side_slot] using LevelProof.along (side b) k (pos b) 0 step

theorem sideLink : SideLink := by
  intro n a b ne same
  have lt : min a b < max a b := by
    rcases ne.lt_or_gt with h | h <;> simp [h, h.le]
  have sides : side (min a b) = side (max a b) := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, same]
  obtain ⟨i,le,ib,step⟩ := predecessor lt sides
  have sub : ∀ j ∈ Set.Icc (min a b) i,
      rimCell j ∈ insert (rimCell (min a b)) (openSpan a b) := by
    rintro j ⟨lj,ji⟩
    rcases lj.eq_or_lt with rfl | left
    · exact Set.mem_insert _ _
    · exact .inr ⟨j,⟨left,ji.trans_lt ib⟩,rfl⟩
  exact ⟨rimCell i, sub i ⟨le,le_rfl⟩, step, pin le sub⟩

theorem sidePin : SidePin := by
  intro n a b _ x h
  have eq := pin (show min a b ≤ max a b from min_le_max) (S := closedSpan a b)
    (fun i hi ↦ ⟨i,hi,rfl⟩) x h
  rcases le_total a b with le | le
  · rwa [min_eq_left le, max_eq_right le] at eq
  · rw [min_eq_right le, max_eq_left le] at eq
    exact eq.symm

private theorem monotone_side : Monotone (side (n := n)) := by
  intro a b le
  by_contra! gt
  have bound := Nat.mul_le_mul_right (n+1) (show (side b).val + 1 ≤ (side a).val from gt)
  rw [Nat.add_mul, one_mul] at bound
  have ha := index a
  have hb := index b
  rw [Fin.le_def] at le
  omega

private theorem middle (same : side a = side b) (ha : safe h a) (hb : safe h b)
    (le : a ≤ c) (ge : c ≤ b) : safe h c := by
  have sc : side c = side b := le_antisymm (monotone_side ge) (same ▸ monotone_side le)
  have la := index a
  have lb := index b
  have lc := index c
  rw [same] at la
  rw [sc] at lc
  rw [Fin.le_def] at le ge
  unfold safe at *
  omega

theorem betweenSlots : BetweenSlots := by
  intro n h a b c same ha hb mem
  rcases le_total a b with le | le
  · rw [min_eq_left le, max_eq_right le] at mem
    exact middle same ha hb mem.1 mem.2
  · rw [min_eq_right le, max_eq_left le] at mem
    exact middle same.symm hb ha mem.1 mem.2

theorem safeInj : SafeInj := by
  intro n a b ha eq
  rw [← ground, ← ground] at eq
  exact (depth (base_safe a) (base_safe b) eq).2 ha

end GroupOptimization.GeneralDeltaIP.RailGrid
