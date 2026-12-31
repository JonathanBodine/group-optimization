import GeneralDeltaChallenges.BlockContradiction
import GeneralDeltaIP.BlockSupply.Shift
import GeneralDeltaIP.ManyCorners.Results
import GeneralDeltaIP.CheapBlocks.Results
import GeneralDeltaIP.ShrinkStock.Results
import GeneralDeltaIP.JoinReward.Results

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

theorem blockContradiction : BlockContradiction := by
  rintro K G _ _ _ _ p q d e pos cop left right ⟨r, returnAt⟩ supply
  obtain ⟨k, hk, impossible⟩ := manyCorners (e := e) pos cop left right
  let m := 2 * tax d * k
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) (by unfold tax; omega)) hk
  obtain ⟨n, C, hn, stockAt⟩ := supply m hm
  let u := (4 * tax d * k + 1) * (C+1)
  refine ⟨scaleSize n u (m*d+r), ?_⟩
  intro V _ _ L F f g a reward df dg fixed large
  obtain ⟨Z, M, hM, base, many, cap, charged⟩ := scaleHit reward hn large
  obtain ⟨B, t, original⟩ := stockAt base hM cap df dg (fixed.restrict Z) many
  let b := ((C : ℚ) + 1) * M
  have hb : 0 ≤ b := mul_nonneg (by positivity) hM.le
  have stock : Stock (delete L Z) F f g B t (M-b) :=
    original.lower (by unfold b; linarith)
  obtain ⟨P, size, shrink⟩ := shrinkStock base cap hb df stock
  obtain ⟨paid, enough⟩ := charged P (by omega)
  obtain ⟨S, found, profit, same⟩ := returnAt paid (dg.fixed B)
    (fun X hx ↦ enough X (by omega))
  obtain ⟨mem, miss⟩ := mem_delete.mp found
  have high : (((4 * tax d * k : ℕ) : ℚ) + 1) * b < F S := by
    have h := charge_above profit
    unfold u at h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_assoc] at h
    exact h
  have agree : g (B ∪ S) = g ∅ := by simpa [stock.second] using same
  have inter := inside_delete reward stock.mem mem
  obtain ⟨tiles, h, nonneg, sum, apart, good, avoid, offers⟩ :=
    shrink (B ∩ S) inter (miss.mono_left inter_subset_right)
  rw [inter_left_idem] at sum
  have free (i) : Disjoint (tiles i).whole S := by
    refine disjoint_left.mpr fun x hx xs ↦ disjoint_left.mp (avoid i) hx ?_
    exact mem_inter.mpr ⟨(good i).sub hx, xs⟩
  obtain ⟨U, count, cheap⟩ := cheapBlocks (d := d) h hk (le_refl m) hb
    (sub_nonneg.mpr (cap _ inter)) nonneg sum
  apply impossible (B := B ∪ S) (a := a) U tiles count df dg
  · intro i _
    exact ⟨(good i).sub.trans subset_union_left, (good i).apart, (good i).free, (good i).active⟩
  · exact fun i _ j _ ↦ apart i j
  intro A X sub
  obtain ⟨legal, bound⟩ := joinReward X tiles (fun i ↦ (tax d : ℚ)*(h i+b)) A
    reward cap stock.mem stock.value mem (fun i _ ↦ offers i) (fun i _ ↦ free i)
  intro _ test
  apply fixed.rule _ legal _ (test.trans agree)
  exact lt_of_lt_of_le (by linarith only [cheap X sub, high]) bound

end GroupOptimization.GeneralDeltaIP.PolyHit
