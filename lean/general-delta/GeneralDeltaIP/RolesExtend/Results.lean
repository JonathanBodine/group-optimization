import GeneralDeltaChallenges.RolesStudy
import GeneralDeltaIP.SampleMoves.Results
import GeneralDeltaIP.SampleLists.Results
import GeneralDeltaIP.TimedData.Results

/-! # Coordinates and cross-sample jumps of extended paths -/

namespace GroupOptimization.GeneralDeltaIP.Roles

open Filter Sample

variable {h k : ℕ}

theorem site_val (F : Frame h k) (i : ℤ) (a : 0 ≤ i) (b : i ≤ F.n) :
    ((site F i).val : ℤ) = i := by
  change ((i.toNat % (F.n + 1) : ℕ) : ℤ) = i
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg a]

theorem link_val (F : Frame h k) (i : ℤ) (a : 0 ≤ i) (b : i < F.n) :
    ((link F i).val : ℤ) = i := by
  change ((i.toNat % F.n : ℕ) : ℤ) = i
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg a]

theorem extended : Extend := by
  intro h k F
  refine ⟨Timed.restrict F.data (site F) (link F) F.valid, ?_⟩
  intro i j ai bi aj bj
  have row := site_val F i ai bi
  have col := link_val F j aj bj
  change F.data.jump (site F i) (link F j) = 1 ↔ _
  rw [F.inc]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split <;> simp <;> omega

private theorem away (F : Frame h k) (i j : ℤ) (hi : 0 < i ∧ i + 0 < F.n)
    (hj : 0 < j ∧ j + 0 < F.n) (sep : 1 < |i - j|) : (extend F).jump i j = 0 := by
  have alt : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  apply (alt _).resolve_right
  intro one
  have := ((extended F).2 i j hi.1.le (by omega) hj.1.le (by omega)).mp one
  rw [lt_abs] at sep
  omega

theorem distant : Distant := by
  intro X h k A i j
  obtain ⟨left, right⟩ := separation A.G i.idx j.idx i.move 1
  filter_upwards [A.common, both A.G (i.room 0), both A.G (j.room 0), left, right]
    with z eq hi hj l r
  exact ⟨away _ _ _ hi.1 (eq.symm ▸ hj.2) l, away _ _ _ hi.2 (eq ▸ hj.1) r⟩

end GroupOptimization.GeneralDeltaIP.Roles
