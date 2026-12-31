import GeneralDeltaChallenges.RailPlanGaps
import GeneralDeltaIP.SquareTestFaces.Results

/-! # Alternating readings on three changed gaps -/

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Function Records SquareTest

private theorem bounds {n : ℕ} (w : Gap n) (t : Bool) :
    (tip w false).val ≤ (tip w t).val ∧ (tip w t).val ≤ (tip w false).val + 1 := by
  cases t
  · simp
  · change (slot w.1 w.2.castSucc).val ≤ (slot w.1 w.2.succ).val ∧
      (slot w.1 w.2.succ).val ≤ (slot w.1 w.2.castSucc).val + 1
    rw [(rimLabels.2 w.1 w.2.castSucc).2.2, (rimLabels.2 w.1 w.2.succ).2.2]
    simp [Nat.add_assoc]

theorem alternate : Alternate := by
  intro n g r distinct change consistent
  let f (i : Fin 3) := tip (g i) false
  have inj : Injective f := by
    intro i j eq
    apply distinct
    simpa [f, tip, slot, Prod.ext_iff] using eq
  let s := univ.image f
  have size : s.card = 3 := by simp [s, card_image_of_injective _ inj]
  let e := s.orderEmbOfFin size
  have ex (i : Fin 3) : ∃ j, f j = e i := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (s.orderEmbOfFin_mem size i)
    exact ⟨j, hj⟩
  choose a ha using ex
  have pick (i : Fin 3) : ∃ t, r (a i) t = bits i := by
    rcases (by decide : ∀ x y z : ZMod 2, x ≠ y → x = z ∨ y = z) _ _ (bits i)
      (change (a i)) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose b hb using pick
  refine ⟨fun i ↦ (a i, b i), ?_, hb⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply lt_of_le_of_ne
  · have lt := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    rw [← ha _, ← ha _] at lt
    exact Fin.le_def.mpr ((bounds _ _).2.trans
      (Nat.le_trans (Fin.lt_def.mp lt) (bounds _ _).1))
  · intro eq
    have bad := consistent _ _ _ _ eq
    change r (a i.castSucc) (b i.castSucc) = r (a i.succ) (b i.succ) at bad
    rw [hb, hb] at bad
    exact (by decide : ∀ j : Fin 2, bits j.castSucc ≠ bits j.succ) i bad

end GroupOptimization.GeneralDeltaIP.RailPlan
