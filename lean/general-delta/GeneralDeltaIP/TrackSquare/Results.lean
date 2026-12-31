import GeneralDeltaChallenges.TrackLadder
import GeneralDeltaIP.TrackRamsey.Results
import GeneralDeltaIP.BorderArcs.Results

/-! # A reversed pair of staircases forces an alternating square -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function Border
open scoped Classical

theorem noSquare : NoSquare := by
  intro R C S T A B p q g good ip iq steps same
  obtain ⟨f,_,up,down⟩ := acyclic B 4 (by decide)
    (uniformValid A B p q good ip iq same)
  have read (a b : Bool) (j : Fin 4) :
      (if 1 < j then B.upper a b else if j < 1 then B.lower a b else B.middle.entry a b) =
        if 1 < j ∨ (1 = j ∧ a = b) then g b 1 a else g b 1 a + 1 :=
    (congrArg (fun Z ↦ Z.entry (1,a) (j,b)) same).symm.trans (steps b 1 j a)
  have mid (a b : Bool) : B.middle.entry a b = if a = b then g b 1 a else g b 1 a + 1 := by
    simpa using read a b 1
  have forward (a b : Bool) (ne : a ≠ b) : f (.inl a) < f (.inr b) := by
    have high : B.upper a b = g b 1 a := by
      simpa [show (1 : Fin 4) < 2 by decide] using read a b 2
    apply up
    change B.middle.entry a b + B.upper a b = 1
    rw [mid,ite_eq_right ne,high]
    exact (by decide : ∀ z : ZMod 2, z + 1 + z = 1) _
  have back (b : Bool) : f (.inr b) < f (.inl b) := by
    have low : B.lower b b = g b 1 b + 1 := by
      simpa [show (0 : Fin 4) < 1 by decide, show (1 : Fin 4) ≠ 0 by decide] using read b b 0
    apply down
    change B.middle.entry b b + B.lower b b = 1
    rw [mid,ite_eq_left rfl,low]
    exact (by decide : ∀ z : ZMod 2, z + (z + 1) = 1) _
  exact (lt_asymm ((forward false true (by decide)).trans (back true))
    ((forward true false (by decide)).trans (back false)))

theorem noLadder : NoLadder := by
  intro h
  obtain ⟨n,select⟩ := uniform (I := Bool) (J := Bool) h 1 4 (by decide)
  refine ⟨n,?_⟩
  intro R C S T _ _ hs ht A p q g good ip iq steps
  obtain ⟨e,B,same,_⟩ := select hs ht (by decide : Fintype.card Unit ≤ 1) le_rfl
    A p q (fun _ _ ↦ ())
  refine noSquare A B (p ∘ e) (q ∘ e) (fun b ↦ g b ∘ e) good
    (ip.comp (e.injective.prodMap injective_id)) (iq.comp (e.injective.prodMap injective_id))
    ?_ same
  intro b i j a
  simpa only [comp_apply, e.lt_iff_lt, e.injective.eq_iff] using steps b (e i) (e j) a

end GroupOptimization.GeneralDeltaIP.Track
