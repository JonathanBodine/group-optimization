import TrimodularIP.Adaptive.Token
import TrimodularIP.BitCode.Interface
import GroupOptimization.RAM.Simulation

/-!
# Index computations in the adaptive loop
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m T : Ω → ℕ}

theorem tokenFixed (t : ℕ) (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ token (m i) t) :=
  (Run.const E t).both ((hm.add (Run.one E)).powIndex (2340*t))

theorem tokenTwo (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ token (m i) 2) := tokenFixed 2 hm

theorem tokenDouble (h : SP E (fun i ↦ token (m i) (T i))) :
    SP E (fun i ↦ token (m i) (T i + T i)) :=
  (h.fst.add h.fst).both ((h.snd.mul h.snd).congr fun i ↦ by
    simp only [quota,Nat.mul_add,pow_add])

theorem tokenBudget (h : SP E (fun i ↦ token (m i) (T i))) :
    SP E (fun i ↦ Nearby.budget (m i) (2340 * T i)) :=
  ((Run.const E 2340).mul h.fst).both h.snd

theorem budgetFixed (K : ℕ) (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ Nearby.budget (m i) K) :=
  (Run.const E K).both ((hm.add (Run.one E)).powIndex K)

theorem tokenBounded (B : ℕ) (hb : ∀ i, T i ≤ B) (hm : SP E (fun i ↦ .idx (m i)))
    (ht : SP E (fun i ↦ .idx (T i))) :
    SP E (fun i ↦ token (m i) (T i)) := by
  have f (b : ℕ) : SP E (fun i ↦ .idx (quota (m i) (min (T i) b))) := by
    induction b with
    | zero => exact (tokenFixed 0 hm).snd.congr fun i ↦ by simp
    | succ b ih =>
      have q := (tokenFixed (b+1) hm).snd
      refine (((Run.const E b).lt ht).iteIdx q ih).congr fun i ↦ ?_
      by_cases hi : b < T i
      · rw [ite_eq_left hi,min_eq_right hi]
      rw [ite_eq_right hi, min_eq_left (le_of_not_gt hi),
        min_eq_left ((le_of_not_gt hi).trans (Nat.le_succ b))]
  exact ht.both ((f B).congr fun i ↦ by rw [min_eq_left (hb i)])

end GroupOptimization.TrimodularIP.UnitBox
