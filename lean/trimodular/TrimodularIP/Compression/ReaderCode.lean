import TrimodularIP.Compression.Growth
import TrimodularIP.Compression.Table

/-!
# Arithmetic instructions for reading one more bit
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {s : ∀ i, Reader (n i)} {b : Ω → Bool}

theorem storeZero (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ snapshot (initial (n i))) := by
  have h : SP E (fun i ↦ .integerVector (n := n i) 0) :=
    hn.vector fun D _ _ ↦ (Run.zeroQ D).congr fun i ↦ by simp
  have hz : SP E (fun _ ↦ .rat ((0 : ℤ) : ℚ)) := by simpa using Run.zeroQ E
  exact (Run.zero E).both ((Run.zero E).both (hz.both h))

theorem chargeCode (hs : SP E (fun i ↦ snapshot (s i))) :
    SP E (fun i ↦ .integerVector (charge (s i).row (s i).cursor (s i).scale)) := by
  have hv := hs.snd.snd.snd
  refine hv.len.vector fun D l hj ↦ ?_
  have ha := (hv.pull l).entry (j := fun i ↦ i.2) hj
  have h := (hj.eq (hs.fst.pull l)).iteQ (ha.addQ (hs.snd.snd.fst.pull l)) ha
  exact h.congr fun i ↦ by
    by_cases he : i.2.val = (s i.1).cursor <;> simp [charge,he]

theorem consumeCode (hs : SP E (fun i ↦ snapshot (s i))) (hb : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ snapshot (consume (s i) (b i))) := by
  have i := hs.fst
  have z := hs.snd.snd.fst
  have v := hs.snd.snd.snd
  have phase (q) := Run.const E (mark q)
  refine lookup mark mark_inj (x := fun i ↦ (s i).phase) hs.snd.fst
    (fun a j ↦ snapshot (consume {s j with phase := a} (b j))) ?_
  rintro (_|(_|_))
  · have h := hb.holds.iteQ (Run.oneQ E).negQ (Run.oneQ E)
    exact (i.both ((phase (some false)).both (h.both v))).congr fun j ↦ by
      cases he : b j <;> simp [snapshot,consume]
  · have h₁ := i.both ((phase (some true)).both (z.both v))
    have h₀ := (i.add (.one E)).both ((phase none).both ((Run.zeroQ E).both v))
    exact (hb.holds.ite h₁ h₀).congr fun j ↦ by
      cases he : b j <;> simp [snapshot,consume]
  · have h := hb.holds.ite (chargeCode hs) v
    exact (i.both ((phase (some false)).both ((z.addQ z).both h))).congr fun j ↦ by
      cases he : b j <;> simp [snapshot,consume]

end GroupOptimization.TrimodularIP.PriceReduction
