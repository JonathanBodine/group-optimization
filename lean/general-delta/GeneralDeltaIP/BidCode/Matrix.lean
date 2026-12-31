import GeneralDeltaIP.BidCode.Blocks

/-! # Compiling the two price bounds and one upper bound per set -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {S : ∀ i, Fin (m i) → Finset (Fin (n i))}

theorem matrixCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ Value.vec (m i) fun j ↦ (Numbering.fin (n i)).bits (S i j))) :
    SP E (fun i ↦ (rows (n i) (m i)).table fun r ↦
      (cols (n i)).table fun c ↦ .rat (entries (S i) r c)) := by
  refine rowTable _ ?_ ?_ ?_
  · refine size.vec fun F l u ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      refine (((u.pull t).eqFin v).ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.1.2 = i.2 <;> simp [entries,h]
    exact (Run.zeroQ F).congr fun _ ↦ by simp [entries]
  · refine size.vec fun F l u ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      refine (((u.pull t).eqFin v).ite (Run.oneQ H).negQ (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.1.2 = i.2 <;> simp [entries,h]
    exact (Run.zeroQ F).congr fun _ ↦ by simp [entries]
  · refine data.len.vec fun F l j ↦ colTable _ ((size.pull l).vec ?_) ?_
    · intro H t v
      have bits := (data.pull l).get (i := fun i ↦ i.2) j
      have test := Relax.CoreCode.memCode (bits.pull t) v
      refine (test.ite (Run.oneQ H) (Run.zeroQ H)).congr fun i ↦ ?_
      by_cases h : i.2 ∈ S i.1.1 i.1.2 <;> simp [entries,h]
    exact (Run.oneQ F).negQ.congr fun _ ↦ by simp [entries]

end GroupOptimization.GeneralDeltaIP.Stable.Bid
