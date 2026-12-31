import GeneralDeltaIP.Pricing.ReplicateIndex

/-! # Writing a replicated equation-and-group query

The same address calculation applies to group indices, costs and matrix
entries. The bounds of the new variables depend only on the widths. No
coefficient is interpreted as an array length.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Lattice.Bits

variable {Ω : Type*} {E : Env Ω}

section

variable {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}

/-- Repeat a row of any machine values according to the consecutive blocks. -/
theorem repeatCode {f : ∀ i, Fin (m i) → Value}
    (hw : SP E (fun i ↦ widths (w i))) (h : SP E (fun i ↦ .vec (m i) (f i))) :
    SP E (fun i ↦ .vec (total (w i)) (f i ∘ label (w i))) :=
  (totalCode hw).vec fun _ l ht ↦ (h.pull l).get
    (i := fun t ↦ label (w t.1) t.2) (labelCode (hw.pull l) ht)

theorem pinCode (hw : SP E (fun i ↦ widths (w i))) :
    SP E (fun i ↦ .pair (.ends fun _ : Fin (total (w i)) ↦ some 0)
      (.ends fun j ↦ some (upper (w i) (label (w i) j)))) := by
  have hlo : SP E (fun i ↦ .ends fun _ : Fin (total (w i)) ↦ some 0) := by
    refine (totalCode hw).vec fun D _ _ ↦ ?_
    exact ((Run.yes D).both (.zeroQ D)).congr fun _ ↦ by simp [Value.endpoint]
  have hhi : SP E (fun i ↦ .ends fun j ↦ some (upper (w i) j)) := by
    refine hw.len.vec fun D l hj ↦ ?_
    have z := ((hw.pull l).get (i := fun j ↦ j.2) hj).eq (.zero D)
    exact ((Run.yes D).both (z.iteQ (.zeroQ D) (.oneQ D))).congr fun j ↦ by
      by_cases h : w j.1 j.2 = 0 <;> simp [Value.endpoint, upper, h]
  exact hlo.both (repeatCode hw hhi)

theorem totalAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) :
    Act E (fun i ↦ .idx (total (w i))) :=
  mapAct seed hw fun _ h ↦ totalCode h

end

variable {J : Ω → Center.Data} {w : ∀ i, Fin (J i).n → ℕ}

theorem replicateCode (hw : SP E (fun i ↦ widths (w i))) (arg : SP E (fun i ↦ (J i).input)) :
    SP E (fun i ↦ (replicate (J i) (w i)).input) := by
  have lab := arg.fst.fst.both ((repeatCode hw arg.fst.snd.fst).both arg.fst.snd.snd)
  have mat : SP E (fun i ↦ .integerMatrix (replicate (J i) (w i)).sys.T) := by
    refine arg.snd.fst.len.vec fun _ l hj ↦ ?_
    exact repeatCode (hw.pull l) ((arg.snd.fst.pull l).get (i := fun j ↦ j.2) hj)
  have pin := pinCode hw
  have c := arg.snd.snd.snd.snd.snd
  have cost := (repeatCode hw c.fst).both (repeatCode hw c.snd)
  exact lab.both (mat.both (arg.snd.snd.fst.both (pin.fst.both (pin.snd.both cost))))

/-- Includes group-table copying, pins and both original cost arrays. -/
theorem replicateAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) (arg : Act E (fun i ↦ (J i).input)) :
    Act E (fun i ↦ (replicate (J i) (w i)).input) :=
  mapAct seed (hw.pair arg) fun _ h ↦ replicateCode (J := J) h.fst h.snd

end GroupOptimization.GeneralDeltaIP.Pricing
