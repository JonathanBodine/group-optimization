import GeneralDeltaIP.BoxClauseCode.Allowed

/-! # Compiling signed rounding constraints into a binary clause system -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {n : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t : ∀ i, Fin (n i) → ℤ}

/-- The entire conversion after the integer division uses rational registers. -/
theorem roundingWithFloor {E : Env Ω} (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦
      let R := (Numbering.fin (n i)).node
      let A := rounding (C i) (t i)
      Value.pair (R.bits (Clause.allowed A)) (R.graph A.relation)) :=
  (RoundCode.maskCode arg gridData floors).both (RoundCode.graphCode arg floors)

theorem roundingCode {src : Ω → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ data (C i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i))) :
    Binary src (fun i ↦
      let R := (Numbering.fin (n i)).node
      let A := rounding (C i) (t i)
      Value.pair (R.bits (Clause.allowed A)) (R.graph A.relation)) :=
  Binary.map seed (arg.pair (gridData.pair (floorCode seed gridData))) fun _ h ↦
    roundingWithFloor h.fst h.snd.fst h.snd.snd

end GroupOptimization.GeneralDeltaIP.Stable.Box
