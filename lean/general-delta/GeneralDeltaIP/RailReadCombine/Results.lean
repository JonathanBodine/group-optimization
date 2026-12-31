import GeneralDeltaChallenges.RailReadCombined

/-! # Combining the two mark encodings and their readings -/

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Relations RailPlan RailOrder Readout

variable {p k l : ℕ}

private def upperBits (z : Marks p) (i : Fin p) : Bits Bool :=
  fun b ↦ z i (if b then 1 else 0)

private def lowerBits (z : Marks p) (i : Fin p) : Bits Unit :=
  fun _ ↦ z i 2

private def both (u : Upper k) (s : Lower l) (z : Marks p) : Bits (Pool p) :=
  Sum.elim (encode u (upperBits z)) (encode s (lowerBits z))

private def keep (u : Upper k) (s : Lower l) (i : Fin p) : Fin 3 → Pool p :=
  ![.inl (i,u.keep false), .inl (i,u.keep true), .inr (i,s.keep ())]

private theorem combine_bits (u : Upper k) (s : Lower l)
    (x : Bits (Pool p)) (y : Fin p → Bits Bool) (z : Fin p → Bits Unit)
    (hy : encode u y = leftHalf x) (hz : encode s z = rightHalf x) :
    ∃ m, both u s m = x := by
  let m : Marks p := fun i ↦ ![y i false,y i true,z i ()]
  have first : upperBits m = y := by funext i b; cases b <;> rfl
  have second : lowerBits m = z := by funext i b; cases b; rfl
  refine ⟨m, ?_⟩
  rw [both, first, second, hy, hz]
  funext j
  cases j <;> rfl

private theorem symmetric (z : Marks p) (i : Fin p) (b : Bool) (a : Fin 3) :
    stripe (lowerBits z i) (orient b a) = bottom (z i) a := by
  cases b <;> fin_cases a <;> rfl

theorem combineOf (constraint : Constraint) (groupFitResult : GroupFit)
    (groupRead : GroupRead) : Combine := by
  intro p n k l Q v w U D L u s splitQ hu hs e b
  refine ⟨keep u s, both u s, ?_⟩
  constructor
  · intro z
    exact (constraint splitQ u s _).mpr
      ⟨(groupFitResult hu _).mpr ⟨upperBits z,rfl⟩,
       (groupFitResult hs _).mpr ⟨lowerBits z,rfl⟩⟩
  · intro x hx
    obtain ⟨left,right⟩ := (constraint splitQ u s x).mp hx
    obtain ⟨y,hy⟩ := (groupFitResult hu _).mp left
    obtain ⟨z,hz⟩ := (groupFitResult hs _).mp right
    exact combine_bits u s x y z hy hz
  · intro z i a
    fin_cases a
    · exact congrFun (hu.units (upperBits z i)) false
    · exact congrFun (hu.units (upperBits z i)) true
    · exact congrFun (hs.units (lowerBits z i)) ()
  · intro z i off bit a
    cases bit
    · have zero (j) (lt : i < j) : upperBits z j = 0 := by
        funext t
        simp [upperBits, off j lt]
      exact (splitQ.first (both u s z) i (u.target (e a))).trans
        (groupRead hu (upperBits z) i zero (e a))
    · have zero (j) (lt : i < j) : lowerBits z j = 0 := by
        funext t
        simp [lowerBits, off j lt]
      exact (splitQ.second (both u s z) i (s.target (orient b a))).trans
        ((groupRead hs (lowerBits z) i zero (orient b a)).trans (symmetric z i b a))

end GroupOptimization.GeneralDeltaIP.RailRead
