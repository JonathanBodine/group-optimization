import GeneralDeltaIP.TracePacking.Bound
import GeneralDeltaIP.TraceUnits.Results

/-! # Filtering a fractional packing by the sign of a trace coordinate -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F : Finset (Fin N)}
  {ι : Type} [Fintype ι] {f : ι → Fin N → ℤ} {g : ι → Fin n → ℝ} {w : ι → ℝ}

private theorem weighted_trace (c : Coupled T E π)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (lim : PackLimit T F k) (circ : ∀ i, PositiveCircuit T F (f i))
    (ker : ∀ i, realMatrix E *ᵥ g i = 0) (proj : ∀ i, g i ∘ π = realGain (f i))
    (cap : ∀ j, ∑ i, w i * (f i j : ℝ) ≤ 1)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ w i) (j : Fin n) :
    |∑ i, v i * g i j| < (k : ℝ) + 1 := by
  let y := ∑ i, v i • g i
  have entry (a) : y a = ∑ i, v i * g i a := by simp [y]
  have reading (a) : y (π a) = ∑ i, v i * (f i a : ℝ) := by
    rw [entry]
    exact sum_congr rfl fun i _ ↦ congrArg (v i * ·) (congrFun (proj i) a)
  rw [← entry]
  apply traceBound _ _ _ _ c tu full lim
  · simp [y,mulVec_sum,mulVec_smul,ker]
  · intro a ha
    change y (π a) = 0
    rw [reading]
    exact sum_eq_zero fun i _ ↦ by simp [(circ i).1.1 a ha]
  intro a
  rw [reading]
  have pos (i) : 0 ≤ (f i a : ℝ) := by
    rcases (circ i).1.2.1 a with e|e <;> simp [e]
  exact ⟨sum_nonneg (fun i _ ↦ mul_nonneg (hv i).1 (pos i)),
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i).2 (pos i)).trans (cap a)⟩

theorem tracePacking : TracePacking := by
  intro N h n e k T E π F c tu full lim ι _ f g w circ ker proj nn cap j
  let u i := if 0 < g i j then w i else 0
  let v i := if g i j < 0 then w i else 0
  have plus := weighted_trace c tu full lim circ ker proj cap u
    (fun i ↦ by unfold u; split <;> simp [nn i]) j
  have minus := weighted_trace c tu full lim circ ker proj cap v
    (fun i ↦ by unfold v; split <;> simp [nn i]) j
  have step (i) : (if g i j = 0 then (0 : ℝ) else w i) = u i * g i j - v i * g i j := by
    rcases c.unit_lift (circ i) (ker i) (proj i) j with e|e
    · simp [e,u,v]
    rcases le_total 0 (g i j) with h|h
    · rw [abs_of_nonneg h] at e
      norm_num [u,v,e]
    rw [abs_of_nonpos h] at e
    have h' : g i j = -1 := by linarith
    norm_num [u,v,h']
  rw [sum_congr rfl (fun i _ ↦ step i),sum_sub_distrib]
  linarith [(abs_lt.mp plus).2,(abs_lt.mp minus).1]

end GroupOptimization.GeneralDeltaIP.Gain
