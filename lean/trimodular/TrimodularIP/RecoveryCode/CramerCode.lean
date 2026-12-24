import TrimodularIP.RecoveryCode.Budget
import GroupOptimization.Minimization.Pricing
import GroupOptimization.LP.Product

/-! # Computing the Cramer interval in Theorem 3.6 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}

/-- The maximum over an empty array defaults to zero. -/
theorem cramerEnvelope {d : ℕ} (a : Fin d → ℤ) :
    envelope ((List.finRange d).map fun j ↦ (a j : ℚ)) =
      ((univ.sup fun j ↦ (a j).natAbs : ℕ) : ℚ) := by
  let M := univ.sup fun j ↦ (a j).natAbs
  have ub (l : List (Fin d)) :
      envelope (l.map fun j ↦ (a j : ℚ)) ≤ (M : ℚ) := by
    induction l with
    | nil => simp [envelope]
    | cons j l ih =>
      rw [List.map_cons, envelope]
      apply max_le _ ih
      have h : (a j).natAbs ≤ M :=
        le_sup (f := fun k ↦ (a k).natAbs) (mem_univ j)
      exact_mod_cast (show |a j| ≤ (M : ℤ) by rw [← Int.natCast_natAbs]; omega)
  apply le_antisymm (ub _)
  unfold M
  cases d with
  | zero => simp [envelope]
  | succ d =>
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup univ univ_nonempty (fun k ↦ (a k).natAbs)
    rw [hj]
    have h := le_envelope (x := (a j : ℚ))
      (xs := (List.finRange (d+1)).map fun k ↦ (a k : ℚ)) (by simp)
    simpa using h

theorem cramerSupCode (a : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .rat ((univ.sup fun j ↦ (w i j).natAbs : ℕ) : ℚ)) := by
  have l := a.len.finRange.listMap (B := fun _ ↦ ℚ)
    (f := fun i j ↦ (w i j : ℚ)) (d := fun _ ↦ Value.rat)
    fun _ t hj ↦ (a.pull t).entry hj
  exact l.envelopeQ.congr fun i ↦ by rw [cramerEnvelope]

theorem cramerFactorial (d : ℕ) :
    (∏ j : Fin d, ((j.val + 1 : ℕ) : ℚ)) = (d.factorial : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_mul]
    ring

theorem cramerFactorialCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .rat ((n i).factorial : ℚ)) := by
  have hp := hn.prodQ (x := fun _ j ↦ ((j.val + 1 : ℕ) : ℚ))
    fun D _ hj ↦ (hj.add (Run.one D)).castQ
  exact hp.congr fun i ↦ by rw [cramerFactorial]

theorem cramerSizeCode (arg : SP E (fun i ↦ (X i).encoded (w i))) :
    SP E (fun i ↦ .rat ((X i).entrySize : ℚ)) := by
  let b := fun i (j : Fin (m i)) ↦ univ.sup fun k ↦ ((X i).Q j k).natAbs
  have hb : SP E (fun i ↦ .integerVector (fun j ↦ (b i j : ℤ))) := by
    refine arg.fst.len.vector fun D t hj ↦ ?_
    exact (cramerSupCode ((arg.fst.pull t).line hj)).congr fun i ↦ by simp [b]
  have hc := cramerSupCode hb
  have ha := cramerSupCode arg.snd.fst
  exact ((Run.oneQ E).maxQ (hc.maxQ ((Run.oneQ E).addQ ha))).congr fun i ↦ by
    simp [entrySize, b, Nat.cast_max]

/-- Both literal Cramer endpoints. Only the dimension is used as
an iteration count. The factorial and powers are rational registers. -/
theorem cramerBoundsCode (arg : SP E (fun i ↦ (X i).encoded (w i))) :
    SP E (fun i ↦ .integerPair (-((X i).objectiveBound (w i) : ℤ))
      (((X i).objectiveBound (w i) : ℤ) + 1)) := by
  have hn := arg.snd.snd.snd.len
  have hp := (cramerSizeCode arg).powQ hn
  have hb := ((cramerFactorialCode hn).mulQ hp).mulQ (sumCode arg.snd.snd.snd)
  exact (hb.negQ.both (hb.addQ (Run.oneQ E))).congr fun i ↦ by
    simp [Value.integerPair, objectiveBound, mass]

end GroupOptimization.TrimodularIP.UnitBox.Recovery

