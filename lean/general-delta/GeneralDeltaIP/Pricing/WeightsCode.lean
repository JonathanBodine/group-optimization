import GeneralDeltaIP.Pricing.WeightsMath
import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds

/-! # Charging the compression of the replicated weights

The integer machine computes the cutoff from an array length. Its cost
comparison routine reads the original prices in registers, so their
magnitudes enter the intermediate width bound only.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates RationalTape IP
open TrimodularIP.Program TrimodularIP.PriceReduction

variable {Ω : Type*} {J : Ω → Center.Data} {E : Env Ω} {N : Ω → ℕ}

theorem width_input (K : Center.Data) :
    K.input.width = max (nonobjective K).width (Value.fractions K.c).width := by
  simp only [Center.Data.input, nonobjective, Value.width, max_assoc]

/-- Includes both arrays, with one register per denominator. -/
theorem width_compressed_cost (K : Center.Data) :
    (Value.fractions (compress K).c).width ≤
      OAI.Optimization.LinearProgramming.Lattice.radixWidth K.n (K.n + 1) * K.n + 3 := by
  refine max_le (Value.rats_width fun j ↦ ?_) (Value.rats_width fun j ↦ ?_)
  · have h := (weights_spec K.c.num).1 j
    simp only [ratSize, Rat.num_intCast, Rat.den_intCast, show Nat.size 1 = 1 by decide]
    omega
  · change ratSize (1 : ℚ) ≤ _
    rw [show ratSize (1 : ℚ) = 3 by decide]
    exact Nat.le_add_left ..

/-- The degree is uniform over dimensions, groups and objective coefficients. -/
theorem compressedCostBound : ∃ k : ℕ, ∀ K : Center.Data,
    (Value.fractions (compress K).c).width ≤ (K.n + 2)^k := by
  have hn : Time (fun n : ℕ ↦ n) (fun n ↦ n) := Small.base
  obtain ⟨k, hk⟩ := Time.bound ((radixTime hn (hn.add (.const 1))).add (.const 3))
  exact ⟨k, fun K ↦ (width_compressed_cost K).trans (hk K.n)⟩

theorem compressedCostTime (hn : Time N (fun i ↦ (J i).n)) :
    Time N (fun i ↦ (Value.fractions (compress (J i)).c).width) := by
  obtain ⟨k, hk⟩ := compressedCostBound
  exact ((hn.add (.const 2)).pow k).mono fun i ↦ hk (J i)

/-- The full binary-time budget of the new instance fits the old budget
with the width of the original costs removed. -/
theorem compressTime (h : Time N (fun i ↦ (J i).size + (nonobjective (J i)).width)) :
    Time N (fun i ↦ (compress (J i)).size + (compress (J i)).input.width) := by
  have hn : Time N (fun i ↦ (J i).n) :=
    h.mono fun i ↦ by unfold Center.Data.size; omega
  refine (h.add (compressedCostTime hn)).mono fun i ↦ ?_
  rw [width_input]
  change (J i).size + max (nonobjective (J i)).width _ ≤ _
  omega

/-- No seed is supplied as input. On the nonempty branch obtain it from
the first positive denominator. On the empty branch reuse both arrays. -/
theorem weightsRuns :
    ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (w : Fractions n), Runs q d e n (.fractions w)
      (fun out ↦ out = .fractions ⟨weights w.num, fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩) := by
  let X := Σ n, Fractions n
  let size := fun i : X ↦ i.1
  let src := fun i : X ↦ Value.fractions i.2
  let dst := fun i : X ↦ Value.fractions ⟨weights i.2.num, fun _ ↦ 1, fun _ ↦ Nat.one_pos⟩
  have hn : Time size size := Small.base
  have r := (hn.add hn).add (.const 1)
  have words : Time size (fun i ↦ (src i).words) := by
    simp only [src, Value.fractions, Value.words, Value.integerVector, Value.rats_words]
    exact (r.add r).add (.const 1)
  let F := make size src words
  have arg : Act F src := Act.arg _ rfl
  suffices a : Act F dst by
    obtain ⟨q, d, e, run⟩ := Act.finish (N := size) (src := src) (h := words)
      (accept := fun i out ↦ out = dst i) a (fun _ ↦ rfl)
    exact ⟨q, d, e, fun {n} w ↦ run ⟨n, w⟩⟩
  refine arg.fst.len.byZero ?_ ?_
  · refine actCongr (actOn arg (fun i ↦ i.1 = 0)) fun i ↦ ?_
    have hd : i.val.2.den = fun _ ↦ 1 := by
      funext j
      have := j.isLt
      have := i.property
      omega
    simp only [src, dst, Value.fractions, weights, i.property, ite_true, hd]
  have a := actOn arg (fun i ↦ i.1 ≠ 0)
  have hp (i : {i : X // i.1 ≠ 0}) : 0 < i.val.1 := Nat.pos_of_ne_zero i.property
  refine mapAct (seedOfFractions a hp) a.fst fun D hw ↦ ?_
  have u := roundCode hw (hw.len.add (.one D)) hp (fun _ ↦ Nat.succ_pos _)
  refine Run.both (Q := fun _ _ ↦ True) (u.congr fun i ↦ ?_) ?_
  · simp only [weights, ite_eq_right i.property]
  · exact hw.len.vec fun H _ _ ↦ (Run.oneQ H).congr fun _ ↦ by simp

theorem compressedCostAct (arg : Act E (fun i ↦ .fractions (J i).c)) :
    Act E (fun i ↦ .fractions (compress (J i)).c) := by
  obtain ⟨q, d, e, run⟩ := weightsRuns
  obtain ⟨_, h, ok⟩ := subroutine arg (indexBound arg.fst.len) fun i ↦ run (J i).c
  exact actCongr h ok

/-- Assemble the whole query, paying for each copied component. -/
theorem compressAct (arg : Act E (fun i ↦ (J i).input)) :
    Act E (fun i ↦ (compress (J i)).input) :=
  arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair
    (arg.snd.snd.snd.snd.fst.pair (compressedCostAct (J := J) arg.snd.snd.snd.snd.snd)))))

/-- A single oracle-free program for all dimensions, even when there
are no columns. The numerical guarantee requires integral costs. -/
theorem compressRuns :
    ∃ (q : ICode) (d e : ℕ), ∀ K : Center.Data, Runs q d e K.size K.input
      (fun out ↦ out = (compress K).input) := by
  let F := make Center.Data.size Center.Data.input centerInputWords
  have arg : Act F Center.Data.input := Act.arg _ rfl
  exact Act.finish (N := Center.Data.size) (src := Center.Data.input) (h := centerInputWords)
    (compressAct (J := id) arg) (fun _ ↦ rfl)

end GroupOptimization.GeneralDeltaIP.Pricing
