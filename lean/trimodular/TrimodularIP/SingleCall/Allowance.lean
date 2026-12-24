import TrimodularIP.SingleCall.Reduction
import TrimodularIP.SingleCall.Measured
import TrimodularIP.RecoveryCode.Empty

/-! # Computing a width allowance from the two original dimensions

Proposition 2.3 bounds the width of one short request as a function of
the original dimensions. The caller can compute that polynomial using
the lengths of the input arrays. It needs no register-width operation.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.SingleCall

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

/-- A bound obtained by the time analysis can also be evaluated in the code
when the time parameter is a sum of two input lengths. -/
theorem allowanceCode {Ω : Type} {E : Env Ω} {u v : Ω → ℕ}
    (hu : Act E (fun _ ↦ Seed.seed true))
    (a : Act E (fun i ↦ .idx (u i))) (b : Act E (fun i ↦ .idx (v i))) (k : ℕ) :
    Act E (fun i ↦ .idx ((u i + v i + 2)^k)) := by
  apply mapAct hu (a.pair b)
  intro D h
  have hd := (h.fst.add h.snd).add (Run.const D 2)
  induction k with
  | zero => exact (Run.one D).congr fun i ↦ by simp
  | succ k ih => exact (ih.mul hd).congr fun i ↦ by rw [pow_succ]

/-- Solve one active query. Both input dimensions are still available
to the solver, even if lineality removal lowered the column count. -/
theorem byAllowance
    (program : ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n),
      (overQ X.Q).rank = n → RankMinors X.Q 3 → ∀ W, (X.encoded w).width ≤ W →
      Runs q d e (m + n + W) (.pair (.idx W) (X.encoded w)) (X.reply w))
    (C : Input → Prop) (x : {i // C i} → Query)
    (input : Act (initial.on C) (fun i ↦ (x i).X.encoded (x i).w))
    (valid : ∀ i, fits (limit i.val) (some (x i)))
    (dim : Time (initial.on C).N
      (fun i ↦ (x i).m + (x i).n + ((x i).X.encoded (x i).w).width)) :
    Computes (initial.on C) (fun i ↦ (x i).X.reply (x i).w) := by
  let Z := fun i ↦ (x i).n = 0
  refine branchAct (C := Z) input.snd.snd.snd.len.empty ?_ ?_
  · exact UnitBox.Recovery.emptyCode (Ω := {i // Z i}) (X := fun i ↦ (x i.val).X) (w := fun i ↦ (x i.val).w)
      (actOn input Z) (fun i ↦ i.property)
  let P := fun i ↦ ¬ Z i
  let pos := Subtype.val (p := P)
  have arg := actOn input P
  have hx (i : {i // P i}) : (x (pos i)).X.Admissible :=
    ⟨Short.full_of_rank (valid (pos i)).2.2.1,
      Short.minors_of_rank (valid (pos i)).2.2.2 (valid (pos i)).2.2.1⟩
  have seed := UnitBox.Recovery.seedOfBox (w := fun i ↦ (x (pos i)).w) hx
    (fun i ↦ Nat.pos_of_ne_zero i.property) arg
  have initialArg : Act initial source := Act.arg _ rfl
  have origin := actOn (actOn initialArg C) P
  obtain ⟨k,hk⟩ := dim.bound
  let W := fun i ↦ (size (pos i).val + 2)^k
  have fuel : Act ((initial.on C).on P) (fun i ↦ .idx (W i)) :=
    allowanceCode seed origin.fst.len origin.snd.snd.fst.len k
  have hdim : Time ((initial.on C).on P).N
      (fun i ↦ (x (pos i)).m + (x (pos i)).n) :=
    (dim.pull pos).mono fun _ ↦ Nat.le_add_right ..
  have hw (i) : ((x (pos i)).X.encoded (x (pos i)).w).width ≤ W i :=
    (Nat.le_add_left ..).trans (hk (pos i))
  obtain ⟨q,d,e,run⟩ := program
  exact subroutine (fuel.pair arg) (hdim.add (indexBound fuel)) fun i ↦
    run _ _ (valid (pos i)).2.2.1 (valid (pos i)).2.2.2 (W i) (hw i)

end GroupOptimization.TrimodularIP.SingleCall
