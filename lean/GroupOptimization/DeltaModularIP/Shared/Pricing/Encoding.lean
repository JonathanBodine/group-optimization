import GroupOptimization.DeltaModularIP.Shared.Pivot.Encoding
import GroupOptimization.DeltaModularIP.Shared.Window.Continue

/-!
# The one-query branch

The output table is chosen from a run of the quotient program before
the reply is supplied. The postprocessor needs only the pivot, window
and reply. Its correctness is independent of the table numbering.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program
open scoped Classical

variable {Δ a : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {Q : ∀ i, Window.Query (I i) Δ}

theorem active (arg : Act E (fun i ↦ (I i).input))
    (q : Act E (fun i ↦ (Q i).input)) (hI : ∀ i, (I i).Promised Δ)
    (ha : ∀ i, d₂ (I i).kernel ≤ a) (hn : ∀ i, 0 < (I i).n)
    (hq : ∀ i, (Q i).Valid) :
    Once Δ a E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  let F := fun i ↦ Pivot.data (hI i)
  have hF : ∀ i, (F i).Valid Δ := fun i ↦ Pivot.valid (hI i)
  have u := Program.seedOfFull (I := I) arg (fun i ↦ (hI i).1) hn
  have fp := Pivot.matrixAct (I := I) u arg.fst hI
  have n := arg.snd.snd.len
  obtain ⟨R, t, ht⟩ := Pivot.Data.tableAct (F := F) u n fp hF
  let J := fun i ↦ (F i).binary (R i) (Q i)
  have valid : ∀ i, Eligible Δ Δ a (J i) := fun i ↦
    (F i).binary_eligible (hF i) (ht i) (hI i) (ha i) (Q i)
  have msg := Pivot.Data.binaryAct (Q := Q) (R := R) (F := F) u fp hF t q
  have budget := Pivot.Data.binaryTime (F := F) (R := R) (Q := Q)
    (indexBound arg.fst.len) (indexBound n) hF ht hq
  refine Once.active (J := fun i ↦ compress (J i)) (compressAct (J := J) msg)
    (fun i ↦ (valid i).compress) (compressTime (J := J) budget) ?_
  intro Ξ D π access v rv hv
  obtain ⟨_, hout, ok⟩ := Pivot.Data.restoreAct
    (F := fun j ↦ F (π j)) (R := fun j ↦ R (π j)) (Q := fun j ↦ Q (π j))
    (access.act u) (access.act fp) (fun j ↦ hF (π j)) (fun j ↦ ht (π j))
    (access.act q) (fun j ↦ hq (π j)) (fun j ↦ valid (π j)) rv hv
  choose x enc best using ok
  have src := (access.act n).pair ((actCongr hout enc).pair (access.act q.snd.fst))
  have sol := mapAct (access.act u) src fun _ input ↦
    Window.Query.recoverCode (Q := fun j ↦ Q (π j)) (a := x)
      input.fst input.snd.fst input.snd.snd
  exact ⟨_, sol, fun j ↦ ⟨_, rfl, (hq (π j)).correct (best j)⟩⟩

/-- No binary request is made if preprocessing has already decided the input. -/
theorem reductionPlan (hΔ : 1 ≤ Δ) (arg : Act E (fun i ↦ (I i).input))
    (hI : ∀ i, (I i).Promised Δ) (ha : ∀ i, d₂ (I i).kernel ≤ a) :
    Once Δ a E (fun i out ↦ ∃ z, out = .ipAnswer z ∧ (I i).Correct z) := by
  obtain ⟨x,hx,hp⟩ := Window.compute (I := I) hΔ arg hI
  choose y eq cont done using fun i ↦ Window.splitReply (hp i)
  have out := actCongr hx eq
  let C := fun i ↦ Window.hasBox (x i)
  refine Once.branch (C := C) out.fst ?_ ?_
  · choose Q enc valid hn using fun i : {i // C i} ↦ cont i.val i.property
    exact active (Q := Q) (actOn arg C) (actCongr (actOn out.snd C) enc)
      (fun i ↦ hI i.val) (fun i ↦ ha i.val) hn valid
  exact Once.pure (actOn arg.fst.len (fun i ↦ ¬ C i))
    ⟨_,actOn out.snd (fun i ↦ ¬ C i),fun i ↦ done i.val i.property⟩

end GroupOptimization.DeltaModularIP.Shared.Pricing

end

/-!
# Uniform reduction to one short labelled binary query

This implements the optimization reduction with the pivot variant. Both size bounds are Δ. The
reduction itself uses no algorithm for the comparison space or pricing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Pricing

theorem shortReductionAt {Δ : ℕ} (hΔ : 1 ≤ Δ) (a : ℕ) : ShortReductionAt Δ a :=
  shortReduction_of_once fun {_ _ I} ↦ reductionPlan (I := I) hΔ

theorem shortReduction :
    open Polyhedra IP GroupConstrainedIP GroupSFM.Machine in
    ∀ Δ : ℕ, 1 ≤ Δ → ∀ a : ℕ, ShortReductionAt Δ a :=
  fun _ hΔ a ↦ shortReductionAt hΔ a

/-- A solver on the diagonal parameter values suffices. -/
theorem promised {D a : ℕ} (hD : 1 ≤ D) (solve : BinarySolverAt D D a) :
    DistanceSolverAt D a :=
  (shortReductionAt hD a).compose solve

theorem distanceSolver (solve : BinarySolver) : DistanceSolver :=
  distanceSolver_of_binary shortReduction solve

end GroupOptimization.DeltaModularIP.Shared.Pricing

/-! # Pricing with an explicit TU comparison in the equation interface -/

