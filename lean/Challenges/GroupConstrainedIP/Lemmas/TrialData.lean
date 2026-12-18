import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.PrefixData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open OrderedRow

variable {n k : ℕ}

namespace Trial

/-- Lemma G.1. A normalized list and the moduli of Section 10.2.1. The coordinate
box stays in I. The trial never replaces it by a box computed using a height promise. -/
structure Data (n : ℕ) where
  r : ℕ
  rows : Fin r → OrderedRow n
  M : Fin r → ℕ

/-- Claim 10.A, Appendix G.1. Clear a column basis of the preceding equations and
scale the new pivot to one, carrying the target along. The resulting equation is
equivalent to the next original equation on the preceding affine solution set. -/
def RowPivot {p : ℕ} (T : Mat ℤ p n) (b : Vec ℤ p) (w : Fin k → OrderedRow n) (i : Fin k)
    (v : Vec ℚ n) (t : ℚ) :=
  let A := overQ (H T w i.val i.isLt.le)
  (∃ B : Finset (Fin n), B.card = A.rank ∧ LinearIndepOn ℚ A.col B ∧
    ∀ a ∈ B, v a = 0) ∧ (∃ e, v e = 1) ∧
  ∀ x, PrefixSolution T b w i.val x →
    (v ⬝ᵥ x = t ↔ PrefixSolution T b w (i.val+1) x)

/-- Lemma G.1 applies the pivot of Claim 10.A to a retained row of the supplied instance. -/
def Pivot (I : Center.Data) (w : Fin k → OrderedRow I.n) (i : Fin k)
    (v : Vec ℚ I.n) (t : ℚ) :=
  RowPivot I.sys.T I.sys.b w i v t

/-- Claim 10.A and Lemma G.1. Try multipliers 1 through D. At the first one clearing
the row, the coefficients must fit within D and the new target must be integral. -/
def Normalize (v : Vec ℚ n) (t : ℚ) (D : ℕ) (w : OrderedRow n) :=
  let clears := fun d : ℕ ↦ 0 < d ∧ ∃ z, (d : ℚ) • v = intVec ℚ z
  ∃ d, IsLeast {a | clears a} d ∧ d ≤ D ∧ (d : ℚ) • v = intVec ℚ w.w ∧
    (∀ a, (w.w a).natAbs ≤ D) ∧ w.den = 1 ∧ (d : ℚ) * t = w.num

/-- Lemma G.1. Empty intervals, inconsistent equations and a failed normalization
of a retained row stop the trial. A dependent row already follows from the prefix. -/
def Stop (I : Center.Data) (w : Fin k → OrderedRow I.n) (D : ℕ) :=
  (∃ a l u, I.sys.lower a = some l ∧ I.sys.upper a = some u ∧ u < l) ∨
  (¬∃ x, PrefixSolution I.sys.T I.sys.b w k x) ∨
  ∃ i v t, Pivot I w i v t ∧
    (∃ x, PrefixSolution I.sys.T I.sys.b w i.val x ∧
      ¬PrefixSolution I.sys.T I.sys.b w (i.val+1) x) ∧
    ¬∃ row, Normalize v t D row

/-- Lemma G.1. Retain independent equations in order. Each original prefix gives
the same rational equations after normalization, allowing redundant rows of T.
Check integral targets and the entry bound D, without testing the height promise. -/
def Prepared (I : Center.Data) (w : Fin k → OrderedRow I.n) (D : ℕ) (A : Data I.n) :=
  (∃ x, PrefixSolution I.sys.T I.sys.b w k x) ∧
  Moduli D I.L.m A.M ∧
  ∃ f : Fin A.r ↪o Fin k,
  (∀ i, ∃ v t, Pivot I w (f i) v t ∧ Normalize v t D (A.rows i)) ∧
  ∀ j ≤ k,
    let t := (Finset.univ.filter fun i ↦ (f i).val < j).card
    (∀ x, PrefixSolution I.sys.T I.sys.b w j x ↔
      PrefixSolution I.sys.T I.sys.b A.rows t x) ∧
    ∃ ht : t ≤ A.r, (overQ (H I.sys.T A.rows t ht)).rank =
      (overQ I.sys.T).rank + t

/-- Lemma G.1. Verify membership in Xᵢ by testing the supplied box, TU equations,
original label, normalized equations and the remaining congruences. -/
def AtStage (I : Center.Data) (A : Data I.n) (i : ℕ) (x : Vec ℤ I.n) :=
  I.problem.Feasible x ∧ ∀ j, let w := A.rows j
    if j.val < i then w.w ⬝ᵥ x = w.num else w.w ⬝ᵥ x ≡ w.num [ZMOD (A.M j : ℤ)]

/-- Lemma G.1. Check the original equations with their original denominators at exit. -/
def Original (I : Center.Data) (w : Fin k → OrderedRow I.n) (x : Vec ℤ I.n) :=
  I.problem.Feasible x ∧ ∀ i, ((w i).den : ℤ) * ((w i).w ⬝ᵥ x) = (w i).num

/-- Section 10.2.2 in Lemma G.1. A suspended invocation stores its stage, incoming
integral cost, number of calls already made and bracket. The empty list requests the
low extreme, [x] the high extreme, and [x,y] the secant minimizer. -/
structure Frame (n : ℕ) where
  stage : ℕ
  c : Vec ℤ n
  calls : ℕ
  ends : List (Vec ℤ n)

/-- Lemma G.1. The top invocation comes first. A pending point is checked before
the next step can consume it. An empty stack with a point is the completed trial. -/
structure State (n : ℕ) where
  stack : List (Frame n)
  point : Option (Vec ℤ n)

/-- Equation (2.1) in Lemma G.1. Apply the distinguishing objective afresh on entry,
omitting the constant involving the lower ends. -/
def digits (width c : Vec ℤ n) : Vec ℤ n :=
  let b₀ := 2 + ∑ a, width a
  fun a ↦ b₀^n * c a + b₀^a.val

/-- Section 10.2.2 in Lemma G.1. Compute the cost of the next recursive call.
The two extreme queries use K greater than the cost range. The third clears
the secant slope by the positive gap. -/
def query (width c w : Vec ℤ n) : List (Vec ℤ n) → Option (Vec ℤ n)
  | [] => some (c + (1 + ∑ a, |c a| * width a) • w)
  | [_] => some (c - (1 + ∑ a, |c a| * width a) • w)
  | [x,y] =>
    let gap := w ⬝ᵥ y - w ⬝ᵥ x
    if 0 < gap then some (gap • c - (c ⬝ᵥ y - c ⬝ᵥ x) • w) else none
  | _ => none

/-- Lemma G.1. A bracket update either narrows the search, returns a point to
the caller, or stops all invocations without a point. -/
inductive Update (n : ℕ) where
  | keep (ends : List (Vec ℤ n))
  | give (x : Vec ℤ n)
  | stop

/-- Lemma G.1. Interpolate at the target only across a positive gap with exact
division in every coordinate. The returned vector still has to pass verification. -/
def interpolateAt (s : Vec ℤ n → ℤ) (t : ℤ) (x y : Vec ℤ n) : Update n :=
  let gap := s y - s x
  let v := (s y - t) • x + (t - s x) • y
  if 0 < gap ∧ ∀ a, gap ∣ v a then .give (fun a ↦ v a / gap) else .stop

/-- Lemma G.1. A strict improvement below the secant must shrink the bracket.
If there is no strict improvement, interpolate between the endpoints. -/
def secantStep (s : Vec ℤ n → ℤ) (t : ℤ) (c x y z : Vec ℤ n) : Update n :=
  let gap := s y - s x
  if gap ≤ 0 then .stop else
  if gap * (c ⬝ᵥ z - c ⬝ᵥ x) < (c ⬝ᵥ y - c ⬝ᵥ x) * (s z - s x) then
    if s x < s z ∧ s z < s y then
      if s z < t then .keep [z,y] else .keep [x,z]
    else .stop
  else interpolateAt s t x y

/-- Lemma G.1. A hit returns immediately. Otherwise the first two replies must
bracket the target, and a subsequent reply is tested against their secant. -/
def bracketStep (w : OrderedRow n) (c z : Vec ℤ n) (ends : List (Vec ℤ n)) : Update n :=
  let s := fun x ↦ w.w ⬝ᵥ x
  if s z = w.num then .give z else
  match ends with
  | [] => if s z < w.num then .keep [z] else .stop
  | [x] => if w.num < s z then .keep [x,z] else .stop
  | [x,y] => secantStep s w.num c x y z
  | _ => .stop

/-- Lemma G.1. Consume a verified child answer and propagate failure to the whole stack. -/
def resume (w : OrderedRow n) (c : Vec ℤ n) (f : Frame n)
    (rest : List (Frame n)) (z : Vec ℤ n) : Option (State n) :=
  match bracketStep w c z f.ends with
  | .give x => some ⟨rest, some x⟩
  | .keep ends => some ⟨{f with ends} :: rest, none⟩
  | .stop => none

/-- Lemma G.1. At stage zero minimize the distinguishing cost with the enlarged label.
An infeasible base system stops the trial. -/
def BaseStep (I : Center.Data) (A : Data I.n) (c : Vec ℤ I.n) (rest : List (Frame I.n))
    (after : Option (State I.n)) :=
  let F := AtStage I A 0
  (after = none ∧ ¬∃ x, F x) ∨
    ∃ x, after = some ⟨rest, some x⟩ ∧ F x ∧ ∀ y, F y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Lemma G.1. Send the next query to stage i and suspend the parent frame. Stop
on a failed query or after the prescribed number of calls from this frame. -/
def Descend (i D R : ℕ) (width c : Vec ℤ n) (w : OrderedRow n)
    (f : Frame n) (rest : List (Frame n)) : Option (State n) :=
  if f.calls < n * D * R + 2 then
    (query width c w.w f.ends).map fun cost ↦
      ⟨⟨i,cost,0,[]⟩ :: { f with calls := f.calls+1 } :: rest, none⟩
  else none

/-- Lemma G.1. A single transition of Section 10.2.2. At stage zero optimize the
TU system with the enlarged label. At a higher stage descend by one with the prescribed
cost or resume on a checked reply. The call cap NDR + 2 applies to each frame.
Stopped and completed trials idle for the remaining loop iterations. -/
def Step (I : Center.Data) (A : Data I.n) (D R : ℕ) (width : Vec ℤ I.n)
    (before after : Option (State I.n)) : Prop :=
  match before with
  | none => after = none
  | some ⟨[],_⟩ => after = before
  | some ⟨f :: rest, point⟩ =>
    let c := digits width f.c
    if f.stage = 0 then BaseStep I A c rest after
    else ∃ i : Fin A.r, f.stage = i.val+1 ∧
      match point with
      | some z => after = resume (A.rows i) c f rest z
      | none => after = Descend i.val D R width c (A.rows i) f rest

/-- Lemma G.1. A point sent back to stage i+1 must satisfy Xᵢ. At the top level
check the final normalized system and the original instance as well. -/
def checkPoint (I : Center.Data) (w : Fin k → OrderedRow I.n) (A : Data I.n) :
    Option (State I.n) → Option (State I.n)
  | some ⟨[], some x⟩ =>
    if AtStage I A A.r x ∧ Original I w x then some ⟨[], some x⟩ else none
  | some ⟨f :: rest, some x⟩ =>
    if AtStage I A (f.stage-1) x then some ⟨f :: rest, some x⟩ else none
  | s => s

/-- Lemma G.1. Clear the objective by multiplying numerator i by all denominators
except the i-th, which cancels against the common product. -/
def clearedObjective (c : Fractions n) : Vec ℤ n :=
  fun i ↦ c.num i * ∏ j, if j = i then 1 else (c.den j : ℤ)

/-- Lemma G.1. Start at the last normalized stage with no calls, bracket or pending reply. -/
def initialStack (I : Center.Data) (A : Data I.n) : State I.n :=
  ⟨[⟨A.r,clearedObjective I.c,0,[]⟩],none⟩

/-! ### Mathematical trial in Lemma G.1 -/

/-- Lemma G.1. Prepare a nonempty box and a normalized system, or stop immediately.
The finite-box hypothesis supplies both endpoints for the width calculation. -/
def Start (I : Center.Data) (w : Fin k → OrderedRow I.n) (D : ℕ) (A : Data I.n)
    (width : Vec ℤ I.n) (first : Option (State I.n)) :=
  (0 ≤ width ∧ Prepared I w D A ∧ first = some (initialStack I A)) ∨
  (Stop I w D ∧ first = none)

/-- Lemma G.1. Each guarded recursive step produces a raw return. Check its point
before the next invocation can use it, including at the last return. -/
def CheckedSteps (I : Center.Data) (w : Fin k → OrderedRow I.n) (D R : ℕ) (A : Data I.n)
    (width : Vec ℤ I.n) (N : ℕ) (state raw : ℕ → Option (State I.n)) :=
  ∀ i < N, Step I A D R width (state i) (raw i) ∧
    state (i+1) = checkPoint I w A (raw i)

/-- Lemma G.1. Prepare, recurse with guards and verify every return, then extract
the point from the empty stack or report failure. Every point is feasible.
The prefix bounds guarantee optimality or justify failure as infeasibility. -/
def Specification (I : Center.Data) (w : Fin k → OrderedRow I.n) (D R : ℕ) (A : Data I.n)
    (N : ℕ) (state raw : ℕ → Option (State I.n)) (ans : Option (Vec ℤ I.n)) :=
  let width := fun a ↦ (I.sys.upper a).getD 0 - (I.sys.lower a).getD 0
  Start I w D A width (state 0) ∧
  CheckedSteps I w D R A width N state raw ∧
  state N = ans.map (fun x ↦ State.mk [] (some x)) ∧
  TrialGuarantee (PrefixBounds I.sys.T w D) (Original I w) (evaluate I.c.val) ans

/-! ### Machine realization of the trial -/

/-- Lemma G.1. Supply the entire instance, width index and list of ordered equations. -/
def trialInput (I : Center.Data) (w : Fin k → OrderedRow I.n) (R : ℕ) : Value :=
  .pair I.input (.pair (.idx R) (.vec k fun i ↦ (w i).input))

/-- Lemma G.1. Encode the stack and its pending point. The outer false flag means
the trial has stopped without a point. A separate presence bit distinguishes a pending
empty vector from a missing point. The check receives the full original input too. -/
def tape (input : Value) (A : Data n) (s : Option (State n)) : Value :=
  let frame := fun f : Frame n ↦ Value.pair (.idx f.stage) (.pair (.integerVector f.c)
    (.pair (.idx f.calls) (.ofList .integerVector f.ends)))
  let data := Value.vec A.r fun i ↦ .pair (A.rows i).input (.idx (A.M i))
  match s with
  -- A stopped trial has no frame or point. The second false bit is padding.
  | none => .pair (.bit false) (.bit false)
  | some t =>
    -- The last pair stores the frame vector (top first) and the flagged pending point.
    let point := Value.pair (.bit t.point.isSome) (.ofList .integerVector t.point.toList)
    .pair (.bit true) (.pair input (.pair data (.pair (.ofList frame t.stack) point)))

/-- Lemma G.1. Each iteration executes the verifier immediately after advancing,
before returning the accumulator to the loop. All five components use IExec. -/
structure Program where
  count : ICode
  init : ICode
  advance : ICode
  verify : ICode
  finish : ICode

/-- Lemma G.1. The complete machine run charges the guards and the recursion. -/
def Program.code (q : Program) :=
  (ICode.loop q.count q.init (q.advance.comp q.verify)).comp q.finish

/-- Lemma G.1. A verification site is a pending return of this execution. Keep
its caller stack and normalized equations fixed and vary the candidate arbitrarily.
This tests infeasible vectors too. An empty caller stack requires the final check. -/
def ChecksCandidates (q : Program) (d e : ℕ) (I : Center.Data) (w : Fin k → OrderedRow I.n)
    (A : Data I.n) (input : Value) (raw : Option (State I.n)) :=
  ∀ stack z, raw = some ⟨stack, some z⟩ → ∀ x : Vec ℤ I.n,
    let candidate := some (State.mk stack (some x))
    let src := tape input A candidate
    Runs q.verify d e src.words src fun out ↦
      out = tape input A (checkPoint I w A candidate)

/-- Lemma G.1. The loop body receives the input, iteration index and previous
accumulator. Advance and verify on the actual tapes before any reuse. -/
def Transition (q : Program) (A : Data n) (input : Value) (i : ℕ)
    (before raw next : Option (State n)) :=
  let args := Value.pair input (.pair (.idx i) (tape input A before))
  (∃ t, IExec q.advance args t (tape input A raw)) ∧
    ∃ t, IExec q.verify (tape input A raw) t (tape input A next)

/-- Lemma G.1. The five parts of Program.code realize one trial. In Specification,
count gives N and init encodes the Start state. At step i, Transition runs advance
to produce raw i, then verify to produce state (i+1), exactly as in CheckedSteps.
ChecksCandidates also tests verify on arbitrary points at each pending return.
In Run below, finish reads the final state and writes this same ans as a vector
or the failure bit. Runs charges the whole computation, including finish. -/
def Execution (q : Program) (d e : ℕ) (I : Center.Data) (w : Fin k → OrderedRow I.n)
    (D R : ℕ) (input : Value) (ans : Option (Vec ℤ I.n)) :=
  ∃ (A : Data I.n) (N : ℕ) (state raw : ℕ → Option (State I.n)) (a b : Cost),
    Specification I w D R A N state raw ans ∧
    IExec q.count input a (.idx N) ∧ IExec q.init input b (tape input A (state 0)) ∧
    ∀ i < N, Transition q A input i (state i) (raw i) (state (i+1)) ∧
      ChecksCandidates q d e I w A input (raw i)

/-- Lemma G.1 and Claim 15.C. Charge the whole program, including final extraction.
Its output encodes the answer of the specified trial. A false bit reports failure. -/
def Run (q : Program) (d e : ℕ) (I : Center.Data) (w : Fin k → OrderedRow I.n)
    (D R : ℕ) (ans : Option (Vec ℤ I.n)) :=
  let input := trialInput I w R
  Runs q.code d e (I.size+k+R) input fun out ↦
    out = (ans.map Value.integerVector).getD (.bit false) ∧
    Execution q d e I w D R input ans

end Trial

end GroupOptimization.GroupConstrainedIP
