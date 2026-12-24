import TrimodularIP.Timing.EmptyCost
import TrimodularIP.Timing.TargetSeed
import TrimodularIP.Timing.ZeroOutput

/-!
# Standalone TU programs on the original arrays, including empty dimensions

The two variants of (tu-label) use costs on variables and on rows,
respectively. In either case the length of the cost array can be zero.
When it is empty the target either supplies a nonzero rational register
or makes the zero point immediately optimal.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Label

open Matrix Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Program
open scoped Classical

/-- A literal-free start shared by both TU programs. k counts cost
coefficients, while n always counts the output coordinates. -/
theorem startLabel {Ω : Type} {E : Env Ω} {n K k : Ω → ℕ} {t : Ω → ℤ}
    {w : ∀ i, Fractions (k i)} {x : Ω → Value} {ok : Ω → Value → Prop}
    (arg : Act E x)
    (hn : Act E (fun i ↦ .idx (n i))) (hk : Act E (fun i ↦ .idx (K i)))
    (ht : Act E (fun i ↦ .rat (t i))) (hw : Act E (fun i ↦ .fractions (w i)))
    (hp : ∀ i, 0 < K i)
    (zero : ∀ i, k i = 0 → t i = 0 → ok i (.ipAnswer (IP.Answer.optimal (0 : Vec ℤ (n i)))))
    (run : ∀ {S : Type} {D : Env S} (π : S → Ω),
      Act D (fun _ ↦ Seed.seed true) → Act D (fun i ↦ x (π i)) →
      Computes D (fun i ↦ ok (π i))) :
    Computes E ok := by
  let empty := fun i ↦ k i = 0
  refine branchAct hw.fst.len.empty ?_ ?_
  · let R := fun i : {i // empty i} ↦ t i.val = 0
    refine branchAct (zeroTargetTest (t := fun i ↦ t i.val) (actOn ht empty)) ?_ ?_
    · have hz : Act ((E.on empty).on R) (fun _ ↦ .rat 0) :=
        actCongr (actOn (actOn ht empty) R) fun i ↦ by
          rw [show t i.val.val = 0 from i.property, Int.cast_zero]
      have out := zeroOutput (actOn (actOn hn empty) R) hz
      exact ⟨_,out,fun i ↦ zero _ i.val.property i.property⟩
    let N := fun i ↦ ¬ R i
    have u := seedOfTarget (t := fun i ↦ t i.val.val) (actOn (actOn hk empty) N)
      (actOn (actOn ht empty) N) (fun i ↦ hp i.val.val) (fun i ↦ i.property)
    exact run (fun i ↦ i.val.val) u (actOn (actOn arg empty) N)
  let P := fun i ↦ ¬ empty i
  have u := seedOfFractions (w := fun i : {i // P i} ↦ w i.val) (actOn hw P)
    (fun i ↦ Nat.pos_of_ne_zero i.property)
  exact run Subtype.val u (actOn arg P)

/-- The row and variable variants have the same determinant and modulus promises. -/
structure LabelTask (arity : ℕ → ℕ → ℕ) where
  m : ℕ
  n : ℕ
  K : ℕ
  P : Label (Fin m) n
  c : Fractions (arity m n)
  orders : K = 2 ∨ K = 3
  modulus : P.modulus = (K : ℤ)
  tu : TotallyUnimodular P.D

/-- Equation (tu-label) with an arbitrary rational cost on the variables.
The result includes unboundedness, with a feasible point and direction. -/
theorem timedDirectAll :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n K : ℕ} (P : Label (Fin m) n) (c : Fractions n),
      (K = 2 ∨ K = 3) → P.modulus = (K : ℤ) → TotallyUnimodular P.D →
      Runs q d e (m+n) (P.directInput c K) (P.directAccepts c) := by
  let S := LabelTask (fun _ n ↦ n)
  let N := fun i : S ↦ i.m + i.n
  let src := fun i : S ↦ i.P.directInput i.c i.K
  have h : Time N (fun i ↦ (src i).words) :=
    directWords (fun i : S ↦ i.P) (fun i ↦ i.c) (fun i ↦ i.orders)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have r : Computes D (fun i ↦ i.P.directAccepts i.c) := by
    refine startLabel (w := fun i : S ↦ i.c) (t := fun i ↦ i.P.target)
      a a.snd.snd.snd.fst.len a.fst a.snd.snd.snd.snd.fst a.snd.snd.snd.snd.snd
      (fun i ↦ by have := i.orders; omega) (fun i ↦ zeroDirect i.P i.c) ?_
    intro U D' π u arg
    exact directAct (P := fun i ↦ (π i).P) (w := fun i ↦ (π i).c) u arg
      (fun i ↦ (π i).orders) (fun i ↦ (π i).modulus) (fun i ↦ (π i).tu)
  obtain ⟨_,hz,ok⟩ := r
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ i.P.directAccepts i.c) hz ok
  exact ⟨q,d,e,fun {m n K} P c ho hm ht ↦ run ⟨m,n,K,P,c,ho,hm,ht⟩⟩

/-- The position-price version uses the same start and the two-outcome
contract, including the tie-break by minimum weight. -/
theorem timedLabelAll :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n K : ℕ} (P : Label (Fin m) n) (c : Fractions m),
      (K = 2 ∨ K = 3) → P.modulus = (K : ℤ) → TotallyUnimodular P.D →
      Runs q d e (m+n) (P.input c K) (P.accepts c) := by
  let S := LabelTask (fun m _ ↦ m)
  let N := fun i : S ↦ i.m + i.n
  let src := fun i : S ↦ i.P.input i.c i.K
  have h : Time N (fun i ↦ (src i).words) :=
    rawWords (fun i : S ↦ i.P) (fun i ↦ i.c) (fun i ↦ i.orders)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have r : Computes D (fun i ↦ i.P.accepts i.c) := by
    refine startLabel (w := fun i : S ↦ i.c) (t := fun i ↦ i.P.target)
      a a.snd.snd.snd.fst.len a.fst a.snd.snd.snd.snd.fst a.snd.snd.snd.snd.snd
      (fun i ↦ by have := i.orders; omega) (fun i ↦ zeroPrice i.P i.c) ?_
    intro U D' π u arg
    exact optimizeAct (P := fun i ↦ (π i).P) (c := fun i ↦ (π i).c) u arg
      (fun i ↦ (π i).orders) (fun i ↦ (π i).modulus) (fun i ↦ (π i).tu)
  obtain ⟨_,hz,ok⟩ := r
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ i.P.accepts i.c) hz ok
  exact ⟨q,d,e,fun {m n K} P c ho hm ht ↦ run ⟨m,n,K,P,c,ho,hm,ht⟩⟩

end GroupOptimization.TrimodularIP.Label
