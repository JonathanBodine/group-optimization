import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Instances
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Splitting
import GroupOptimization.RAM.Determinism
import TrimodularChallenges.Main
import TrimodularIP.Contract.Encoding
import TrimodularIP.Program
import TrimodularIP.SearchCode.Compose

/-! # Solver interfaces for interchangeable promises -/

namespace GroupOptimization.DeltaModularIP.Shared

open GroupConstrainedIP GroupSFM.Machine

/-- One program on a promised class of integer instances. Membership in the
class may be a mathematical property for which no test is available. -/
def SolvesOn (P : Instance → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, P I →
    Solves q d e (I.m + I.n) I.input I.Correct

/-- The same convention with the rational input format of the trimodular paper. -/
def SolvesRationalOn (P : TrimodularIP.Instance → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : TrimodularIP.Instance, P I →
    Solves q d e (I.m + I.n) I.input I.Correct

end GroupOptimization.DeltaModularIP.Shared

/-! # Two independent ingredients of the fixed-bound optimization theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix

/-- Rational dependencies of the constraints. Labels are rows of the original
matrix, including redundant and zero rows. -/
def Instance.kernel (I : Instance) : Submodule ℚ (Fin I.m → ℚ) :=
  LinearMap.ker (overQ I.A)ᵀ.mulVecLin

/-- For fixed D and a, neither the
comparison matrix nor a certificate of the distance promise is input. -/
def DistanceSolverAt (D a : ℕ) : Prop :=
  SolvesOn fun I ↦ I.Promised D ∧ d₂ I.kernel ≤ a

/-- The optimization theorem under a bounded regular distance promise. -/
def DistanceSolver : Prop := ∀ D : ℕ, 1 ≤ D → ∀ a : ℕ, DistanceSolverAt D a

end GroupOptimization.DeltaModularIP.Shared

end

/-! # Rational costs and rank-order minors at a fixed determinant bound -/

namespace GroupOptimization.DeltaModularIP.Shared

open IP

/-- The trimodular input and answer conventions at arbitrary Δ. There is no
column independence promise. The objective consists of integer numerators
and positive denominators, which need not be in lowest terms. -/
def RationalAt (Δ : ℕ) : Prop :=
  SolvesRationalOn fun I ↦ RankMinors I.A Δ

end GroupOptimization.DeltaModularIP.Shared

/-! # Integer minimization with rational bounds and costs

The rational-input extension, with the rank-order
minor promise and the oracle-free arithmetic machine of Paper II.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Polyhedra Matrix IP GroupSFM.Machine GroupConstrainedIP

namespace Fractional

/-- Each entry of `b` and `c` is given by an integer numerator and a positive
integer denominator. The arrays may be empty and fractions need not be reduced. -/
structure Instance where
  m : ℕ
  n : ℕ
  A : Mat ℤ m n
  b : Fractions m
  c : Fractions n

namespace Instance

variable (I : Instance)

def input : Value :=
  .pair (.integerMatrix I.A) (.pair (.fractions I.b) (.fractions I.c))

def Feasible (x : Vec ℤ I.n) : Prop :=
  ∀ i, ((I.A *ᵥ x) i : ℚ) ≤ I.b.val i

/-- Infeasibility, a minimizer, or a feasible point and a strictly
decreasing integral recession direction. -/
def Correct : Answer I.n → Prop :=
  Outcome I.Feasible (fun d ↦ I.A *ᵥ d ≤ 0) (evaluate I.c.val)

end Instance

end Fractional

/-- One program for all dimensions and all ranks at the specified bound. -/
def FractionalAt (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ I : Fractional.Instance, RankMinors I.A Δ →
    Solves q d e (I.m + I.n) I.input I.Correct

end GroupOptimization.DeltaModularIP.Shared

/-! # Constructing programs from uniformly bounded machine operations -/

namespace GroupOptimization.DeltaModularIP.Shared

open Polyhedra IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program

theorem SolvesOn.restrict {P Q : Instance → Prop} (h : SolvesOn P) (sub : ∀ I, Q I → P I) :
    SolvesOn Q := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun I hi ↦ run I (sub I hi)⟩

namespace Program

/-- Only the numbers of rows and columns are needed to bound the word count. -/
theorem inputWords :
    Time (fun I : Instance ↦ I.m + I.n) (fun I ↦ I.input.words) := by
  let sz := fun I : Instance ↦ I.m + I.n
  have hm : Time sz Instance.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz Instance.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  simp only [Instance.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add ((rhs.add row).add (.const 1))).add (.const 1)

/-- Compile a uniform procedure on arbitrary input families. Paper II supplies
the simultaneous time and width bounds, and checks that no oracle is used. -/
theorem finish {P : Instance → Prop}
    (solve : ∀ {Ω : Type} {E : Env Ω} {I : Ω → Instance},
      Act E (fun i ↦ (I i).input) → (∀ i, P (I i)) →
      Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a) :
    SolvesOn P := by
  let Ω := {I : Instance // P I}
  let N := fun i : Ω ↦ i.val.m + i.val.n
  let src := fun i : Ω ↦ i.val.input
  have words : Time N (fun i ↦ (src i).words) := inputWords.pull (fun i : Ω ↦ i.val)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,hout,ok⟩ := solve (I := fun i : Ω ↦ i.val) arg (fun i ↦ i.2)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i result ↦ ∃ a, result = .ipAnswer a ∧ i.val.Correct a) hout ok
  exact ⟨q,d,e,fun I h ↦ run ⟨I,h⟩⟩

end Program

end GroupOptimization.DeltaModularIP.Shared

/-! # IP after deleting a bounded-rank set of rows

The promise of Paper II, Theorem 1.5, with the three integer arrays of
`Instance`. Neither a deletion nor a totally unimodular
representation is given to the algorithm.
-/


/-! # Injective input encoding and uniqueness of the returned answer -/


/-! # Reconciling full column minors with Paper II's rank-order promise -/

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Polyhedra IP

variable {I : Instance} {Δ D : ℕ}

theorem Instance.Promised.mono (h : I.Promised Δ) (hΔ : Δ ≤ D) : I.Promised D :=
  ⟨h.1, fun rows ↦ (h.2 rows).trans hΔ⟩

/-- The column ordering is immaterial. This is the arbitrary-bound version of
the permutation step in `TrimodularIP.Short.rank_minors`. -/
theorem Instance.Promised.rankMinors (h : I.Promised Δ) : RankMinors I.A Δ := by
  intro r hr
  have he := hr.trans h.1
  clear hr
  subst r
  intro rows cols
  by_cases hc : Function.Injective cols
  · let σ := Equiv.ofBijective cols (Finite.injective_iff_bijective.mp hc)
    have hd : (I.A.submatrix rows cols).det =
        (Equiv.Perm.sign σ : ℤ) * (I.A.submatrix rows id).det :=
      det_permute' σ (I.A.submatrix rows id)
    rw [hd,Int.natAbs_mul,Int.natAbs_of_isUnit (Units.isUnit _),one_mul]
    exact h.2 rows
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hc
  rw [det_zero_of_column_eq hne (fun k ↦ by simp [hij])]
  exact Nat.zero_le _

theorem Instance.promised_iff_rankMinors :
    I.Promised Δ ↔ (overQ I.A).rank = I.n ∧ RankMinors I.A Δ :=
  ⟨fun h ↦ ⟨h.1,h.rankMinors⟩,fun ⟨hr,h⟩ ↦ ⟨hr,fun rows ↦ h _ hr.symm rows id⟩⟩

/-- A program for the larger bound works verbatim for the smaller promise. -/
theorem SolvableAt.of_le (h : SolvableAt D) (hΔ : Δ ≤ D) : SolvableAt Δ := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun I hi ↦ run I (hi.mono hΔ)⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # Verifying an infeasibility tag by deterministic re-execution -/

namespace GroupOptimization.DeltaModularIP.Shared

open IP GroupSFM.Machine GroupConstrainedIP Matrix Polyhedra

/-- The two bits in Paper II's output for infeasibility are supplied to
the checker as a fixed-size certificate. -/
def certificate (b : Bool × Bool) : Value := .pair (.bit b.1) (.bit b.2)

/-- Project the instance, execute q, and inspect its first output bit.
Reject if that bit or either of the two supplied bits is true. -/
def replayCode (q : ICode) : ICode :=
  let fst := ICode.rational (.prim .fst)
  let snd := ICode.rational (.prim .snd)
  let or := ICode.rational (.prim .or)
  (((fst.comp q).comp fst).pair (snd.comp or)).comp or |>.comp (.rational (.prim .not))

/-- Rerunning the very same solver verifies the certificate within strongly
polynomial bounds. All four possible two-bit messages are covered. -/
def ReplayableAt (Δ : ℕ) : Prop :=
  ∃ (q : ICode) (d e d' e' : ℕ), ∀ I : Instance, I.Promised Δ →
    Solves q d e (I.m + I.n) I.input I.Correct ∧
    ∀ b : Bool × Bool,
      Runs (replayCode q) d' e' (I.m + I.n) (.pair I.input (certificate b)) fun out ↦
        ∃ ok : Bool, out = .bit ok ∧
          (ok = true ↔ b = (false,false) ∧ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b)

end GroupOptimization.DeltaModularIP.Shared

/-! # Uniform computation parameterized by encoded input size -/

namespace GroupOptimization.DeltaModularIP.Shared

open GroupSFM.Machine GroupConstrainedIP

/-- A program on encoded inputs with time and width bounded in words plus bit width. -/
def BitRun {Ω : Type} (x : Ω → Value) (accept : Ω → Value → Prop) :=
  ∃ (q : ICode) (d e : ℕ), ∀ i, Runs q d e ((x i).words + (x i).width) (x i) (accept i)

def BitData {Ω : Type} (x y : Ω → Value) := BitRun x (fun i v ↦ v = y i)

end GroupOptimization.DeltaModularIP.Shared

/-! # Interoperability with binary program composition in the trimodular project -/

namespace GroupOptimization.DeltaModularIP.Shared

open TrimodularIP.Margin GroupSFM.Machine

variable {Ω : Type} {x y : Ω → Value} {ok : Ω → Value → Prop}

theorem bitRun_iff : BitRun x ok ↔ Procedure x ok := Iff.rfl

theorem bitData_iff : BitData x y ↔ Binary x y := by
  constructor
  · rintro ⟨q,d,e,h⟩
    exact Binary.of_runs (q := q) (d := d) (e := e) h
  exact fun h ↦ h.finish

end GroupOptimization.DeltaModularIP.Shared
