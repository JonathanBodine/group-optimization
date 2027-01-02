import GroupOptimization.DeltaModularIP.Shared.Flow.Order
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Descent
import GroupOptimization.DeltaModularIP.Shared.Stable.ClauseBonus
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegerSummands
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram
import GroupOptimization.Minimization.BatchProgram
import GroupOptimization.RAM.Selection
import GroupOptimization.TU.NetworkMatrices
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Pricing products of disjoint factors -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- A padded presentation has zero columns outside its own coordinates.
The group labels can be passed unchanged to either factor. -/
structure Block (N : ℕ) where
  h : ℕ
  T : Matrix (Fin h) (Fin N) ℤ
  extra : Value

variable {N : ℕ}

def Block.input (P : Block N) : Value := .pair (.integerMatrix P.T) P.extra

structure Block.Ready (P : Block N) (E : Encoding) (D : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ P.T).row
  cap : rho (rowSpace P.T) ≤ D
  display : E N (rowSpace P.T) P.extra

structure Duo (N : ℕ) where
  side : Fin N → Bool
  part : Bool → Block N

namespace Duo

variable (A : Duo N)

def input : Value :=
  .pair (.vec N fun i ↦ .bit (A.side i))
    (.pair (A.part false).input (A.part true).input)

def space := rowSpace (A.part false).T ⊔ rowSpace (A.part true).T

def Supported : Prop :=
  ∀ d i j, A.side j ≠ d → (A.part d).T i j = 0

def keep (d : Bool) (x : Fin N → ℤ) (i : Fin N) := if A.side i = d then x i else 0

def box (d : Bool) (I : Box N) : Box N where
  lower := A.keep d I.lower
  upper := A.keep d I.upper
  bounds := by
    intro i
    unfold keep
    split
    · exact I.bounds i
    decide

end Duo

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Signed incidence readings and an integral left inverse -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {N m : ℕ}

def unit (i : Literal (Fin m)) (j : Fin m) : ℤ := if j = i.1 then act i.2 1 else 0

def Simple (v : Fin m → ℤ) :=
  v = 0 ∨ (∃ i, v = unit i) ∨ ∃ i j : Literal (Fin m), i.1 ≠ j.1 ∧ v = unit i + unit j

/-- The two readings for a coordinate are its upper and negated lower constraints. -/
def row (A : Matrix (Fin N) (Fin m) ℤ) (e : Literal (Fin N)) : Fin m → ℤ :=
  fun i ↦ act e.2 (A e.1 i)

def physical (A : Matrix (Fin N) (Fin m) ℤ) : Stable.Clause.System (Fin m) where
  allowed _ := True
  ban i j := i.1 ≠ j.1 ∧ ∃ e, row A e = unit i + unit j
  symm := by
    rintro i j ⟨ne,e,h⟩
    exact ⟨ne.symm,e,by rw [add_comm];exact h⟩
  diff := fun h ↦ h.1

structure Chart (N : ℕ) where
  m : ℕ
  A : Matrix (Fin N) (Fin m) ℤ
  R : Matrix (Fin m) (Fin N) ℤ

namespace Chart

variable (B : Chart N)

def proj := 1 - B.A * B.R

def input := Value.pair (.integerMatrix B.A) (.integerMatrix B.R)

structure Ready (q : ℕ) : Prop where
  simple : ∀ e, Simple (row B.A e)
  left : B.R * B.A = 1
  small : ∀ i j, |B.R i j| ≤ 1
  packing : Stable.Clause.Packing (physical B.A) q

end Chart

end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # The grounded literal model of signed incidence readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {m N : ℕ}

def flip (l : Literal (Fin m)) : Literal (Fin m) := (l.1,!l.2)


end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Constructing a left inverse by propagation from unary readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

variable {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)

def usable (S : Finset (Fin m)) (i : Fin m) (e : Fin N) :=
  i ∉ S ∧ A e i ≠ 0 ∧ ∀ j, j ≠ i → A e j ≠ 0 → j ∈ S

def reached (S : Finset (Fin m)) :=
  S ∪ (univ.filter fun i ↦ ∃ e, usable A S i e)

def grounded := ∀ S : Finset (Fin m), S ≠ univ → ∃ i e, usable A S i e

structure State (m N : ℕ) where
  S : Finset (Fin m)
  R : Matrix (Fin m) (Fin N) ℤ

def State.input (a : State m N) : Value := .pair (.mask a.S) (.integerMatrix a.R)

def first (S : Finset (Fin m)) (i : Fin m) (e : Fin N) :=
  usable A S i e ∧ ∀ f, usable A S i f → e ≤ f

def update (a : State m N) (i : Fin m) (e k : Fin N) : ℤ :=
  A e i * ((if e = k then 1 else 0) - (A * a.R) e k)

def extend (a : State m N) : State m N where
  S := reached A a.S
  R := Matrix.of fun i k ↦ a.R i k +
    ∑ e, if first A a.S i e then update A a i e k else 0

def build : ℕ → State m N
  | 0 => ⟨∅,0⟩
  | r+1 => extend A (build r)

structure Sound (a : State m N) : Prop where
  left : ∀ i ∈ a.S, ∀ j, (a.R * A) i j = (1 : Matrix (Fin m) (Fin m) ℤ) i j
  small : ∀ i e, |a.R i e| ≤ 1
  free : ∀ i ∉ a.S, ∀ e, a.R i e = 0
  used : ∀ i e, a.R i e ≠ 0 → ∀ j, A e j ≠ 0 → j ∈ a.S

end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Packing bound for signed potential displays from the normalized minor cap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)

variable {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)

def internal (B : Finset (Fin m)) (e : Fin N) :=
  ∃ (s : Bool) (i j : Literal (Fin m)), i.1 ∈ B ∧ j.1 ∈ B ∧ i.1 ≠ j.1 ∧
    row A (e,s) = unit i + unit j

end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Direct pricing from a grounded incidence matrix -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

variable {N m : ℕ}

def space (A : Matrix (Fin N) (Fin m) ℤ) := Binary.dual (rowSpace Aᵀ)

def raw (A : Matrix (Fin N) (Fin m) ℤ) := Value.pair (.idx m) (.integerMatrix A)

def prepare (A : Matrix (Fin N) (Fin m) ℤ) : Chart N := ⟨m,A,(build A m).R⟩

end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Subdivision of a signed reading -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading.Path

variable {N n m : ℕ} (π : Fin N → Fin n)

def labels := Value.vec N fun e ↦ .idx (π e).val

end Reading.Path

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Finding a comparison and pricing the result -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

variable {n p : ℕ}

/-- When the flag is true, the comparison must contain the equation
space. Otherwise it need only have small rational distance. -/
def nearby (above : Bool) (E : Encoding) (C k : ℕ) : Encoding := fun n X z ↦
  ∃ B : Block n, z = B.input ∧ B.Ready E C ∧
    Binary.distance X (rowSpace B.T) ≤ k ∧ (above = true → X ≤ rowSpace B.T)

def matrixRequest (H : Matrix (Fin p) (Fin n) ℤ) (z : Value) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.idx n) (.pair (.integerMatrix H) z))

/-- Access to H and any original auxiliary information. The finder
does not see prices, pins, group data or the right hand side. -/
def ConvertAt (P Q : Encoding) (D : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n p : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (z : Value),
    LinearIndependent ℚ (overQ H).row → rho (rowSpace H) ≤ D → P n (rowSpace H) z →
    let u := matrixRequest H z
    Runs q d e (cost u) u (Q n (rowSpace H))

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Finding a comparison from a nearby signed reading -/


/-! # Moving original-row displays through the short query -/


/-! # Grounding via the binary kernel -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

def BinaryZero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :=
  ∀ x : Fin m → ZMod 2, (A.map (Int.castRingHom (ZMod 2))) *ᵥ x = 0 → x = 0

end Reading

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Finding a grounded comparison after discarding exceptional rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading.Core

variable {m n p : ℕ}

def clean (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun e j ↦ if Simple (A e) then A e j else 0

def orient (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun e j ↦ if A e j = 0 then 0 else
    if ∀ i, A e i ≠ 0 → j ≤ i then 1 else -1

structure Chosen (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin p → Fin n) : Prop where
  inj : Function.Injective s
  full : LinearIndependent ℚ (overQ ((orient A)ᵀ.submatrix s id)).row
  span : rowSpace ((orient A)ᵀ.submatrix s id) = rowSpace (orient A)ᵀ

end Reading.Core

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Reading intervals as signed unary and pair bounds -/


/-! # The minimum over signed readings and its physical support -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix
open Stable.Clause (Literal)
open Stable.Box (act atLit)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {I : Box N} {z : Fin N → ℤ}

theorem unit_dot (i : Literal (Fin m)) (x : Fin m → ℤ) :
    unit i ⬝ᵥ x = atLit x i := by
  rcases i with ⟨i, b⟩
  cases b <;> simp [unit, atLit, act, dotProduct, ite_mul]

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # A usable signed reading solves one new coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Propagation

open Finset Matrix
open Stable.Box (act)
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {a : State m N}
    {i : Fin m} {e : Fin N}

private theorem coefficient {v : Fin m → ℤ} (h : Simple v) (i : Fin m) :
    |v i| ≤ 1 := by
  rcases h with rfl|⟨u,rfl⟩|⟨u,v,ne,rfl⟩
  · simp
  · simp [unit, act]
    split_ifs <;> norm_num
  by_cases hu : i = u.1
  · simp [unit, act, hu, ne]
    split_ifs <;> norm_num
  simp [unit, act, hu]
  split_ifs <;> norm_num

private theorem other {v : Fin m → ℤ} (h : Simple v) (nz : v i ≠ 0) :
    ∃ j, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  rcases h with rfl|⟨u,rfl⟩|⟨u,v,_,rfl⟩
  · exact (nz rfl).elim
  · exact ⟨u.1, fun k _ ne ↦ by simp [unit, ne]⟩
  by_cases hi : i = u.1
  · subst i
    exact ⟨v.1, fun k hu hv ↦ by simp [unit, hu, hv]⟩
  have : i = v.1 := by
    by_contra ne
    exact nz (by simp [unit, hi, ne])
  subst i
  exact ⟨u.1, fun k hv hu ↦ by simp [unit, hu, hv]⟩

theorem unused (h : Sound A a) {k : Fin N} {j : Fin m} (out : j ∉ a.S) (nz : A k j ≠ 0)
    (e : Fin N) : (A * a.R) e k = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun t _ ↦ ?_
  have zero : a.R t k = 0 := by
    by_contra bad
    exact out (h.used t k bad j nz)
  rw [zero, mul_zero]

private theorem product {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x| * |y| ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx (abs_nonneg y)).trans (by simpa using hy)

theorem small (h : Sound A a) (simple : Simple (A e)) (ok : usable A a.S i e)
    (k : Fin N) : |update A a i e k| ≤ 1 := by
  rw [update, abs_mul]
  refine product (coefficient simple i) ?_
  by_cases eq : e = k
  · subst k
    simp [unused h ok.1 ok.2.1]
  rw [ite_eq_right eq, zero_sub, abs_neg]
  obtain ⟨j, only⟩ := other simple ok.2.1
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ j), abs_mul]
  · exact product (coefficient simple j) (h.small j k)
  intro t _ ne
  by_cases it : t = i
  · rw [it, h.free i ok.1, mul_zero]
  rw [only t it ne, zero_mul]

theorem solve (h : Sound A a) (simple : Simple (A e)) (ok : usable A a.S i e)
    (j : Fin m) : (∑ k, update A a i e k * A k j) = (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
  have sign : A e i * A e i = 1 := by
    have lim := abs_le.mp (coefficient simple i)
    have split : A e i = 1 ∨ A e i = -1 := by have := ok.2.1; omega
    rcases split with eq|eq <;> rw [eq] <;> norm_num
  have mult : (1 - A * a.R) * A = A * (1 - a.R * A) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  have eq : ∀ k, update A a i e k =
      A e i * (1 - A * a.R : Matrix (Fin N) (Fin N) ℤ) e k := by
    intro k
    rw [update, Matrix.sub_apply, Matrix.one_apply]
  simp_rw [eq, mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, mult, Matrix.mul_apply,
    sum_eq_single_of_mem i (mem_univ i)]
  · have zero : (a.R * A) i j = 0 := by simp [Matrix.mul_apply, h.free i ok.1]
    rw [Matrix.sub_apply, zero, sub_zero, ← mul_assoc, sign, one_mul]
  intro t _ ne
  by_cases z : A e t = 0
  · rw [z, zero_mul]
  rw [Matrix.sub_apply, h.left t (ok.2.2 t ne z), sub_self, mul_zero]

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Propagation

/-! # Simultaneous extension by the first usable reading at each new coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {a : State m N}

private theorem describe (h : Sound A a) (i : Fin m) :
    (∃ e, usable A a.S i e ∧ i ∈ (extend A a).S ∧
      ∀ k, (extend A a).R i k = update A a i e k) ∨
    ((i ∈ (extend A a).S ↔ i ∈ a.S) ∧ ∀ k, (extend A a).R i k = a.R i k) := by
  by_cases hit : ∃ e, usable A a.S i e
  · let F := univ.filter (usable A a.S i)
    have ne : F.Nonempty := hit.imp fun _ hu ↦ mem_filter.mpr ⟨mem_univ _, hu⟩
    let e := F.min' ne
    have ok : usable A a.S i e := (mem_filter.mp (min'_mem F ne)).2
    have chosen : first A a.S i e := ⟨ok, fun f hf ↦
      min'_le F f (mem_filter.mpr ⟨mem_univ _, hf⟩)⟩
    refine Or.inl ⟨e, ok, mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hit⟩)), ?_⟩
    intro k
    simp only [extend, of_apply, h.free i ok.1, zero_add]
    rw [sum_eq_single_of_mem e (mem_univ e)]
    · simp [chosen]
    intro f _ diff
    have miss : ¬ first A a.S i f := fun hf ↦
      diff (le_antisymm (hf.2 e ok) (chosen.2 f hf.1))
    simp [miss]
  have miss (e) : ¬ first A a.S i e := fun he ↦ hit ⟨e, he.1⟩
  exact Or.inr ⟨by simp [extend, reached, hit], fun k ↦ by simp [extend, miss]⟩

theorem extendSound :
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap in
    ∀ {m N : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) →
      ∀ a, Sound A a → Sound A (extend A a) := by
  intro m N A simple a h
  have keep : a.S ⊆ (extend A a).S := subset_union_left
  constructor
  · intro i hi j
    rw [Matrix.mul_apply]
    rcases describe h i with ⟨e, ok, _, eq⟩|⟨iff,eq⟩
    · simp_rw [eq]
      exact Propagation.solve h (simple e) ok j
    simp_rw [eq]
    exact h.left i (iff.mp hi) j
  · intro i k
    rcases describe h i with ⟨e, ok, _, eq⟩|⟨_,eq⟩
    · rw [eq]
      exact Propagation.small h (simple e) ok k
    rw [eq]
    exact h.small i k
  · intro i hi k
    rcases describe h i with ⟨_, _, inside, _⟩|⟨_,eq⟩
    · exact (hi inside).elim
    rw [eq, h.free i (fun mem ↦ hi (keep mem))]
  · intro i k nz j coeff
    rcases describe h i with ⟨e, ok, inside, eq⟩|⟨_,eq⟩
    · by_cases same : e = k
      · subst k
        by_cases ji : j = i
        · exact ji.symm ▸ inside
        exact keep (ok.2.2 j ji coeff)
      by_contra out
      have old : j ∉ a.S := fun mem ↦ out (keep mem)
      apply nz
      rw [eq, update, ite_eq_right same, Propagation.unused h old coeff, sub_self, mul_zero]
    rw [eq] at nz
    exact keep (h.used i k nz j coeff)

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Preserving objectives, labels and feasibility in the reading chart -/


/-! # Signed differences and paths to fixed literals -/


/-! # Integral left inverses exclude ungrounded components

The indicator of the ungrounded variables gives even readings on every
edge. An integral left inverse then makes the indicator itself even.
-/


/-! # The two ends of a subdivided row

The first old coefficient and the incoming bridge are mutually exclusive.
The remaining old coefficient and the outgoing bridge are mutually exclusive
as well. The two resulting contributions use distinct coordinates.
-/


/-! # At most one round of propagation per variable -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

variable {m N : ℕ} {A : Matrix (Fin N) (Fin m) ℤ}

theorem build_sound (h : ∀ e, Simple (A e)) (r : ℕ) : Sound A (build A r) := by
  induction r with
  | zero =>
    constructor <;> simp [build]
  | succ r ih => exact extendSound _ h _ ih

theorem covered (h : grounded A) (r : ℕ) :
    (build A r).S = univ ∨ r ≤ (build A r).S.card := by
  induction r with
  | zero => exact .inr (Nat.zero_le _)
  | succ r ih =>
    let S := (build A r).S
    change reached A S = univ ∨ r + 1 ≤ (reached A S).card
    have sub : S ⊆ reached A S := subset_union_left
    by_cases eq : S = univ
    · exact .inl (Subset.antisymm (subset_univ _) (eq ▸ sub))
    obtain ⟨i,e,good⟩ := h S eq
    have hi : i ∈ reached A S := mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e,good⟩))
    have card := card_lt_card (show S ⊂ reached A S from ⟨sub,fun t ↦ good.1 (t hi)⟩)
    exact .inr (Nat.lt_of_le_of_lt (ih.resolve_left eq) card)

theorem inverse :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {m N : ℕ} (A : Matrix (Fin N) (Fin m) ℤ), (∀ e, Simple (A e)) → grounded A →
      (build A m).R * A = 1 ∧ ∀ i j, |(build A m).R i j| ≤ 1 := by
  intro m N A simple root
  have ok := build_sound simple m
  have all : (build A m).S = univ := by
    rcases covered root m with eq|h
    · exact eq
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa using h
  refine ⟨?_,ok.small⟩
  exact Matrix.ext fun i j ↦ ok.left i (by rw [all]; exact mem_univ _) j

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

end

/-! # Packing the signed readings

A stable set of sites contains either both signs of a variable or
neither. A balancing assignment on the projected variables would make
the truth value of a literal constant along every walk inside the set.
-/


/-! # Integral readings of potentials constant on disjoint sets

Inside each set a signed pair evaluates to the sum of two signed
copies of the same integer. The parity is independent of both signs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix Finset Cap
open Stable.Box (act atLit)

theorem evenRead :
    open Module GroupSFM GroupSFM.Machine GroupConstrainedIP in
    open scoped Classical in
    open Stable.Clause (Literal) in
    ∀ {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (B : Fin p → Finset (Fin m)),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
      ∀ b : Fin p → ℤ, ∃ x : Fin m → ℤ, (∀ i, ∀ j ∈ B i, x j = b i) ∧
        ∀ i e, internal A (B i) e → Even ((A *ᵥ x) e) := by
  intro N m p A B dis b
  let x := fun j ↦ ∑ i, if j ∈ B i then b i else 0
  have same (i) (j) (mem : j ∈ B i) : x j = b i := by
    unfold x
    rw [sum_eq_single i, ite_eq_left mem]
    · intro k _ ne
      exact ite_eq_right (fun hk ↦ disjoint_left.mp (dis ne) hk mem)
    simp
  refine ⟨x,same,?_⟩
  rintro i e ⟨s,u,v,hu,hv,_,eq⟩
  have signed : Even (row A (e,s) ⬝ᵥ x) := by
    rw [eq, add_dotProduct, unit_dot, unit_dot, atLit, atLit, same i _ hu, same i _ hv]
    cases u.2 <;> cases v.2 <;> simp [act]
  cases s
  · change Even (-(A e) ⬝ᵥ x) at signed
    rw [neg_dotProduct, even_neg] at signed
    exact signed
  exact signed

theorem integral_iff {N : ℕ} (C : Chart N) (z : Fin N → ℤ) :
    z ∈ Saturation.integralPoints (Binary.dual (rowSpace C.proj)) ↔ C.proj *ᵥ z = 0 := by
  change (fun i ↦ (z i : ℚ)) ∈ Binary.dual (rowSpace C.proj) ↔ _
  rw [dual_rowSpace, LinearMap.mem_ker, mulVecLin_apply]
  have cast : (fun i ↦ ((C.proj *ᵥ z) i : ℚ)) =
      C.proj.map (Int.castRingHom ℚ) *ᵥ (fun i ↦ (z i : ℚ)) :=
    funext ((Int.castRingHom ℚ).map_mulVec C.proj z)
  rw [← cast]
  simp [funext_iff]

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Real kernel of the signed reading equations

An odd potential vanishes at ground and is determined by its positive
literals. Its readings form the image of the incidence matrix. The left
inverse identifies this image with the kernel of the projection.
-/


/-! # Grounding is equivalent to injectivity modulo two -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open Stable.Clause (Literal)
open Stable.Box (act)

variable {m n : ℕ}

private def marker (S : Finset (Fin m)) (j : Fin m) : ZMod 2 := if j ∈ S then 0 else 1

private theorem eval_unit (x : Fin m → ZMod 2) (i : Literal (Fin m)) :
    ∑ j, (unit i j : ZMod 2) * x j = x i.1 := by
  rw [sum_eq_single i.1]
  · have h : (-1 : ZMod 2) = 1 := by decide
    cases eq : i.2 <;> simp [unit,act,eq,h]
  · intro j _ ne
    simp [unit,ne]
  simp

private theorem detects (S : Finset (Fin m)) (v : Fin m → ℤ) (h : Simple v)
    (ne : ∑ j, (v j : ZMod 2) * marker S j ≠ 0) :
    ∃ i, i ∉ S ∧ v i ≠ 0 ∧ ∀ j, j ≠ i → v j ≠ 0 → j ∈ S := by
  rcases h with rfl | ⟨i,rfl⟩ | ⟨i,k,diff,rfl⟩
  · simp at ne
  · rw [eval_unit] at ne
    refine ⟨i.1,by simpa [marker] using ne,by simp [unit,act]; split <;> decide,?_⟩
    exact fun j hj nz ↦ (nz (by simp [unit,hj])).elim
  simp only [Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,eval_unit] at ne
  by_cases hi : i.1 ∈ S
  · have hk : k.1 ∉ S := fun hk ↦ ne (by simp [marker,hi,hk])
    refine ⟨k.1,hk,by simp [unit,act,diff.symm]; split <;> decide,fun j hj nz ↦ ?_⟩
    by_cases eq : j = i.1
    · exact eq ▸ hi
    exact (nz (by simp [unit,eq,hj])).elim
  have hk : k.1 ∈ S := by
    by_contra hk
    exact ne (by simp [marker,hi,hk]; decide)
  refine ⟨i.1,hi,by simp [unit,act,diff]; split <;> decide,fun j hj nz ↦ ?_⟩
  by_cases eq : j = k.1
  · exact eq ▸ hk
  exact (nz (by simp [unit,eq,hj])).elim

theorem criterion :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ),
      (∀ e, Simple (A e)) → (grounded A ↔ BinaryZero A) := by
  intro n m A simple
  constructor
  · intro h x hx
    obtain ⟨left,_⟩ := inverse A simple h
    have eq := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ ↦
      M.map (Int.castRingHom (ZMod 2))) left
    simp only [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at eq
    rw [← one_mulVec x,← eq,← mulVec_mulVec,hx,mulVec_zero]
  intro zero S h
  by_contra! bad
  have killed : A.map (Int.castRingHom (ZMod 2)) *ᵥ marker S = 0 := by
    funext e
    by_contra ne
    obtain ⟨i,hi⟩ := detects S (A e) (simple e) ne
    exact bad i e hi
  have eq := zero _ killed
  exact h (eq_univ_of_forall fun i ↦ by simpa [marker] using congrFun eq i)

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

end

/-! # The extra columns form a triangular system on the internal vertices -/


/-! # Summing the edge equations along a path -/


/-! # Subdividing rows replicates the transposed kernel

Each link column equates consecutive coordinates of one fiber. Once
they agree, both endpoint contributions in each original column add
up to the original entry, even for a singleton fiber.
-/


/-! # Changing labels and costs to potential coordinates

Evaluate the original labels on every column and subtract the offset
label from the target. The supplied column count also covers matrices
with no rows.
-/


/-! # Disjointly supported presentations give a parallel family -/


/-! # The first, last, and consecutive occurrences of a label

Scan the labels to test the endpoints of each subdivided path. The
nonfinal occurrences, in increasing order, index the new columns.
-/


/-! # Subdividing signed readings on the machine

Split the original row into its first nonzero coefficient and the
remaining coefficients. They are added when the two endpoints coincide.
The remaining columns record consecutive occurrences with opposite signs.
-/


/-! # From rows to directed edges on the two sheets -/


/-! # Grounded signed readings reduce to incidence matrices

An integral left inverse preserves column rank modulo two. Consequently
the binary column span already fills the saturated reduction. Modulo
two the signs disappear, so each column of the transpose lifts to an
oriented arc with the extra root row deleted.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading

open Matrix Module Saturation Polyhedra
open Stable.Box (act)

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}

theorem readingRank {R : Matrix (Fin m) (Fin n) ℤ} (left : R * A = 1)
    (K : Type) [Field K] : (A.map (Int.castRingHom K)).rank = m := by
  let f := Int.castRingHom K
  have h := rank_mul_le_right (R.map f) (A.map f)
  rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact le_antisymm (by simpa [f] using (A.map f).rank_le_card_width) (by simpa [f] using h)

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading

/-! # Orienting signed readings before selecting independent columns

Use one extra root for zero and unary readings. Orientation gives the
reduced incidence matrix of a digraph, so its rational and binary ranks
agree. The selected columns are therefore independent modulo two even
after restoring the original signs.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

open Matrix Module Polyhedra
open Stable.Clause (Literal)
open Stable.Box (act)
open scoped Classical

variable {m n p : ℕ}

private def directed (v : Fin n → ℤ) (j : Fin n) :=
  if v j = 0 then 0 else if ∀ i, v i ≠ 0 → j ≤ i then (1 : ℤ) else -1

private theorem unit_ne (u : Literal (Fin n)) : unit u u.1 ≠ 0 := by
  cases h : u.2 <;> simp [unit,act,h]

private theorem pair_arc (u v : Literal (Fin n)) (lt : u.1 < v.1) (j : Fin n) :
    directed (unit u + unit v) j =
      (if u.1.succ = j.succ then 1 else 0) - (if v.1.succ = j.succ then 1 else 0) := by
  have left : (unit u + unit v) u.1 ≠ 0 := by simpa [unit,lt.ne] using unit_ne u
  have right : (unit u + unit v) v.1 ≠ 0 := by simpa [unit,lt.ne'] using unit_ne v
  by_cases hu : j = u.1
  · subst j
    have first : ∀ i, (unit u + unit v) i ≠ 0 → u.1 ≤ i := by
      intro i hi
      by_contra h
      have h' := lt_of_not_ge h
      exact hi (by simp [unit,h'.ne,(h'.trans lt).ne])
    rw [directed,ite_eq_right left,ite_eq_left first]
    simp [lt.ne']
  by_cases hv : j = v.1
  · subst j
    have later : ¬ ∀ i, (unit u + unit v) i ≠ 0 → v.1 ≤ i :=
      fun h ↦ lt.not_ge (h _ left)
    rw [directed,ite_eq_right right,ite_eq_right later]
    simp [lt.ne]
  simp [directed,unit,hu,hv,Ne.symm hu,Ne.symm hv]

private theorem arc {v : Fin n → ℤ} (simple : Simple v) :
    ∃ a b : Fin (n+1), ∀ j : Fin n, directed v j =
      (if b = j.succ then 1 else 0) - (if a = j.succ then 1 else 0) := by
  rcases simple with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact ⟨0,0,fun _ ↦ by simp [directed]⟩
  · refine ⟨0,u.1.succ,fun j ↦ ?_⟩
    by_cases h : j = u.1
    · subst j
      have first : ∀ i, unit u i ≠ 0 → u.1 ≤ i := by
        intro i hi
        by_contra h
        exact hi (by simp [unit,(lt_of_not_ge h).ne])
      rw [directed,ite_eq_right (unit_ne u),ite_eq_left first]
      simp [Ne.symm (Fin.succ_ne_zero _)]
    simp [directed,unit,h,Ne.symm h,Ne.symm (Fin.succ_ne_zero _)]
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨w.1.succ,u.1.succ,pair_arc u w lt⟩
  rw [add_comm (unit u) (unit w)]
  exact ⟨u.1.succ,w.1.succ,pair_arc w u gt⟩

private theorem binary_entry {v : Fin n → ℤ} (h : Simple v) (j : Fin n) :
    (directed v j : ZMod 2) = (v j : ZMod 2) := by
  have one : (-1 : ZMod 2) = 1 := by decide
  have nonzero (u : Literal (Fin n)) : (unit u u.1 : ZMod 2) = 1 := by
    cases h : u.2 <;> simp [unit,act,h,one]
  by_cases zero : v j = 0
  · simp [directed,zero]
  have value : (v j : ZMod 2) = 1 := by
    rcases h with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
    · exact (zero rfl).elim
    · by_cases hu : j = u.1
      · exact hu.symm ▸ nonzero u
      exact (zero (by simp [unit,hu])).elim
    by_cases hu : j = u.1
    · subst j
      simpa [unit,ne] using nonzero u
    by_cases hw : j = w.1
    · subst j
      simpa [unit,ne.symm] using nonzero w
    exact (zero (by simp [unit,hu,hw])).elim
  rw [directed,ite_eq_right zero,value]
  split <;> simp [one]

theorem oriented :
    open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP Cap in
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ e, Simple (A e)) →
      (orient A)ᵀ.IsTotallyUnimodular ∧
        (orient A).map (Int.castRingHom (ZMod 2)) = A.map (Int.castRingHom (ZMod 2)) := by
  intro m n A h
  choose a b eq using fun e ↦ arc (h e)
  let G : Digraph (n+1) m := ⟨a,b⟩
  have he : (orient A)ᵀ = G.incidence.submatrix Fin.succ id :=
    Matrix.ext fun j e ↦ eq e j
  exact ⟨he.symm ▸ (incidence_tu G).submatrix Fin.succ id,
    Matrix.ext fun e j ↦ binary_entry (h e) j⟩

private theorem restrict_unit {s : Fin p → Fin n} (inj : Function.Injective s)
    (u : Literal (Fin n)) :
    unit u ∘ s = 0 ∨ ∃ v, unit u ∘ s = unit v ∧ s v.1 = u.1 := by
  by_cases hit : u.1 ∈ Set.range s
  · obtain ⟨j,hj⟩ := hit
    refine .inr ⟨(j,u.2),?_,hj⟩
    funext i
    simp [unit,← hj,inj.eq_iff]
  exact .inl (funext fun i ↦ by simp [unit,show s i ≠ u.1 from fun h ↦ hit ⟨i,h⟩])

theorem simple_select {A : Matrix (Fin m) (Fin n) ℤ} {s : Fin p → Fin n}
    (h : ∀ i, Simple (A i)) (inj : Function.Injective s) :
    ∀ i, Simple (A.submatrix id s i) := by
  intro i
  change Simple (A i ∘ s)
  generalize hv : A i = v
  have simple := hv ▸ h i
  rcases simple with rfl | ⟨u,rfl⟩ | ⟨u,w,ne,rfl⟩
  · exact .inl rfl
  · rcases restrict_unit inj u with zero | ⟨a,ha,_⟩
    · exact .inl zero
    exact .inr (.inl ⟨a,ha⟩)
  change Simple (unit u ∘ s + unit w ∘ s)
  rcases restrict_unit inj u with hu | ⟨a,hu,ha⟩ <;>
    rcases restrict_unit inj w with hw | ⟨b,hw,hb⟩ <;> rw [hu,hw]
  · exact .inl (zero_add _)
  · exact .inr (.inl ⟨b,zero_add _⟩)
  · exact .inr (.inl ⟨a,add_zero _⟩)
  exact .inr (.inr ⟨a,b,fun eq ↦ ne (ha.symm.trans ((congrArg s eq).trans hb)),rfl⟩)

private theorem tu_rank {T : Matrix (Fin m) (Fin n) ℤ} (tu : Tᵀ.IsTotallyUnimodular) :
    (T.map (Int.castRingHom (ZMod 2))).rank = finrank ℚ (Cap.rowSpace Tᵀ) := by
  rw [← Saturation.finrank_modTwo, (Binary.tu_lift tu).2, Binary.rowSpace,
    transpose_map,row_transpose,rank_eq_finrank_span_cols]

theorem selected :
    open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP Cap in
    ∀ {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ e, Simple (A e)) →
      ∀ s : Fin p → Fin n, Chosen A s →
        grounded (A.submatrix id s) ∧ p = (A.map (Int.castRingHom (ZMod 2))).rank := by
  intro m n p A h s chosen
  obtain ⟨tu,eq⟩ := oriented A h
  have full : Cap.Presents ((orient A)ᵀ.submatrix s id)
      (Cap.rowSpace ((orient A)ᵀ.submatrix s id)) := ⟨chosen.full,rfl⟩
  refine ⟨(criterion _ (simple_select h chosen.inj)).mpr ?_,?_⟩
  · let M := (A.submatrix id s).map (Int.castRingHom (ZMod 2))
    have rank : M.rank = p := by
      have same : M = ((orient A).submatrix id s).map (Int.castRingHom (ZMod 2)) :=
        congrArg (fun B ↦ B.submatrix id s) eq.symm
      rw [same,tu_rank (T := (orient A).submatrix id s) (tu.submatrix s id)]
      exact full.dim
    have inj : Function.Injective M.mulVec := by
      rw [mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,Set.finrank,
        ← rank_eq_finrank_span_cols,Fintype.card_fin,rank]
    exact fun x hx ↦ inj (hx.trans (mulVec_zero M).symm)
  rw [← eq,tu_rank tu,← chosen.span,full.dim]

end GroupOptimization.DeltaModularIP.Shared.Gain.Reading.Core

end

/-! # Integralizing the fundamental relations of a signed reading

Taking numerators preserves zero and commutes with negation. These two
properties suffice to preserve every homogeneous signed reading. Apply
this operation to a rational kernel vector whose only nonpivot entry
is a one, then read off integral coordinates in the pivot columns.
-/


/-! # Grounded signed kernels are preserved by positive replication -/


/-! # A dimension bound for the incidence display -/


/-! # Deleting the values on exceptional rows -/


/-! # Selecting a column basis of the orientation

Scan the transpose of the orientation. The ordered indices of the
selected rows give the columns to copy from the original signed matrix.
-/


/-! # Pricing regular equation spaces and their products with signed readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

/-- A regular equation space needs no auxiliary display data. -/
def regularDisplay : Encoding := fun N X _ ↦ TUFamily N X

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Keeping the mean and price while reducing the number of sites

Apply Carathéodory in r+1 coordinates, using the price as one additional
coordinate. The support bound r+2 still fits within half the total mass
4(r+1), and no affine interpolation of prices is needed.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Site

open Module

theorem sparse {r : ℕ} {ι : Type} [Fintype ι]
    (v : ι → Fin r → ℤ) (price a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → ι) (b : κ → ℝ), Fintype.card κ ≤ r + 2 ∧
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1 ∧
      (∀ j, ∑ i, b i * (v (f i) j : ℝ) = ∑ i, a i * (v i j : ℝ)) ∧
      ∑ i, b i * price (f i) = ∑ i, a i * price i := by
  let p : ι → (Fin r → ℝ) × ℝ := fun i => (fun j => (v i j : ℝ), price i)
  have hh : ∑ i, a i • p i ∈ convexHull ℝ (Set.range p) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) hs
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  obtain ⟨κ, hκ, q, b, hq, hi, hb, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hh
  have hle := hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (vectorSpan ℝ (Set.range q)).finrank_le 1)
  rw [finrank_prod, finrank_pi, Fintype.card_fin, finrank_self] at hle
  have hx (i : κ) : ∃ j, p j = q i := hq ⟨i, rfl⟩
  choose f hf using hx
  have hf' : q = p ∘ f := funext fun i => (hf i).symm
  rw [hf'] at he
  refine ⟨κ, hκ, f, b, hle, fun i => (hb i).le, hsum, ?_, ?_⟩
  · intro j
    simpa [Prod.fst_sum, Finset.sum_apply, p] using congrFun (congrArg Prod.fst he) j
  · simpa [Prod.snd_sum, p] using congrArg Prod.snd he

end GroupOptimization.DeltaModularIP.Shared.Gain.Site

/-! # Partitioning a zero sum

Apply Paper II's short zero-sum lemma to obtain disjoint blocks. Keeping
the partition as a finite set permits selecting arbitrary subfamilies.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset

theorem zero_blocks {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    (s : Finset ι) (γ : ι → G) (hz : ∑ i ∈ s, γ i = 0) :
    ∃ p : Finset (Finset ι), (p : Set (Finset ι)).PairwiseDisjoint id ∧
      p.biUnion id = s ∧ ∀ u ∈ p, u.Nonempty ∧ u.card ≤ Fintype.card G ∧
        ∑ i ∈ u, γ i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    obtain ⟨t, ht, hne, hc, he⟩ := GroupConstrainedIP.Stages.Balance.small_group hs hz
    obtain ⟨p, hd, hu, hb⟩ := ih (s \ t) (sdiff_ssubset ht hne)
      (by rw [sum_sdiff_eq_sub ht, hz, he, sub_self])
    refine ⟨insert t p, ?_, ?_, ?_⟩
    · rw [coe_insert]
      apply hd.insert
      intro u hu' _
      have hsub : id u ⊆ s \ t := hu ▸ subset_biUnion_of_mem id (show u ∈ p from hu')
      exact disjoint_sdiff.mono_right hsub
    · rw [biUnion_insert, hu, id_eq, union_sdiff_of_subset ht]
    · intro u hu'
      rcases mem_insert.mp hu' with rfl | h
      · exact ⟨hne, hc, he⟩
      · exact hb u h

end GroupOptimization.DeltaModularIP.Shared.Gain
