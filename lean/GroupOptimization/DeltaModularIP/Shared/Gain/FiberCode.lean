import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Relaxation
import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TrimodularChallenges.Toolkit
import TrimodularIP.Program
import TrimodularIP.RecoveryCode.BisectMatch
import TrimodularIP.RecoveryCode.Budget
import TrimodularIP.RecoveryCode.Midpoint
import TrimodularIP.RepresentativeCode.Iterate
import TrimodularIP.SearchCode.Compose

/-! # Conformal gain splitting and a labelled half-step

The gain hypotheses. The Bézout identity expresses
primitivity of an integral direction. Each finite sum has the same weak
sign as the original word on every coordinate, with zero at zero entries.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)

/-- The gain of every piece is a positive bounded multiple of the same
primitive direction. Their sum specifies the total multiple. -/
def Splits (B : ℕ) : Prop :=
  ∀ u : Fin N → ℤ, T *ᵥ u = 0 → W *ᵥ u ≠ 0 →
    ∃ (p q : Fin r → ℤ) (k : ℕ) (v : Fin k → Fin N → ℤ) (w : Fin k → ℕ),
      q ⬝ᵥ p = 1 ∧ ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ W *ᵥ v i = (w i : ℤ) • p ∧
        (1 ≤ w i ∧ w i ≤ B) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0)

/-- The same fixed multiplier works for all target directions. -/
def FullGains (d : ℕ) : Prop :=
  ∀ z : Fin r → ℤ, ∃ u, T *ᵥ u = 0 ∧ W *ᵥ u = (d.factorial : ℤ) • z

/-- Multiplicities of labels are integral, including on signed differences. -/
def label {G : Type} [AddCommGroup G] (γ : Fin N → G) (x : Fin N → ℤ) : G :=
  ∑ i, x i • γ i

/-- A half-step stays in the interval between zero and the starting word. -/
def Halves {G : Type} [AddCommGroup G] (γ : Fin N → G) (m : ℕ) : Prop :=
  ∀ (u : Fin N → ℤ) (z : Fin r → ℤ), T *ᵥ u = 0 → label γ u = 0 →
    W *ᵥ u = (2 * (m : ℤ)) • z →
    ∃ v, T *ᵥ v = 0 ∧ label γ v = 0 ∧ W *ᵥ v = (m : ℤ) • z ∧
      ∀ i, min 0 (u i) ≤ v i ∧ v i ≤ max 0 (u i)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Additivity of the signed label -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

variable {N : ℕ} {G : Type} [AddCommGroup G] (γ : Fin N → G)

@[simp] theorem label_zero : label γ 0 = 0 := by
  simp [label]

theorem label_add (x y : Fin N → ℤ) : label γ (x + y) = label γ x + label γ y := by
  simp only [label, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem label_sub (x y : Fin N → ℤ) : label γ (x - y) = label γ x - label γ y := by
  simp only [label, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem label_smul (a : ℤ) (x : Fin N → ℤ) : label γ (a • x) = a • label γ x := by
  simp only [label, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem label_sum {ι : Type} (s : Finset ι) (v : ι → Fin N → ℤ) :
    label γ (∑ i ∈ s, v i) = ∑ i ∈ s, label γ (v i) := by
  simp only [label, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A conformal half-step from scalar batching

Pairing with the
Bézout vector transfers divisibility from the gain to the total weight.
The signs in the splitting hypothesis bound every subsum coordinatewise.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N r k : ℕ}

private theorem primitive_dvd {n m : ℕ} {p q z : Fin r → ℤ}
    (hqp : q ⬝ᵥ p = 1) (heq : (n : ℤ) • p = (2 * (m : ℤ)) • z) :
    2 * m ∣ n := by
  have h := congrArg (fun x => q ⬝ᵥ x) heq
  simp only [dotProduct_smul, hqp, smul_eq_mul, mul_one] at h
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨q ⬝ᵥ z, h⟩

private theorem half_gain {x y : Fin r → ℤ} {m : ℕ}
    (heq : (2 : ℤ) • x = (2 * (m : ℤ)) • y) : x = (m : ℤ) • y := by
  rw [mul_smul, two_smul, two_smul] at heq
  funext j
  have h := congrFun heq j
  simp only [Pi.add_apply] at h
  omega

private theorem conformal_sum {v : Fin k → Fin N → ℤ} {u : Fin N → ℤ}
    (hsum : ∑ i, v i = u)
    (hsign : ∀ i j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0))
    (s : Finset (Fin k)) (j : Fin N) :
    min 0 (u j) ≤ (∑ i ∈ s, v i) j ∧ (∑ i ∈ s, v i) j ≤ max 0 (u j) := by
  have hall : ∑ i, v i j = u j := by
    simpa only [Finset.sum_apply] using congrFun hsum j
  rw [Finset.sum_apply]
  rcases le_total 0 (u j) with h | h
  · rw [min_eq_left h, max_eq_right h]
    refine ⟨sum_nonneg fun i _ => (hsign i j).1 h, ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun i _ _ => (hsign i j).1 h).trans_eq hall
  · rw [min_eq_right h, max_eq_left h]
    refine ⟨?_, sum_nonpos fun i _ => (hsign i j).2 h⟩
    exact hall.ge.trans (sum_le_sum_of_subset_of_nonpos (subset_univ s)
      fun i _ _ => (hsign i j).2 h)

theorem halving_of_batching (hb : (
    ∀ {ι G : Type} [AddCommGroup G] [Fintype G] (s : Finset ι) (γ : ι → G)
      (w : ι → ℕ) (B m : ℕ), 0 < B → (∀ i ∈ s, 1 ≤ w i ∧ w i ≤ B) →
      ∑ i ∈ s, γ i = 0 →
      let K := Fintype.card G * B
      K * K.factorial ∣ m → 0 < m → 2 * m ∣ ∑ i ∈ s, w i →
      ∃ t ⊆ s, ∑ i ∈ t, γ i = 0 ∧ 2 * ∑ i ∈ t, w i = ∑ i ∈ s, w i)) :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (γ : Fin N → G) (B m : ℕ), 0 < B → Splits T W B →
        let K := Fintype.card G * B
        K * K.factorial ∣ m → 0 < m → Halves T W γ m := by
  intro N h r G _ _ T W γ B m hB split K hdiv hm u z hT hγ hW
  by_cases hz : W *ᵥ u = 0
  · refine ⟨0, mulVec_zero T, label_zero γ, ?_, fun j => ⟨min_le_left _ _, le_max_left _ _⟩⟩
    rw [mulVec_zero]
    apply half_gain
    rw [smul_zero, ← hW, hz]
  obtain ⟨p, q, k, v, w, hqp, hsum, hv⟩ := split u hT hz
  have gain (s : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ s, v i) = ((∑ i ∈ s, w i : ℕ) : ℤ) • p := by
    rw [mulVec_sum, Nat.cast_sum, sum_smul]
    exact sum_congr rfl fun i _ => (hv i).2.1
  have ht := (gain univ).symm
  rw [hsum, hW] at ht
  have hlabels : ∑ i, label γ (v i) = 0 := by rw [← label_sum, hsum, hγ]
  obtain ⟨s, _, hzero, hhalf⟩ := hb univ (fun i => label γ (v i)) w B m hB
    (fun i _ => (hv i).2.2.1) hlabels hdiv hm (primitive_dvd hqp ht)
  refine ⟨∑ i ∈ s, v i, ?_, ?_, ?_, conformal_sum hsum (fun i => (hv i).2.2.2) s⟩
  · rw [mulVec_sum]
    exact sum_eq_zero fun i _ => (hv i).1
  · rw [label_sum, hzero]
  · rw [gain]
    apply half_gain
    rw [← mul_smul, ← ht, ← hhalf, Nat.cast_mul, Nat.cast_ofNat]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Prescribed-label interpolation

Prices are minimized. We allow a real convex mixture, integral gains
and arbitrary pins, including singleton intervals at one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

structure Box (N : ℕ) where
  lower : Fin N → ℤ
  upper : Fin N → ℤ
  bounds : ∀ i, 0 ≤ lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def Box.Contains (I : Box N) (x : Fin N → ℤ) : Prop :=
  ∀ i, I.lower i ≤ x i ∧ x i ≤ I.upper i

def period (a B d : ℕ) : ℕ :=
  let K := a * B
  K * K.factorial * d.factorial * a.factorial

def modulus (r a B d : ℕ) : ℕ := 4 * (r + 1) * period a B d

/-- A prescribed label is imposed in addition to all gain congruences. -/
def InterpolationAt (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (S : ℕ) : Prop :=
  ∀ (I : Box N) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (c : Fin N → ℤ)
    {ι : Type} [Fintype ι] (x : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ i, I.Contains (x i) ∧ T *ᵥ x i = f ∧ label γ (x i) = g ∧
      ∃ z : Fin r → ℤ, W *ᵥ x i = t + (S : ℤ) • z) →
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (t j : ℝ)) →
    ∃ y, I.Contains y ∧ T *ᵥ y = f ∧ label γ y = g ∧ W *ᵥ y = t ∧
      ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Adding gain residues to a group label

The product group records the original label and
the gain modulo S in each row. Multiplicities may be any integers.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N r : ℕ} {G : Type}

def augmentedLabel (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (i : Fin N) : G × (Fin r → ZMod S) :=
  (γ i, fun j ↦ (W j i : ZMod S))

def augmentedTarget (S : ℕ) (t : Fin r → ℤ) (α : G) : G × (Fin r → ZMod S) :=
  (α, fun j ↦ (t j : ZMod S))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Evaluating the product label on an integral word -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N r : ℕ} {G : Type} [AddCommGroup G]

theorem augmentedLabel_eq (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (x : Fin N → ℤ) :
    label (augmentedLabel S W γ) x = augmentedTarget S (W *ᵥ x) (label γ x) := by
  apply Prod.ext
  · simp only [label, augmentedLabel, augmentedTarget, Prod.fst_sum, Prod.smul_fst]
  · funext j
    simp only [label, augmentedLabel, augmentedTarget, Prod.snd_sum, Prod.smul_snd,
      Finset.sum_apply, Pi.smul_apply]
    simp only [zsmul_eq_mul, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, mul_comm]

theorem residue_eq_iff (S : ℕ) (u t : Fin r → ℤ) :
    (fun j ↦ (u j : ZMod S)) = (fun j ↦ (t j : ZMod S)) ↔
      ∃ z : Fin r → ℤ, u = t + (S : ℤ) • z := by
  rw [eq_comm, funext_iff]
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    funext j
    rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, ← hz j,
      add_sub_cancel]
  · rintro ⟨z, rfl⟩ j
    exact ⟨z j, by simp [zsmul_eq_mul]⟩

theorem augmentedLabel_iff (S : ℕ) (W : Matrix (Fin r) (Fin N) ℤ) (γ : Fin N → G)
    (t : Fin r → ℤ) (α : G) (x : Fin N → ℤ) :
    label (augmentedLabel S W γ) x = augmentedTarget S t α ↔
      label γ x = α ∧ ∃ z : Fin r → ℤ, W *ᵥ x = t + (S : ℤ) • z := by
  rw [augmentedLabel_eq, augmentedTarget, augmentedTarget, Prod.mk.injEq, residue_eq_iff]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Lower bounds on exact gain fibers by rational prices

A threshold version of the mixture LP. At a
given lower bound V the intercept may be taken equal to V minus
the value of the target at the chosen prices.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

/-- Data held fixed while probing costs, targets and pin extensions. -/
structure Fiber (N h r : ℕ) (G : Type) where
  T : Matrix (Fin h) (Fin N) ℤ
  W : Matrix (Fin r) (Fin N) ℤ
  γ : Fin N → G
  f : Fin h → ℤ
  t : Fin r → ℤ
  g : G

variable (P : Fiber N h r G) (I : Box N)

def Fiber.Exact (x : Fin N → ℤ) : Prop :=
  I.Contains x ∧ P.T *ᵥ x = P.f ∧ label P.γ x = P.g ∧ P.W *ᵥ x = P.t

def Fiber.Relaxed (S : ℕ) (x : Fin N → ℤ) : Prop :=
  I.Contains x ∧ P.T *ᵥ x = P.f ∧
    label (augmentedLabel S P.W P.γ) x = augmentedTarget S P.t P.g

/-- The inequality generated by one word of the relaxed problem. -/
def Fiber.Cut (c : Fin N → ℤ) (V : ℤ) (x : Fin N → ℤ) (p : Fin r → ℚ) : Prop :=
  (V : ℚ) + ∑ j, p j * (((P.W *ᵥ x) j : ℚ) - (P.t j : ℚ)) ≤ ((c ⬝ᵥ x : ℤ) : ℚ)

def Fiber.ThresholdAt (S : ℕ) : Prop :=
  ∀ (I : Box N) (c : Fin N → ℤ) (V : ℤ),
    (∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) ↔
      ∃ p : Fin r → ℚ, ∀ x, P.Relaxed I S x → P.Cut c V x p

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Cutting planes for a fixed integral threshold

This is the finite call bound. A restricted linear
feasibility call returns a rational price or proves none exists. The
factor optimizer takes an integral objective and returns a relaxed word
of minimum cost, or none if the relaxed set is empty.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

structure Price (r : ℕ) where
  den : ℤ
  num : Fin r → ℤ
  pos : 0 < den

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def Price.val (p : Price r) (j : Fin r) : ℚ := (p.num j : ℚ) / p.den

def Price.objective (p : Price r) (W : Matrix (Fin r) (Fin N) ℤ)
    (c : Fin N → ℤ) : Fin N → ℤ :=
  p.den • c - Wᵀ *ᵥ p.num

/-- The two calls used by a single iteration. The oracles are functions,
so the recursion can be run with any deterministic implementations. -/
structure Oracles (N r : ℕ) where
  feasible : List (Fin N → ℤ) → Option (Price r)
  minimize : (Fin N → ℤ) → Option (Fin N → ℤ)

namespace Oracles

variable (O : Oracles N r) (P : Fiber N h r G) (I : Box N) (S : ℕ) (c : Fin N → ℤ) (V : ℤ)

def Valid : Prop :=
  (∀ xs, (∀ x ∈ xs, P.Relaxed I S x) →
    match O.feasible xs with
    | none => ¬ ∃ p, ∀ x ∈ xs, P.Cut c V x p
    | some p => ∀ x ∈ xs, P.Cut c V x p.val) ∧
  (∀ b, match O.minimize b with
    | none => ¬ ∃ x, P.Relaxed I S x
    | some x => P.Relaxed I S x ∧ ∀ y, P.Relaxed I S y → b ⬝ᵥ x ≤ b ⬝ᵥ y)

/-- A left result decides the threshold. A right result is a new cutting word. -/
def step (xs : List (Fin N → ℤ)) : Bool ⊕ (Fin N → ℤ) :=
  match O.feasible xs with
  | none => .inl false
  | some p =>
    let b := p.objective P.W c
    match O.minimize b with
    | none => .inl true
    | some x =>
      if p.den * V - p.num ⬝ᵥ P.t ≤ b ⬝ᵥ x then .inl true else .inr x

/-- No answer on exhausted fuel. A successful run never needs more
than one restricted feasibility and one pricing call per unit of fuel. -/
def run : ℕ → List (Fin N → ℤ) → Option Bool
  | 0, _ => none
  | k+1, xs => match O.step P c V xs with
    | .inl b => some b
    | .inr y => run k (y :: xs)

end Oracles

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # An integral objective for the separation call -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} (p : Price r)
  (P : Fiber N h r G) (c : Fin N → ℤ)

theorem Price.value (x : Fin N → ℤ) :
    p.objective P.W c ⬝ᵥ x = p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) := by
  rw [objective, sub_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
    dotProduct_mulVec]

theorem Price.cut_iff (V : ℤ) (x : Fin N → ℤ) :
    P.Cut c V x p.val ↔ p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x := by
  have hd : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  have he : (p.den : ℚ) * (∑ j, p.val j * (((P.W *ᵥ x) j : ℚ) - (P.t j : ℚ))) =
      ((p.num ⬝ᵥ (P.W *ᵥ x) : ℤ) : ℚ) - ((p.num ⬝ᵥ P.t : ℤ) : ℚ) := by
    unfold dotProduct
    rw [Finset.mul_sum, Int.cast_sum, Int.cast_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Price.val,← mul_assoc,mul_div_cancel₀ _ hd.ne',mul_sub,Int.cast_mul,Int.cast_mul]
  rw [Fiber.Cut,← mul_le_mul_iff_right₀ hd,mul_add,he,value]
  have h : ((p.den * V - p.num ⬝ᵥ P.t : ℤ) : ℚ) ≤
      ((p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) : ℤ) : ℚ) ↔
      p.den * V - p.num ⬝ᵥ P.t ≤ p.den * (c ⬝ᵥ x) - p.num ⬝ᵥ (P.W *ᵥ x) := by
    exact_mod_cast Iff.rfl
  rw [← h]
  push_cast
  constructor <;> intro <;> linarith

/-- For a fixed gain the adjusted cost orders words by their original cost. -/
theorem Price.same_gain {x y : Fin N → ℤ} (he : P.W *ᵥ x = P.W *ᵥ y) :
    p.objective P.W c ⬝ᵥ x ≤ p.objective P.W c ⬝ᵥ y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  rw [value,value,he,sub_le_sub_iff_right,mul_le_mul_iff_right₀ p.pos]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Each violated inequality contributes a new gain

Only the cheapest relaxed word at a gain can be returned by pricing.
Once such a word is stored, every later restricted LP covers that gain.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Oracles

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G] {P : Fiber N h r G}
  {I : Box N} {c : Fin N → ℤ} {V : ℤ} {O : Oracles N r}

/-- Every word retained is cheapest at its gain. -/
def Stored (P : Fiber N h r G) (I : Box N) (S : ℕ) (c : Fin N → ℤ)
    (xs : List (Fin N → ℤ)) : Prop :=
  (∀ x ∈ xs, P.Relaxed I S x ∧
    ∀ y, P.Relaxed I S y → P.W *ᵥ y = P.W *ᵥ x → c ⬝ᵥ x ≤ c ⬝ᵥ y) ∧
    (xs.map (P.W *ᵥ ·)).Nodup

variable {xs : List (Fin N → ℤ)}

theorem Stored.add (hs : Stored P I S c xs) {p : Price r} {x : Fin N → ℤ}
    (hx : P.Relaxed I S x)
    (hm : ∀ y, P.Relaxed I S y → p.objective P.W c ⬝ᵥ x ≤ p.objective P.W c ⬝ᵥ y)
    (hp : ∀ y ∈ xs, P.Cut c V y p.val)
    (hv : ¬ p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x) :
    Stored P I S c (x :: xs) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hx,fun z hz he ↦ (p.same_gain P c he.symm).mp (hm z hz)⟩
    · exact hs.1 y hy
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,hs.2⟩
    rintro hmem
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
    have hc := (hs.1 y hy).2 x hx he.symm
    exact hv (((p.cut_iff P c V y).mp (hp y hy)).trans ((p.same_gain P c he).mpr hc))

theorem progress (ht : P.ThresholdAt S) (ho : O.Valid P I S c V)
    (hs : Stored P I S c xs) :
    match O.step P c V xs with
    | .inl b => (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)
    | .inr x => Stored P I S c (x :: xs) := by
  have hp := ho.1 xs fun x hx ↦ (hs.1 x hx).1
  unfold step
  cases he : O.feasible xs with
  | none =>
    rw [he] at hp
    refine ⟨by simp,fun h ↦ ?_⟩
    obtain ⟨p,hp'⟩ := (ht I c V).mp h
    exact (hp ⟨p,fun x hx ↦ hp' x (hs.1 x hx).1⟩).elim
  | some p =>
    rw [he] at hp
    have hm := ho.2 (p.objective P.W c)
    dsimp only
    cases hm' : O.minimize (p.objective P.W c) with
    | none =>
      rw [hm'] at hm
      refine ⟨fun _ ↦ (ht I c V).mpr ⟨p.val,?_⟩,fun _ ↦ rfl⟩
      exact fun x hx ↦ (hm ⟨x,hx⟩).elim
    | some x =>
      rw [hm'] at hm
      dsimp only
      by_cases h : p.den * V - p.num ⬝ᵥ P.t ≤ p.objective P.W c ⬝ᵥ x
      · rw [ite_eq_left h]
        exact ⟨fun _ ↦ (ht I c V).mpr ⟨p.val,fun y hy ↦
          (p.cut_iff P c V y).mpr (h.trans (hm.2 y hy))⟩,fun _ ↦ rfl⟩
      · rw [ite_eq_right h]
        exact hs.add hm.1 hm.2 hp h

end GroupOptimization.DeltaModularIP.Shared.Gain.Oracles

/-! # Integer prices on all gain sites

Extending the objective beyond a pinned binary box makes every gain site
available. The extension separates the box from all other integer points.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

def norm (c : Fin N → ℤ) : ℤ := ∑ i, |c i|

def violation (I : Box N) (x : Fin N → ℤ) : ℤ :=
  ∑ i, (max (I.lower i - x i) 0 + max (x i - I.upper i) 0)

def price (I : Box N) (c x : Fin N → ℤ) : ℤ :=
  c ⬝ᵥ x + (1 + 3 * norm c) * violation I x

/-- Words of a single gain site need not satisfy the box. -/
def Site (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (m : ℕ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G)
    (z : Fin r → ℤ) (x : Fin N → ℤ) : Prop :=
  T *ᵥ x = f ∧ label γ x = g ∧ W *ᵥ x = t + (m : ℤ) • z

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Cost of leaving a pinned interval -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

variable {N : ℕ} (I : Box N) (c x : Fin N → ℤ)

theorem norm_nonneg : 0 ≤ norm c :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem violation_nonneg : 0 ≤ violation I x :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_right ..) (le_max_right ..)

theorem violation_eq_zero : violation I x = 0 ↔ I.Contains x := by
  unfold violation
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ add_nonneg (le_max_right ..) (le_max_right ..))]
  simp only [Finset.mem_univ, forall_true_left, Box.Contains]
  exact forall_congr' fun _ ↦ by omega

/-- Uniform lower bound, with an extra margin for each unit of violation. -/
theorem lower_bound : -norm c + (1 + 2 * norm c) * violation I x ≤ price I c x := by
  let d (i : Fin N) := max (I.lower i - x i) 0 + max (x i - I.upper i) 0
  have coord (i : Fin N) : -|c i| - norm c * d i ≤ c i * x i := by
    have hci : |c i| ≤ norm c :=
      Finset.single_le_sum (f := fun j ↦ |c j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hxi : |x i| ≤ 1 + d i := by
      have := I.bounds i
      unfold d
      rw [abs_le]
      omega
    have hd : 0 ≤ d i := add_nonneg (le_max_right ..) (le_max_right ..)
    have hl := mul_le_mul_of_nonneg_left hxi (abs_nonneg (c i))
    have hr := mul_le_mul_of_nonneg_right hci hd
    have hn := neg_abs_le (c i * x i)
    rw [abs_mul] at hn
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coord i)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h
  change -norm c - norm c * violation I x ≤ c ⬝ᵥ x at h
  unfold price
  linarith

theorem price_in (h : I.Contains x) : price I c x = c ⬝ᵥ x ∧ price I c x ≤ norm c := by
  have he : price I c x = c ⬝ᵥ x := by
    rw [price, (violation_eq_zero I x).mpr h, mul_zero, add_zero]
  refine ⟨he,he.trans_le (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  have hi := h i
  have hb := I.bounds i
  rcases show x i = 0 ∨ x i = 1 by omega with hz | hz
  · rw [hz,mul_zero]
    exact abs_nonneg _
  · rw [hz,mul_one]
    exact le_abs_self _

theorem price_out (h : ¬ I.Contains x) : norm c < price I c x := by
  have hn := mt (violation_eq_zero I x).mp h
  have hm := norm_nonneg c
  have hv := violation_nonneg I x
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ violation I x by omega)
    (show 0 ≤ 1 + 2 * norm c by omega)
  exact lt_of_lt_of_le (by linarith) (lower_bound I c x)

theorem price_bdd : -norm c ≤ price I c x := by
  have hm := norm_nonneg c
  exact (le_add_of_nonneg_right (mul_nonneg (by omega) (violation_nonneg I x))).trans
    (lower_bound I c x)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Reaching all gain sites with the prescribed label -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r m d : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {z : Fin r → ℤ} {x : Fin N → ℤ}

theorem factorial_kills (g : G) : (((Fintype.card G).factorial : ℕ) : ℤ) • g = 0 := by
  rw [Nat.cast_smul_eq_nsmul]
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (Fintype.card_pos (α := G)) le_rfl
  rw [hk, mul_comm, mul_smul, card_nsmul_eq_zero, smul_zero]

/-- Full gain lattice at scale d! and group exponent dividing the group
order together suffice at every multiple of d! · a!. -/
theorem FullGains.zero_label (hW : FullGains T W d)
    (hm : d.factorial * (Fintype.card G).factorial ∣ m) (γ : Fin N → G)
    (u : Fin r → ℤ) :
    ∃ x, T *ᵥ x = 0 ∧ label γ x = 0 ∧ W *ᵥ x = (m : ℤ) • u := by
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨v,hv,hw⟩ := hW ((a : ℤ) • u)
  refine ⟨(((Fintype.card G).factorial : ℕ) : ℤ) • v,?_,?_,?_⟩
  · rw [mulVec_smul, hv, smul_zero]
  · rw [label_smul, factorial_kills]
  · rw [mulVec_smul, hw, ← mul_smul, ← mul_smul, Nat.cast_mul, Nat.cast_mul,
      mul_comm (((Fintype.card G).factorial : ℕ) : ℤ)]

theorem Site.reach (hx : Site T W γ m f t g z x) (hW : FullGains T W d)
    (hm : d.factorial * (Fintype.card G).factorial ∣ m) (u : Fin r → ℤ) :
    ∃ y, Site T W γ m f t g u y := by
  obtain ⟨v,hv,hl,hg⟩ := hW.zero_label hm γ (u - z)
  refine ⟨x + v,?_,?_,?_⟩
  · rw [mulVec_add,hx.1,hv,add_zero]
  · rw [label_add,hx.2.1,hl,add_zero]
  · rw [mulVec_add,hx.2.2,hg,smul_sub,add_assoc,add_sub_cancel]

omit [Fintype G] in
theorem Site.minimum (hsite : ∃ x, Site T W γ m f t g z x) (I : Box N) (c : Fin N → ℤ) :
    ∃ F : ℤ, (∃ x, Site T W γ m f t g z x ∧ F = price I c x) ∧
      ∀ y, Site T W γ m f t g z y → F ≤ price I c y := by
  let P (b : ℤ) := ∃ x, Site T W γ m f t g z x ∧ b = price I c x
  obtain ⟨x,hx⟩ := hsite
  have hb : ∃ b, ∀ a, P a → b ≤ a := by
    refine ⟨-norm c,?_⟩
    rintro a ⟨y,_,rfl⟩
    exact price_bdd I c y
  obtain ⟨b,hb',hmin⟩ := Int.exists_least_of_bdd hb ⟨_,x,hx,rfl⟩
  exact ⟨b,hb',fun y hy ↦ hmin _ ⟨y,hy,rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Redistribution along a coordinate box -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

private theorem positive_part {x y z w : ℤ} (he : z + w = x + y)
    (hl : min x y ≤ z) (hu : z ≤ max x y) :
    max z 0 + max w 0 ≤ max x 0 + max y 0 := by omega

variable {N : ℕ} (I : Box N) (c x y z w : Fin N → ℤ)

/-- Move to two points of the coordinate interval with unchanged sum. -/
theorem violation_between (he : z + w = x + y)
    (h : ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) :
    violation I z + violation I w ≤ violation I x + violation I y := by
  unfold violation
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs : z i + w i = x i + y i := congrFun he i
  have := h i
  rw [add_add_add_comm, add_add_add_comm (max (I.lower i - x i) 0)]
  exact add_le_add (positive_part (by omega) (by omega) (by omega))
    (positive_part (by omega) (by omega) (by omega))

theorem price_between (he : z + w = x + y)
    (h : ∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) :
    price I c z + price I c w ≤ price I c x + price I c y := by
  have hn := norm_nonneg c
  unfold price
  rw [add_add_add_comm, add_add_add_comm (c ⬝ᵥ x), ← dotProduct_add,
    ← dotProduct_add, he, ← mul_add, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (violation_between I x y z w he h)
    (by omega))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Midpoint convexity of minimum penalized prices -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {a b z : Fin r → ℤ} {x y : Fin N → ℤ}

theorem Site.midpoint (hx : Site T W γ m f t g a x) (hy : Site T W γ m f t g b y)
    (hh : Halves T W γ m) (he : a + b = (2 : ℤ) • z) :
    ∃ u v, Site T W γ m f t g z u ∧ Site T W γ m f t g z v ∧ u + v = x + y ∧
      ∀ i, min (x i) (y i) ≤ u i ∧ u i ≤ max (x i) (y i) := by
  have he' : b - a = (2 : ℤ) • (z - a) := by
    rw [two_smul] at he
    rw [two_smul]
    exact sub_eq_iff_eq_add.mpr (by rw [sub_add_sub_comm, ← he]; abel)
  have hgain : W *ᵥ (y - x) = (2 * (m : ℤ)) • (z - a) := by
    rw [mulVec_sub,hy.2.2,hx.2.2,add_sub_add_left_eq_sub,← smul_sub,he',
      ← mul_smul,mul_comm]
  obtain ⟨v,hv,hl,hw,hd⟩ := hh (y-x) (z-a)
    (by rw [mulVec_sub,hy.1,hx.1,sub_self])
    (by rw [label_sub,hy.2.1,hx.2.1,sub_self]) hgain
  have he'' : b - (z - a) = z := by
    rw [two_smul] at he
    rw [sub_sub_eq_add_sub, add_comm b a, he, add_sub_cancel_right]
  refine ⟨x + v,y - v,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,by abel,?_⟩
  · rw [mulVec_add,hx.1,hv,add_zero]
  · rw [label_add,hx.2.1,hl,add_zero]
  · rw [mulVec_add,hx.2.2,hw,add_assoc,← smul_add,add_sub_cancel]
  · rw [mulVec_sub,hy.1,hv,sub_zero]
  · rw [label_sub,hy.2.1,hl,sub_zero]
  · rw [mulVec_sub,hy.2.2,hw,add_sub_assoc,← smul_sub,he'']
  · intro i
    have h := hd i
    simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    omega

theorem minima :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
      (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
      (γ : Fin N → G) (d m : ℕ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G)
      (I : Box N) (c : Fin N → ℤ),
      FullGains T W d → d.factorial * (Fintype.card G).factorial ∣ m →
      Halves T W γ m → (∃ z x, Site T W γ m f t g z x) →
      ∃ F : (Fin r → ℤ) → ℤ,
        (∀ z, (∃ x, Site T W γ m f t g z x ∧ F z = price I c x) ∧
          ∀ x, Site T W γ m f t g z x → F z ≤ price I c x) ∧
        ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y := by
  rintro N h r G _ _ T W γ d m f t g I c hW hm hh ⟨z,x,hx⟩
  choose F hf hmin using fun u ↦ Site.minimum (hx.reach hW hm u) I c
  refine ⟨F,fun u ↦ ⟨hf u,hmin u⟩,?_⟩
  intro a b s hs
  obtain ⟨x,hx,ex⟩ := hf a
  obtain ⟨y,hy,ey⟩ := hf b
  obtain ⟨u,v,hu,hv,he,hd⟩ := hx.midpoint hy hh hs
  rw [two_mul,ex,ey]
  exact (add_le_add (hmin s u hu) (hmin s v hv)).trans
    (price_between I c x y u v he hd)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Recovering a binary word by pinning

The final decision-to-search step. The decision
test is true when every exact word costs at least V + 1. The run records
the boxes tested in chronological order.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

/-- Pin at an endpoint of the current interval, retaining prior pins. -/
def Box.pinAt (I : Box N) (i : Fin N) (high : Bool) : Box N where
  lower := Function.update I.lower i (if high then I.upper i else I.lower i)
  upper := Function.update I.upper i (if high then I.upper i else I.lower i)
  bounds := by
    intro j
    by_cases e : j = i
    · subst j
      have := I.bounds i
      cases high <;> simp <;> omega
    · simpa [e] using I.bounds j

variable (test : Box N → Bool)

/-- One test of the lower endpoint per coordinate. Move to the upper
endpoint only when the lower one excludes every word within budget. -/
def pinSteps : List (Fin N) → Box N → Box N × List (Box N)
  | [], I => (I, [])
  | i :: is, I =>
    let Q := I.pinAt i false
    let next := I.pinAt i (test Q)
    let result := pinSteps is next
    (result.1, Q :: result.2)

def pinRun (I : Box N) : Option (Fin N → ℤ) × List (Box N) :=
  if test I then (none, [I]) else
    let result := pinSteps test (List.finRange N) I
    (some result.1.lower, I :: result.2)

def pin (I : Box N) : Option (Fin N → ℤ) := (pinRun test I).1

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A single decision preserves a word within budget -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem Box.pinAt_iff (I : Box N) (i : Fin N) (high : Bool) (x : Fin N → ℤ) :
    (I.pinAt i high).Contains x ↔
      I.Contains x ∧ x i = if high then I.upper i else I.lower i := by
  constructor
  · intro h
    have he := h i
    simp only [pinAt, Function.update_self] at he
    refine ⟨?_, le_antisymm he.2 he.1⟩
    intro j
    by_cases hj : j = i
    · subst j
      have := I.bounds i
      split at he <;> omega
    · simpa [pinAt, hj] using h j
  · rintro ⟨hx, he⟩ j
    by_cases hj : j = i
    · subst j
      simp [pinAt, he]
    · simpa [pinAt, hj] using hx j

theorem Fiber.exact_pinAt_iff (P : Fiber N h r G) (I : Box N) (i : Fin N) (high : Bool)
    (x : Fin N → ℤ) :
    P.Exact (I.pinAt i high) x ↔
      P.Exact I x ∧ x i = if high then I.upper i else I.lower i := by
  rw [Exact, Box.pinAt_iff, Exact]
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
  (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)

include ht in
theorem test_false_iff :
    test I = false ↔ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  rw [Bool.eq_false_iff, ne_eq, ht, not_forall]
  simp only [not_imp, Int.not_le, Int.lt_add_one_iff]

include ht in
theorem pin_step (i : Fin N) (hex : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    ∃ x, P.Exact (I.pinAt i (test (I.pinAt i false))) x ∧ c ⬝ᵥ x ≤ V := by
  cases he : test (I.pinAt i false) with
  | false => exact (test_false_iff P _ c V test ht).mp he
  | true =>
    obtain ⟨x, hx, hc⟩ := hex
    have hne : x i ≠ I.lower i := by
      intro hlow
      have h := (ht _).mp he x ((P.exact_pinAt_iff I i false x).mpr ⟨hx, hlow⟩)
      omega
    refine ⟨x, (P.exact_pinAt_iff I i true x).mpr ⟨hx, ?_⟩, hc⟩
    change x i = I.upper i
    have := hx.1 i
    have := I.bounds i
    omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The query count and correctness of a full sweep -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem pinSteps_count (test : Box N → Bool) (is : List (Fin N)) (I : Box N) :
    (pinSteps test is I).2.length = is.length := by
  induction is generalizing I with
  | nil => rfl
  | cons i is ih => simp only [pinSteps, List.length_cons, ih]

theorem pin_count (test : Box N → Bool) (I : Box N) :
    (pinRun test I).2.length ≤ N + 1 := by
  cases h : test I <;> simp [pinRun, h, pinSteps_count]

/-- It is enough to sweep a list covering the coordinates still free.
After the last pin, the lower endpoint vector is the unique word left. -/
theorem pinSteps_correct (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
    (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)
    (is : List (Fin N)) (hfix : ∀ i, i ∉ is → I.lower i = I.upper i)
    (hex : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    P.Exact I (pinSteps test is I).1.lower ∧ c ⬝ᵥ (pinSteps test is I).1.lower ≤ V := by
  induction is generalizing I with
  | nil =>
    obtain ⟨x, hx, hc⟩ := hex
    have he : x = I.lower := by
      funext i
      have := hfix i (by simp)
      have := hx.1 i
      omega
    subst x
    exact ⟨hx, hc⟩
  | cons i is ih =>
    let b := test (I.pinAt i false)
    have hf : ∀ j, j ∉ is → (I.pinAt i b).lower j = (I.pinAt i b).upper j := by
      intro j hj
      by_cases he : j = i
      · simp [Box.pinAt, he]
      · simpa [Box.pinAt, he] using hfix j (by simp [he, hj])
    obtain ⟨hx, hc⟩ := ih (I.pinAt i b) hf (pin_step P I c V test ht i hex)
    exact ⟨((P.exact_pinAt_iff I i b _).mp hx).1, hc⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Witness and optimizer recovery from a threshold test -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

section Correctness

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (V : ℤ)
  (test : Box N → Bool) (ht : ∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x)

include ht

theorem pin_none_iff :
    pin test I = none ↔ ¬ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  rw [← test_false_iff P I c V test ht]
  cases he : test I <;> simp [pin, pinRun, he]

theorem pin_some (x : Fin N → ℤ) (hx : pin test I = some x) :
    P.Exact I x ∧ c ⬝ᵥ x ≤ V := by
  cases he : test I with
  | true => simp [pin, pinRun, he] at hx
  | false =>
    simp [pin, pinRun, he] at hx
    subst x
    exact pinSteps_correct P I c V test ht (List.finRange N)
      (fun i hi ↦ False.elim (hi (List.mem_finRange i)))
      ((test_false_iff P I c V test ht).mp he)

theorem pin_optimal (hlower : ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)
    (hreach : ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) :
    ∃ x, pin test I = some x ∧ P.Exact I x ∧ c ⬝ᵥ x = V ∧
      ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  cases he : pin test I with
  | none => exact False.elim ((pin_none_iff P I c V test ht).mp he hreach)
  | some x =>
    obtain ⟨hx, hc⟩ := pin_some P I c V test ht x he
    exact ⟨x, rfl, hx, le_antisymm hc (hlower x hx), fun y hy ↦ hc.trans (hlower y hy)⟩

end Correctness

theorem pinning :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G)
      (I : Box N) (c : Fin N → ℤ) (V : ℤ) (test : Box N → Bool),
      (∀ J, test J = true ↔ ∀ x, P.Exact J x → V + 1 ≤ c ⬝ᵥ x) →
      (pinRun test I).2.length ≤ N + 1 ∧
      (pin test I = none ↔ ¬ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) ∧
      (∀ x, pin test I = some x → P.Exact I x ∧ c ⬝ᵥ x ≤ V) ∧
      ((∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) → (∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ V) →
        ∃ x, pin test I = some x ∧ P.Exact I x ∧ c ⬝ᵥ x = V ∧
          ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := by
  intro N h r G _ P I c V test ht
  exact ⟨pin_count test I, pin_none_iff P I c V test ht,
    pin_some P I c V test ht, pin_optimal P I c V test ht⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Integer threshold search on an exact gain fiber

An alternative value step before the bit recovery.
A query above every possible cost detects infeasibility. Otherwise the
two endpoints bracket the largest valid lower bound. The run records
actual queries in chronological order.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N : ℕ} (test : ℤ → Bool)

/-- Search an interval with an accepted left endpoint and a rejected
right endpoint. Stop as soon as there is no interior integer. -/
def valueSteps : ℕ → ℤ → ℤ → ℤ × List ℤ
  | 0, lo, _ => (lo, [])
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      let result := if test mid then valueSteps fuel mid hi else valueSteps fuel lo mid
      (result.1, mid :: result.2)
    else (lo, [])

def bestRun (c : Fin N → ℤ) : Option ℤ × List ℤ :=
  let m := norm c
  if test (m + 1) then (none, [m + 1]) else
    let result := valueSteps test (2 * m.natAbs).size (-m) (m + 1)
    (some result.1, (m + 1) :: result.2)

def bestValue (c : Fin N → ℤ) : Option ℤ := (bestRun test c).1

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Bisection of an integer interval

With fuel f an interval of width at most 2^f can be reduced to adjacent
endpoints of opposite answers. This requires only endpoint conditions.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

variable (test : ℤ → Bool)

theorem valueSteps_length (fuel : ℕ) (lo hi : ℤ) :
    (valueSteps test fuel lo hi).2.length ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [valueSteps]
  | succ n ih =>
    rw [valueSteps]
    split
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)
    · simp

theorem valueSteps_endpoints (fuel : ℕ) (lo hi : ℤ)
    (hlt : lo < hi) (hw : hi - lo ≤ (2 : ℤ) ^ fuel)
    (hl : test lo = true) (hh : test hi ≠ true) :
    let v := (valueSteps test fuel lo hi).1
    test v = true ∧ test (v + 1) ≠ true := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    exact ⟨hl, by simpa only [valueSteps, show lo + 1 = hi by omega] using hh⟩
  | succ n ih =>
    rw [pow_succ] at hw
    rw [valueSteps]
    split
    · dsimp only
      split
      · next hm => exact ih _ _ (by omega) (by omega) hm hh
      · next hm => exact ih _ _ (by omega) (by omega) hl hm
    · exact ⟨hl, by simpa only [show lo + 1 = hi by omega] using hh⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Exact integer values from a lower bound oracle -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]

theorem bestRun_length (test : ℤ → Bool) (c : Fin N → ℤ) :
    (bestRun test c).2.length ≤ (2 * (norm c).natAbs).size + 1 := by
  unfold bestRun
  dsimp only
  split
  · simp
  · exact Nat.succ_le_succ (valueSteps_length _ _ _ _)

private theorem enough_fuel (m : ℤ) :
    m + 1 - -m ≤ (2 : ℤ) ^ (2 * m.natAbs).size := by
  have h : 2 * m.natAbs < 2 ^ (2 * m.natAbs).size := Nat.size_le.mp le_rfl
  have hi : (2 : ℤ) * m.natAbs < 2 ^ (2 * m.natAbs).size := by exact_mod_cast h
  omega

variable (P : Fiber N h r G) (I : Box N) (c : Fin N → ℤ) (test : ℤ → Bool)
  (ht : ∀ V, test V = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x)

include ht in
theorem bestValue_none : bestValue test c = none ↔ ¬ ∃ x, P.Exact I x := by
  suffices test (norm c + 1) = true ↔ ¬ ∃ x, P.Exact I x by
    simpa [bestValue, bestRun, apply_ite Prod.fst] using this
  constructor
  · intro hn
    rintro ⟨x,hx⟩
    have h := (ht _).mp hn x hx
    obtain ⟨he, hu⟩ := price_in I c x hx.1
    omega
  · exact fun hn => (ht _).mpr fun x hx => (hn ⟨x,hx⟩).elim

include ht in
theorem bestValue_some (v : ℤ) (hv : bestValue test c = some v) :
    (∀ x, P.Exact I x → v ≤ c ⬝ᵥ x) ∧ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ v := by
  have hl : test (-norm c) = true := by
    refine (ht _).mpr fun x hx => ?_
    exact (price_bdd I c x).trans_eq (price_in I c x hx.1).1
  unfold bestValue bestRun at hv
  dsimp only at hv
  split at hv
  · contradiction
  next hh =>
    have hn := norm_nonneg c
    have h := valueSteps_endpoints test _ _ _ (by omega) (enough_fuel (norm c)) hl hh
    dsimp only at h
    rw [Option.some.inj hv] at h
    refine ⟨(ht _).mp h.1, ?_⟩
    by_contra hn'
    refine h.2 ((ht _).mpr fun x hx => ?_)
    have : ¬ c ⬝ᵥ x ≤ v := fun hle => hn' ⟨x,hx,hle⟩
    omega

theorem valueSearch :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G)
      (I : Box N) (c : Fin N → ℤ) (test : ℤ → Bool),
      (∀ V, test V = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) →
      (bestRun test c).2.length ≤ (2 * (norm c).natAbs).size + 1 ∧
      (bestValue test c = none ↔ ¬ ∃ x, P.Exact I x) ∧
      (∀ v, bestValue test c = some v →
        (∀ x, P.Exact I x → v ≤ c ⬝ᵥ x) ∧ ∃ x, P.Exact I x ∧ c ⬝ᵥ x ≤ v) :=
  fun P I c test ht => ⟨bestRun_length test c, bestValue_none P I c test ht,
    bestValue_some P I c test ht⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Exact gain pricing relative to factor optimization

A threshold query uses at most one plus the gain-box cardinality
iterations. The trace records the box and price threshold of each query.
The growth in the number of thresholds is logarithmic in the cost range.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r : ℕ} {G : Type} [AddCommGroup G]
  (P : Fiber N h r G) (c : Fin N → ℤ)

def Fiber.Optimal (I : Box N) : Option (Fin N → ℤ) → Prop
  | none => ¬ ∃ x, P.Exact I x
  | some x => P.Exact I x ∧ ∀ y, P.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Returns the solution or infeasibility, together with the sequence of tests. -/
def recover (f : Box N → ℤ → Bool) (I : Box N) :
    Option (Fin N → ℤ) × List (Box N × ℤ) :=
  let search := bestRun (f I) c
  let initial := search.2.map fun t ↦ (I,t)
  match search.1 with
  | none => (none,initial)
  | some v =>
    let pins := pinRun (fun J ↦ f J (v+1)) I
    (pins.1,initial ++ pins.2.map fun J ↦ (J,v+1))

abbrev Calls (N r : ℕ) := Box N → ℤ → Oracles N r

def decideAt (O : Calls N r) (M : ℕ) (I : Box N) (V : ℤ) : Bool :=
  ((O I V).run P c V ((2*N*M+1)^r + 1) []).getD false

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Restricted rational price feasibility

This pricing call uses rational LP feasibility.
The caller supplies the index and register units from
the original pricing input, e.g. a positive dimension and a nonempty
vector of fractions with unit denominators. This keeps the literal-free
machine unchanged even when the restricted list is empty.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {q r : ℕ}

/-- A positive integral denominator in a rational register, then the numerators. -/
def Price.encode (p : Price r) : Value :=
  .pair (.rat (p.den : ℚ)) (.integerVector p.num)

def priceInput (B : ℕ) (A : Mat ℤ q r) (b : Vec ℤ q) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.idx B) (.idx r)) (.pair (.integerMatrix A) (.integerVector b)))

def priceReply (A : Mat ℤ q r) (b : Vec ℤ q) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ p : Vec ℚ r, overQ A *ᵥ p ≤ intVec ℚ b) ∨
    ∃ p : Price r, out = withResult p.encode ∧ overQ A *ᵥ p.val ≤ intVec ℚ b

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Conversion between Paper II fractions and prices

The right side enters with unit denominators. The price leaves with
the product of all denominators, including the empty product.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PriceLP

open Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

variable {n : ℕ}

def rhs (b : Vec ℤ n) : Fractions n :=
  ⟨b, fun _ => 1, fun _ => Nat.one_pos⟩

theorem rhs_val (b : Vec ℤ n) : (rhs b).val = intVec ℚ b := by
  funext i
  simp [rhs, Fractions.val, intVec]

def price (v : Fractions n) : Price n :=
  ⟨factor v, clearVec v, by exact_mod_cast positive v⟩

theorem price_val (v : Fractions n) : (price v).val = v.val := by
  funext i
  have h : (clearVec v i : ℚ) = (factor v : ℚ) * v.val i := congrFun (cleared v) i
  simp only [Price.val, price, Int.cast_natCast, h]
  exact mul_div_cancel_left₀ _ (posQ v).ne'

variable {Ω : Type} {E : Env Ω} {r : Ω → ℕ}

theorem rhsAct {b : ∀ i, Vec ℤ (r i)}
    (u : Act E (fun _ => Seed.seed true)) (hb : Act E (fun i => .integerVector (b i))) :
    Act E (fun i => .fractions (rhs (b i))) := by
  refine mapAct u hb fun D h => ?_
  have ones : SP D (fun i => .rats (fun _ : Fin (r i) => (↑(1 : ℕ) : ℚ))) :=
    h.len.vector fun F _ _ => (Run.oneQ F).congr fun _ => by simp
  exact h.both ones

theorem priceAct {v : ∀ i, Fractions (r i)}
    (u : Act E (fun _ => Seed.seed true)) (hv : Act E (fun i => .fractions (v i))) :
    Act E (fun i => (price (v i)).encode) := by
  refine mapAct u hv fun _ h => ?_
  refine ((factors h).both (clearProgram h)).congr fun i => ?_
  simp [price, Price.encode]

theorem zeroAct (u : Act E (fun _ => Seed.seed true))
    (hr : Act E (fun i => .idx (r i))) :
    Act E (fun i => (Price.mk 1 (0 : Vec ℤ (r i)) (by decide)).encode) := by
  refine mapAct u hr fun D h => ?_
  exact ((Run.oneQ D).both (zeroProgram h)).congr fun _ => by simp [Price.encode]

end GroupOptimization.DeltaModularIP.Shared.Gain.PriceLP

end

/-! # Calling Paper II Claim E.B on a nonempty list of cuts

The feasibility bit controls the branch. A Farkas certificate rules
out every rational price. Only the positive branch reads a point and
clears its denominators.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PriceLP

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

structure Request where
  q : ℕ
  r : ℕ
  B : ℕ
  A : Mat ℤ q r
  b : Vec ℤ q
  small : ∀ i j, (A i j).natAbs.size ≤ B

namespace Request

def size (I : Request) := I.q + I.r + I.B
def src (I : Request) := priceInput I.B I.A I.b
def accept (I : Request) := priceReply I.A I.b

theorem decode (I : Request) (hne : I.q ≠ 0) {out : Value}
    (h : FeasibilityReply I.A (rhs I.b).val out) :
    ∃ (tag : Bool) (payload : Value), out = .pair (.bit tag) payload ∧
      (tag = true → ∃ v : Fractions I.r,
        payload = .fractions v ∧ overQ I.A *ᵥ v.val ≤ intVec ℚ I.b) ∧
      (tag ≠ true → ¬ ∃ x, overQ I.A *ᵥ x ≤ intVec ℚ I.b) := by
  rw [rhs_val] at h
  rcases h with ⟨y, hy, hf⟩ | ⟨v, hv, _, hp, _⟩
  · exact ⟨false, _, hy, by simp, fun _ => noPoint hf⟩
  · simp only [hne, ite_false] at hv
    exact ⟨true, _, hv, fun _ => ⟨v, rfl, hp⟩, by simp⟩

variable {Ω : Type} {E : Env Ω} {I : Ω → Request}

theorem call (arg : Act E (fun i => (I i).src)) (hne : ∀ i, (I i).q ≠ 0) :
    Computes E (fun i => (I i).accept) := by
  have u : Act E (fun _ => Seed.seed true) := arg.fst
  have dim := ((indexBound arg.snd.snd.snd.len).add (indexBound arg.snd.fst.snd)).add
    (indexBound arg.snd.fst.fst)
  have input := arg.snd.fst.pair (arg.snd.snd.fst.pair (rhsAct u arg.snd.snd.snd))
  obtain ⟨code, d, e, run⟩ := feasibilityAndRecovery.1
  obtain ⟨out, ho, ok⟩ := subroutine input dim fun i =>
    run _ _ _ (I i).A (rhs (I i).b) (I i).small
  choose tag payload he yes no using fun i => decode (I i) (hne i) (ok i)
  have data := actCongr ho he
  let C := fun i => tag i = true
  have test : Act E (fun i => .bit (decide (C i))) :=
    actCongr data.fst fun i => by simp [C]
  refine branchAct (C := C) test ?_ ?_
  · choose v hv hp using fun i : {i // C i} => yes i.val i.property
    have point := actCongr (actOn data.snd C) hv
    have enc := priceAct (v := v) (actOn u C) point
    have flag := actOn (arg.snd.fst.snd.bool true) C
    refine ⟨_, flag.pair enc, fun i => Or.inr ⟨price (v i), rfl, ?_⟩⟩
    rw [price_val]
    exact hp i
  · have flag := actOn (arg.snd.fst.snd.bool false) (fun i => ¬ C i)
    exact ⟨_, flag.pair flag, fun i => Or.inl ⟨rfl, no i.val i.property⟩⟩

end Request

end GroupOptimization.DeltaModularIP.Shared.Gain.PriceLP

end

/-! # A single timed program for restricted price feasibility

The empty list needs no call to the feasibility algorithm. The column
count in the input lets the program write all the zero numerators.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Polyhedra GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

namespace PriceLP.Request

theorem words : Time size (fun i => i.src.words) := by
  have hq : Time size q := Small.base.mono fun i => by unfold size; omega
  have hr : Time size r := Small.base.mono fun i => by unfold size; omega
  have hB : Time size B := Small.base.mono fun _ => Nat.le_add_left ..
  have seed : Time size (fun _ => 4) := .const 4
  have row := (hr.add hr).add (.const 1)
  have mat := ((hq.mul row).add hq).add (.const 1)
  have vec := (hq.add hq).add (.const 1)
  have header := ((hB.add (.const 1)).add (hr.add (.const 1))).add (.const 1)
  simp only [src, priceInput, Value.integerMatrix, Value.words, Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (seed.add ((header.add ((mat.add vec).add (.const 1))).add (.const 1))).add (.const 1)

theorem program {Ω : Type} {E : Env Ω} {I : Ω → Request}
    (arg : Act E (fun i => (I i).src)) : Computes E (fun i => (I i).accept) := by
  let C := fun i => (I i).q = 0
  refine branchAct (C := C) arg.snd.snd.snd.len.empty ?_ ?_
  · have unit : Act E (fun _ => Seed.seed true) := arg.fst
    have n := actOn arg.snd.fst.snd C
    have z := zeroAct (actOn unit C) n
    refine ⟨_, (n.bool true).pair z, fun i =>
      Or.inr ⟨⟨1, 0, by decide⟩, rfl, fun j => ?_⟩⟩
    exact (Nat.not_lt_zero j.val (i.property ▸ j.isLt)).elim
  · exact call (I := fun i : {i // ¬ C i} => I i.val)
      (actOn arg (fun i => ¬ C i)) (fun i => i.property)

end PriceLP.Request

open PriceLP.Request

/-- Only matrix entry widths count towards the operation parameter.
The register bound also takes account of the integer right side. -/
theorem priceLP :
    open Matrix in
    ∃ (code : ICode) (d e : ℕ), ∀ (q r B : ℕ) (A : Mat ℤ q r) (b : Vec ℤ q),
      (∀ i j, (A i j).natAbs.size ≤ B) →
      Runs code d e (q + r + B) (priceInput B A b) (priceReply A b) := by
  let E := make size src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out, ho, ok⟩ := program (I := id) arg
  obtain ⟨code, d, e, run⟩ :=
    Act.finish (N := size) (src := src) (h := words) (accept := accept) ho ok
  exact ⟨code, d, e, fun q r B A b h => run ⟨q, r, B, A, b, h⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Machine interfaces for constrained pricing

An internal request carries the seeded input of the restricted LP,
the complete algebraic data and any auxiliary factor representation.
The same factor representation works for arbitrary pin changes and costs.
All procedures below are ordinary oracle-free integer programs.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

def Box.input {N : ℕ} (I : Box N) : Value :=
  .pair (.integerVector I.lower) (.integerVector I.upper)

/-- The extra data can encode the supplied comparison or a decomposition. -/
structure Task where
  n : ℕ
  h : ℕ
  r : ℕ
  L : Labelling.{0} n
  T : Matrix (Fin h) (Fin n) ℤ
  W : Matrix (Fin r) (Fin n) ℤ
  f : Fin h → ℤ
  t : Fin r → ℤ
  S : ℕ
  extra : Value

namespace Task

variable (J : Task)

def fiber : Fiber J.n J.h J.r J.L.G := ⟨J.T,J.W,J.L.γ,J.f,J.t,J.L.r⟩

def data : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.pair (.integerMatrix J.W) (.integerVector J.t))
    (.pair (.idx J.S) (.pair J.L.input
      (.pair (.integerMatrix J.T) (.pair (.integerVector J.f) J.extra)))))

def query (I : Box J.n) (c : Fin J.n → ℤ) : Value :=
  .pair J.data (.pair I.input (.integerVector c))

def test (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Value :=
  .pair (J.query I c) (.rat V)

/-- Restrictions independent of the objective and pins. -/
def Good (R M : ℕ) : Prop :=
  J.r ≤ R ∧ (∀ i j, |J.W i j| ≤ (M : ℤ)) ∧
    (∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)) ∧ J.fiber.ThresholdAt J.S

def lower (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Prop :=
  ∀ x, J.fiber.Exact I x → V ≤ c ⬝ᵥ x

def optimal (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.fiber.Exact I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.fiber.Exact I x ∧
    ∀ y, J.fiber.Exact I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

def relaxed (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.fiber.Relaxed I J.S x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.fiber.Relaxed I J.S x ∧
    ∀ y, J.fiber.Relaxed I J.S y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Task

variable {Ω : Type} (J : Ω → Task)

/-- Charge time to the words and maximum register width of the actual request. -/
def cost (v : Value) : ℕ := v.words + v.width

def FactorCode : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (b : Fin (J i).n → ℤ),
    let x := (J i).query I b
    Runs q d e (cost x) x ((J i).relaxed I b)

def DecisionCode : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ) (V : ℤ),
    let x := (J i).test I c V
    Runs q d e (cost x) x fun out ↦
      ∃ b : Bool, out = .bit b ∧ (b = true ↔ (J i).lower I c V)

/-- A separate code may be chosen for each fixed cost-width degree. -/
def ExactCode : Prop :=
  ∀ k : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ),
    (2 * (norm c).natAbs).size ≤ ((J i).n + 2)^k →
    let x := (J i).query I c
    Runs q d e (cost x) x ((J i).optimal I c)

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Using one threshold routine on any family of calls -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open scoped Classical

variable {Ω Ξ : Type} {J : Ω → Task} {x : Ξ → Value}

def Task.answer (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) : Bool :=
  decide (J.lower I c V)

theorem Task.answer_iff (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ) :
    J.answer I c V = true ↔ ∀ y, J.fiber.Exact I y → V ≤ c ⬝ᵥ y := by
  exact decide_eq_true_iff

theorem DecisionCode.call (h : DecisionCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    (arg : Binary x (fun i ↦ (J (π i)).test (I i) (c i) (V i))) :
    Binary x (fun i ↦ .bit ((J (π i)).answer (I i) (c i) (V i))) := by
  obtain ⟨q,d,e,run⟩ := h
  refine arg.seq (Binary.of_runs (q := q) (d := d) (e := e) ?_)
  intro i
  obtain ⟨t,v,he,hn,ht,hb,b,hv,hc⟩ := run (π i) (I i) (c i) (V i)
  refine ⟨t,v,he,hn,ht,hb,?_⟩
  rw [hv,Task.answer]
  simp [← hc]

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Continuing after a tagged answer

Each branch can use the mathematical witness justified by its own tag.
It receives only the encoded payload on the machine.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine TrimodularIP.Margin

theorem tagged {Ω : Type} {src y : Ω → Value} {ok : Ω → Value → Prop}
    {A B : Ω → Type} (left : ∀ i, A i → Value) (right : ∀ i, B i → Value)
    (code : Binary src y)
    (sound : ∀ i, (∃ a : A i, y i = .pair (.bit false) (left i a)) ∨
      (∃ b : B i, y i = .pair (.bit true) (right i b)))
    (neg : ∀ {Ξ : Type} (π : Ξ → Ω) (a : ∀ i, A (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ left (π i) (a i)) →
        Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)))
    (pos : ∀ {Ξ : Type} (π : Ξ → Ω) (b : ∀ i, B (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ right (π i) (b i)) →
        Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i))) :
    Procedure src ok := by
  have aux (i) : ∃ (t : Bool) (z : Value), y i = .pair (.bit t) z ∧
      (t = false → ∃ a, z = left i a) ∧ (t = true → ∃ b, z = right i b) := by
    rcases sound i with ⟨a,h⟩ | ⟨b,h⟩
    · exact ⟨false,_,h,fun _ ↦ ⟨a,rfl⟩,by simp⟩
    exact ⟨true,_,h,by simp,fun _ ↦ ⟨b,rfl⟩⟩
  choose t z he hl hr using aux
  have hy := code.congr he
  refine Procedure.branch (C := fun i ↦ t i = true) (hy.fst.congr fun _ ↦ by simp) ?_ ?_
  · let π := Subtype.val (p := fun i ↦ t i = true)
    choose b hb using fun i ↦ hr (π i) i.property
    exact pos π b ((hy.snd.pull π).congr hb)
  · let π := Subtype.val (p := fun i ↦ ¬ t i = true)
    choose a ha using fun i ↦ hl (π i) (Bool.eq_false_iff.mpr i.property)
    exact neg π a ((hy.snd.pull π).congr ha)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Counted binary-time loops with relational updates

A single body handles all admissible states, including states outside
the eventual trajectory. This allows each LP or optimization reply to
be specified by a predicate rather than a canonical tie-breaking rule.
The walk is the one from the trimodular representative algorithm.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine
open TrimodularIP.Margin TrimodularIP.RepresentativeCode

theorem binaryIterate {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {X : Ω → ℕ → Type}
    {enc : ∀ u k, X u k → Value} {init : ∀ u, X u 0}
    (count : Binary src (fun u ↦ .idx (n u))) (start : Binary src (fun u ↦ enc u 0 (init u)))
    (store : Time (fun i : States n X ↦ size (src i.1.1))
      (fun i ↦ size (enc i.1.1 i.1.2.val i.2)))
    (body : ∃ next : ∀ i : States n X, X i.1.1 (i.1.2.val + 1),
      Binary (fun i ↦ .pair (src i.1.1) (.pair (.idx i.1.2.val) (enc i.1.1 i.1.2.val i.2)))
        (fun i ↦ enc i.1.1 (i.1.2.val + 1) (next i))) :
    ∃ out : ∀ u, X u (n u), Binary src (fun u ↦ enc u (n u) (out u)) := by
  obtain ⟨next,hn⟩ := body
  let w := TrimodularIP.RepresentativeCode.walk n X init next
  let s := fun u k ↦ if h : k ≤ n u then enc u k (w u k h) else Value.idx 0
  let f := fun i : Steps n ↦ (⟨i,w i.1 i.2.val i.2.isLt.le⟩ : States n X)
  have hf (i : Steps n) : s i.1 i.2.val = enc i.1 i.2.val (f i).2 :=
    dite_eq_left i.2.isLt.le
  refine ⟨fun u ↦ w u _ le_rfl,?_⟩
  suffices Binary src (fun u ↦ s u (n u)) from this.congr fun u ↦ dite_eq_left le_rfl
  refine Binary.loop (v := s) count (start.congr fun u ↦ ?_) ?_ ?_
  · simp [s,w,TrimodularIP.RepresentativeCode.walk]
  · exact (store.pull f).mono fun i ↦ by rw [hf]
  · have a := Binary.arg (fun i : Steps n ↦ src i.1)
      (fun i ↦ .pair (.idx i.2.val) (s i.1 i.2.val))
    have inp := a.fst.pair (a.snd.fst.pair (a.snd.snd.congr hf))
    refine (inp.seq (hn.pull f)).congr fun i ↦ ?_
    unfold s
    rw [dite_eq_left (show i.2.val + 1 ≤ n i.1 from i.2.isLt)]
    rfl

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Exact pricing with unrestricted integer costs

The factor routine and the exact routine use the same request.
The latter enforces the gain equations over the integers.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine GroupConstrainedIP

def UnrestrictedCode {Ω : Type} (J : Ω → Task) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ i (I : Box (J i).n) (c : Fin (J i).n → ℤ),
    let x := (J i).query I c
    Runs q d e (cost x) x ((J i).optimal I c)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # The scalar case of conformal splitting

When the comparison equations are TU and the gain has one row, a
positive conformal circuit suffices at each step. This special case
avoids any rounding theorem for several gains.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Circuits

variable {N h : ℕ}

/-- A positive scalar gain admits a small positive increment inside the
signed coordinate box. The sign of the input may be reversed. -/
def SmallStep (T : Matrix (Fin h) (Fin N) ℤ) (w : Fin N → ℤ) (d : ℕ) : Prop :=
  ∀ u : Fin N → ℤ, T *ᵥ u = 0 → 0 < w ⬝ᵥ u →
    ∃ v, T *ᵥ v = 0 ∧ 0 < w ⬝ᵥ v ∧ w ⬝ᵥ v ≤ (d : ℤ) ∧
      ∀ j, min 0 (u j) ≤ v j ∧ v j ≤ max 0 (u j)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Word sets, labels and exact gain certificates -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r S : ℕ} {G : Type} [AddCommGroup G]
  {P : Fiber N h r G} {I : Box N} {x : Fin N → ℤ}

theorem Box.Contains.binary (hx : I.Contains x) (i : Fin N) : x i = 0 ∨ x i = 1 := by
  have := I.bounds i
  have := hx i
  omega

theorem Box.finite {Q : (Fin N → ℤ) → Prop} (h : ∀ x, Q x → I.Contains x) :
    Finite {x // Q x} := by
  let f (x : {x // Q x}) (i : Fin N) : Bool := decide (x.val i = 1)
  apply Finite.of_injective f
  intro a b he
  ext i
  have hh := congrFun he i
  have ha := (h _ a.property).binary i
  have hb := (h _ b.property).binary i
  simp [f] at hh
  omega

theorem Fiber.relaxed_iff :
    P.Relaxed I S x ↔ I.Contains x ∧ P.T *ᵥ x = P.f ∧ label P.γ x = P.g ∧
      ∃ z : Fin r → ℤ, P.W *ᵥ x = P.t + (S : ℤ) • z := by
  rw [Fiber.Relaxed, augmentedLabel_iff]

theorem Fiber.Exact.relaxed (hx : P.Exact I x) (S : ℕ) : P.Relaxed I S x :=
  Fiber.relaxed_iff.mpr ⟨hx.1,hx.2.1,hx.2.2.1,0,by rw [smul_zero,add_zero,hx.2.2.2]⟩

theorem Fiber.Cut.lower {c : Fin N → ℤ} {V : ℤ} {p : Fin r → ℚ}
    (hc : P.Cut c V x p) (hx : P.Exact I x) : V ≤ c ⬝ᵥ x := by
  have : (V : ℚ) ≤ ((c ⬝ᵥ x : ℤ) : ℚ) := by simpa [Fiber.Cut,hx.2.2.2] using hc
  exact_mod_cast this

/-- The zero-row case needs no splitting hypothesis. -/
theorem Fiber.no_gains (P : Fiber N h 0 G) (S : ℕ) : P.ThresholdAt S := by
  intro I c V
  constructor
  · intro lower
    refine ⟨0,fun x hx ↦ ?_⟩
    obtain ⟨h₁,h₂,h₃,_⟩ := Fiber.relaxed_iff.mp hx
    have h := lower x ⟨h₁,h₂,h₃,Subsingleton.elim _ _⟩
    simp [Fiber.Cut]
    exact h
  · rintro ⟨p,hp⟩ x hx
    exact (hp x (hx.relaxed S)).lower hx

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Counting the possible cutting gains -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N h r S M : ℕ} {G : Type} [AddCommGroup G]
  {P : Fiber N h r G} {I : Box N} {c : Fin N → ℤ}

theorem Box.Contains.gain_le {W : Matrix (Fin r) (Fin N) ℤ}
    {x : Fin N → ℤ} (hx : I.Contains x) (hw : ∀ i j, |W i j| ≤ (M : ℤ)) (i : Fin r) :
    |(W *ᵥ x) i| ≤ ((N*M : ℕ) : ℤ) := by
  change |∑ j, W i j * x j| ≤ _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have h (j : Fin N) : |W i j * x j| ≤ (M : ℤ) := by
    rcases hx.binary j with hz|hz
    · simp [hz]
    · simpa only [hz,mul_one] using hw i j
  exact (Finset.sum_le_sum fun j _ ↦ h j).trans (by simp)

private def encode (l : ℕ) (u : Fin r → ℤ) (i : Fin r) : Fin (2*l+1) :=
  ⟨min (2*l) (u i + l).toNat,by omega⟩

private theorem encode_inj {l : ℕ} {u v : Fin r → ℤ}
    (hu : ∀ i, |u i| ≤ (l : ℤ)) (hv : ∀ i, |v i| ≤ (l : ℤ))
    (he : encode l u = encode l v) : u = v := by
  ext i
  have h := congrArg Fin.val (congrFun he i)
  have ha := abs_le.mp (hu i)
  have hb := abs_le.mp (hv i)
  simp only [encode] at h
  omega

theorem Oracles.Stored.length_le {xs : List (Fin N → ℤ)} (hs : Stored P I S c xs)
    (hw : ∀ i j, |P.W i j| ≤ (M : ℤ)) : xs.length ≤ (2 * N * M + 1)^r := by
  have hb (u) (hu : u ∈ xs.map (P.W *ᵥ ·)) : ∀ i, |u i| ≤ ((N*M : ℕ) : ℤ) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact (hs.1 x hx).1.1.gain_le hw
  have hn := hs.2.map_on (f := encode (N*M)) fun u hu v hv ↦ encode_inj (hb u hu) (hb v hv)
  simpa [Fintype.card_fun,mul_assoc] using hn.length_le_card

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A decision procedure with a bounded number of oracle calls -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

theorem Oracles.finish {N h r S M : ℕ} {G : Type} [AddCommGroup G]
    {P : Fiber N h r G} {I : Box N} {c : Fin N → ℤ} {V : ℤ} {O : Oracles N r}
    (ht : P.ThresholdAt S) (hw : ∀ i j, |P.W i j| ≤ (M : ℤ)) (ho : O.Valid P I S c V)
    (k : ℕ) (xs : List (Fin N → ℤ)) (hs : Stored P I S c xs)
    (hf : (2 * N * M + 1)^r < k + xs.length) :
    ∃ b, O.run P c V k xs = some b ∧ (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) := by
  induction k generalizing xs with
  | zero =>
    have := hs.length_le hw
    omega
  | succ k ih =>
    have hh := progress ht ho hs
    rw [run]
    cases he : O.step P c V xs with
    | inl b =>
      rw [he] at hh
      exact ⟨b,rfl,hh⟩
    | inr y =>
      rw [he] at hh
      exact ih (y :: xs) hh (by rw [List.length_cons]; omega)

theorem cutting :
    ∀ {N h r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber N h r G) (I : Box N)
      (S M : ℕ) (c : Fin N → ℤ) (V : ℤ) (O : Oracles N r),
      P.ThresholdAt S → (∀ i j, |P.W i j| ≤ (M : ℤ)) → O.Valid P I S c V →
      ∃ b : Bool, O.run P c V ((2 * N * M + 1)^r + 1) [] = some b ∧
        (b = true ↔ ∀ x, P.Exact I x → V ≤ c ⬝ᵥ x) := by
  intro N h r G _ P I S M c V O ht hw ho
  exact Oracles.finish ht hw ho _ [] (by simp [Oracles.Stored]) (by simp)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Restricted price test using the original data

Rows are centered gains. An upper bound on the size of the entries is
available before the first cut and remains valid under pin extensions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {N h r : ℕ} {G : Type}

def Fiber.rows (P : Fiber N h r G) (xs : List (Fin N → ℤ)) :
    Matrix (Fin xs.length) (Fin r) ℤ :=
  Matrix.of fun i j ↦ (P.W *ᵥ xs.get i) j - P.t j

def bounds (c : Fin N → ℤ) (V : ℤ) (xs : List (Fin N → ℤ)) (i : Fin xs.length) : ℤ :=
  c ⬝ᵥ xs.get i - V

def Fiber.testReply (P : Fiber N h r G) (c : Fin N → ℤ) (V : ℤ)
    (xs : List (Fin N → ℤ)) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ p, ∀ x ∈ xs, P.Cut c V x p) ∨
    ∃ p : Price r, out = withResult p.encode ∧ ∀ x ∈ xs, P.Cut c V x p.val

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Feasibility of the price inequalities retained so far -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {N h r : ℕ} {G : Type} (P : Fiber N h r G) (c : Fin N → ℤ) (V : ℤ)
  (xs : List (Fin N → ℤ))

theorem Fiber.rows_iff (p : Fin r → ℚ) :
    overQ (P.rows xs) *ᵥ p ≤ intVec ℚ (bounds c V xs) ↔ ∀ x ∈ xs, P.Cut c V x p := by
  have hh (i : Fin xs.length) :
      (overQ (P.rows xs) *ᵥ p) i ≤ intVec ℚ (bounds c V xs) i ↔ P.Cut c V (xs.get i) p := by
    change (∑ j, (((P.W *ᵥ xs.get i) j - P.t j : ℤ) : ℚ) * p j) ≤
      ((c ⬝ᵥ xs.get i - V : ℤ) : ℚ) ↔ _
    simp only [Int.cast_sub,Cut]
    rw [le_sub_iff_add_le',show
      (∑ j, (((P.W *ᵥ xs.get i) j : ℚ) - P.t j) * p j) =
      ∑ j, p j * (((P.W *ᵥ xs.get i) j : ℚ) - P.t j) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm ..]
  constructor
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact (hh i).mp (h i)
  · exact fun h i ↦ (hh i).mpr (h _ (List.get_mem ..))

theorem Fiber.row_size {M : ℕ} {I : Box N}
    (hx : ∀ x ∈ xs, I.Contains x) (hw : ∀ i j, |P.W i j| ≤ (M : ℤ))
    (ht : ∀ i, |P.t i| ≤ ((N*M : ℕ) : ℤ)) (i : Fin xs.length) (j : Fin r) :
    ((P.rows xs) i j).natAbs.size ≤ (2*N*M).size := by
  apply Nat.size_le_size
  have hu := abs_le.mp ((hx _ (List.get_mem xs i)).gain_le hw j)
  have hl := abs_le.mp (ht j)
  change ((P.W *ᵥ xs.get i) j - P.t j).natAbs ≤ _
  rw [mul_assoc]
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Interface for one iteration on an encoded list of cutting words -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM.Machine

def WordList.encode {n : ℕ} (xs : List (Fin n → ℤ)) : Value :=
  .integerMatrix (Matrix.of fun i : Fin xs.length ↦ xs.get i)

/-- A false tag carries the threshold decision. A true tag carries the
next word, with its contribution to the progress invariant. -/
def stepReply (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)
    (xs : List (Fin J.n → ℤ)) (out : Value) : Prop :=
  (∃ b : Bool, out = .pair (.bit false) (.bit b) ∧ (b = true ↔ J.lower I c V)) ∨
  ∃ x : Fin J.n → ℤ, out = .pair (.bit true) (.integerVector x) ∧
    Oracles.Stored J.fiber I J.S c (x :: xs)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Invariant and storage budget for the cutting loop

At time k we have either finished or stored exactly k words with
pairwise different gains. Only the words are kept between rounds.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM.Machine TrimodularIP.Margin

namespace Task

variable (J : Task) (I : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)

def fuel (R M : ℕ) : ℕ := (2 * J.n * M + 1)^R + 1

def Answer := {b : Bool // b = true ↔ J.lower I c V}

def Pool (k : ℕ) :=
  {xs : List (Fin J.n → ℤ) // Oracles.Stored J.fiber I J.S c xs ∧ xs.length = k}

def Frame (k : ℕ) (v : Value) : Prop :=
  (∃ b : J.Answer I c V, v = .pair (.bit false) (.bit b.val)) ∨
  ∃ xs : J.Pool I c k, v = .pair (.bit true) (WordList.encode xs.val)

variable {J I c V} {k R M : ℕ} {v : Value}

theorem Frame.complete (h : J.Frame I c V (J.fuel R M) v) (g : J.Good R M) :
    ∃ b : J.Answer I c V, v = .pair (.bit false) (.bit b.val) := by
  rcases h with h | ⟨xs,_⟩
  · exact h
  have len := xs.property.1.length_le (P := J.fiber) (M := M) g.2.1
  have le := len.trans (Nat.pow_le_pow_right (by omega) g.1)
  rw [xs.property.2, fuel] at le
  omega

theorem Frame.space (h : J.Frame I c V k v) :
    size v ≤ k * (J.n + J.n + 1) + k + 6 := by
  rcases h with ⟨b,rfl⟩ | ⟨xs,rfl⟩
  · simp only [size, Value.words, Value.width]
    omega
  have hw : (WordList.encode xs.val).words = k * (J.n + J.n + 1) + k + 1 := by
    simp [WordList.encode,Value.integerMatrix,Value.integerVector,Value.words,xs.property.2]
  have hb : (WordList.encode xs.val).width ≤ 3 := by
    refine Value.list_width (enc := Value.integerVector) (xs := xs.val) fun x hx ↦ ?_
    refine Value.rats_width fun j ↦ ?_
    rcases (xs.property.1.1 x hx).1.1.binary j with he|he <;> rw [he] <;> decide
  simp only [size,Value.words,Value.width]
  omega

end Task
end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Programs for the cutting loop's counter and list of words -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open GroupSFM.Machine TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Task}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ} {V : Ω → ℤ}

theorem Task.countCode (R M : ℕ)
    (arg : Binary src (fun i ↦ (J i).test (I i) (c i) (V i))) :
    Binary src (fun i ↦ .idx ((J i).fuel R M)) := by
  refine Binary.map arg.fst.fst.fst arg.fst.snd.snd fun E h ↦ ?_
  exact ((((Run.const E 2).mul h.len).mul (.const E M)).add (.one E) |>.powIndex R).add (.one E)

theorem WordList.initial (n : Ω → ℕ) (seed : Binary src (fun _ ↦ Seed.seed true)) :
    Binary src (fun i ↦ .pair (.bit true) (encode ([] : List (Fin (n i) → ℤ)))) :=
  Binary.map seed seed fun E _ ↦
    (Run.yes E).both (Run.nil E (fun i ↦ @Value.integerVector (n i)))

theorem WordList.extend {n : Ω → ℕ} {xs : ∀ i, List (Fin (n i) → ℤ)}
    {x : ∀ i, Fin (n i) → ℤ} (seed : Binary src (fun _ ↦ Seed.seed true))
    (saved : Binary src (fun i ↦ encode (xs i)))
    (newWord : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .pair (.bit true) (encode (x i :: xs i))) := by
  refine Binary.map seed (newWord.pair saved) fun E a ↦ ?_
  have h := a.fst.singleton (e := fun i ↦ @Value.integerVector (n i)) (a := x)
  exact (Run.yes E).both (h.append (y := xs) a.snd)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Arithmetic for one cutting step

The list is a matrix of words. Evaluate each stored word against the gain
matrix and the original cost to build the restricted LP. The supplied
width bound is deliberately loose so it needs only index arithmetic.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Polyhedra GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

namespace StepCode

variable {Ω : Type} {E : Env Ω} {n r : Ω → ℕ}
  {W : ∀ i, Mat ℤ (r i) (n i)} {t : ∀ i, Vec ℤ (r i)}
  {c x : ∀ i, Vec ℤ (n i)} {V : Ω → ℤ} {p : ∀ i, Price (r i)}

private theorem dot {u v : ∀ i, Vec ℤ (n i)}
    (a : SP E (fun i ↦ .integerVector (u i)))
    (b : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .rat (u i ⬝ᵥ v i : ℤ)) := by
  exact (a.dot b).congr fun _ ↦ by simp [dotProduct]

private theorem center (a : SP E (fun i ↦ .integerMatrix (W i)))
    (b : SP E (fun i ↦ .integerVector (t i)))
    (v : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .integerVector (W i *ᵥ x i - t i)) := by
  have z := a.matrixVecZ v
  refine b.len.vector fun _ l j ↦ ?_
  exact (((z.pull l).entry j).subQ ((b.pull l).entry j)).congr fun _ ↦ by simp

/-- Compute both arrays in list order, even if no word has been stored yet. -/
theorem input (M : ℕ) {J : Ω → Task} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {xs : ∀ i, List (Fin (J i).n → ℤ)}
    (arg : SP E (fun i ↦ (J i).test (I i) (c i) (V i)))
    (list : SP E (fun i ↦ WordList.encode (xs i))) :
    SP E (fun i ↦ priceInput (2 * (J i).n * M) ((J i).fiber.rows (xs i))
      (bounds (c i) (V i) (xs i))) := by
  have gain := arg.fst.fst.snd.fst
  have cost := arg.fst.snd.snd
  have B := ((Run.const E 2).mul cost.len).mul (Run.const E M)
  have rows : SP E (fun i ↦ .integerMatrix ((J i).fiber.rows (xs i))) := by
    refine list.len.vec fun _ l j ↦ ?_
    have v := (list.pull l).get (i := fun i ↦ i.2) j
    exact center (gain.fst.pull l) (gain.snd.pull l) v
  have rhs : SP E (fun i ↦ .integerVector (bounds (c i) (V i) (xs i))) := by
    refine list.len.vector fun _ l j ↦ ?_
    have v := (list.pull l).get (i := fun i ↦ i.2) j
    exact ((dot (cost.pull l) v).subQ (arg.snd.pull l)).congr fun _ ↦ by
      simp only [bounds, Int.cast_sub]
      rfl
  exact arg.fst.fst.fst.both ((B.both gain.snd.len).both (rows.both rhs))

/-- Form the integral pricing objective by reading columns of the gain matrix. -/
theorem objective (a : SP E (fun i ↦ .integerMatrix (W i)))
    (b : SP E (fun i ↦ .integerVector (c i)))
    (price : SP E (fun i ↦ (p i).encode)) :
    SP E (fun i ↦ .integerVector ((p i).objective (W i) (c i))) := by
  refine b.len.vector fun D l j ↦ ?_
  have col : SP D (fun i ↦ .integerVector ((W i.1)ᵀ i.2)) := by
    refine (a.len.pull l).vector fun _ k d ↦ ?_
    exact (((a.pull l).pull k).get (i := fun i ↦ i.2) d).entry (j.pull k)
  have z := (price.fst.pull l).mulQ ((b.pull l).entry j)
  exact (z.subQ (dot col (price.snd.pull l))).congr fun _ ↦ by
    simp only [Price.objective, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul]
    rfl

/-- Compare the relaxed minimum to the scaled intercept. -/
theorem test (b : SP E (fun i ↦ .integerVector (c i)))
    (v : SP E (fun i ↦ .rat (V i))) (target : SP E (fun i ↦ .integerVector (t i)))
    (price : SP E (fun i ↦ (p i).encode))
    (word : SP E (fun i ↦ .integerVector (x i))) :
    SP E (fun i ↦ .bit (decide ((p i).den * V i - (p i).num ⬝ᵥ t i ≤ c i ⬝ᵥ x i))) := by
  have z := (price.fst.mulQ v).subQ (dot price.snd target)
  exact (z.leQ (dot b word)).iff fun _ ↦ by norm_cast

end StepCode

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Calling restricted feasibility and the relaxed minimizer

Both subroutines return a tag and payload. The caller reads typed data
only on the successful branch. A negative tag conveys the corresponding
infeasibility proof in the specification.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.StepCode

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ξ : Type} {src : Ξ → Value}

/-- Branch on a solver reply. In the positive branch a family of witnesses
is available together with executable access to their encodings. -/
theorem dispatch {Y : Ξ → Type} {pack : ∀ i, Y i → Value}
    {bad : Ξ → Prop} {valid : ∀ i, Y i → Prop} {ok : Ξ → Value → Prop}
    (call : Procedure src (fun i out ↦ (out = noResult ∧ bad i) ∨
      ∃ y, out = withResult (pack i y) ∧ valid i y))
    (yes : ∀ {Λ : Type} (π : Λ → Ξ) (y : ∀ i, Y (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ pack (π i) (y i)) →
      (∀ i, valid (π i) (y i)) → Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)))
    (no : ∀ {Λ : Type} (π : Λ → Ξ), (∀ i, bad (π i)) →
      Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i))) :
    Procedure src ok := by
  obtain ⟨out,prog,h⟩ := Procedure.iff_binary.mp call
  refine tagged (A := fun i ↦ PLift (bad i)) (B := fun i ↦ {y // valid i y})
    (fun _ _ ↦ .bit false) (fun i y ↦ pack i y.val) prog ?_ ?_ ?_
  · intro i
    rcases h i with ⟨he,hb⟩ | ⟨y,he,hv⟩
    · exact Or.inl ⟨⟨hb⟩,he⟩
    exact Or.inr ⟨⟨y,hv⟩,he⟩
  · exact fun π a _ ↦ no π fun i ↦ (a i).down
  · exact fun π y hy ↦ yes π (fun i ↦ (y i).val) hy fun i ↦ (y i).property

/-- Time for price feasibility is polynomial in the list length, gain
dimension and the unary width bound already present in the request. -/
theorem prices (R M : ℕ) {J : Ξ → Task} (good : ∀ i, (J i).Good R M)
    {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    {V : Ξ → ℤ} {xs : ∀ i, List (Fin (J i).n → ℤ)}
    (hs : ∀ i, Oracles.Stored (J i).fiber (I i) (J i).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J i).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i))) :
    Procedure src (fun i ↦ (J i).fiber.testReply (c i) (V i) (xs i)) := by
  have req := Binary.map arg.fst.fst.fst (arg.pair list) fun _ a ↦
    input M a.fst a.snd
  have dim := ((indexBound req.snd.snd.snd.len).add (indexBound req.snd.fst.snd)).add
    (indexBound req.snd.fst.fst)
  obtain ⟨q,d,e,run⟩ := priceLP
  refine Procedure.iff_binary.mpr (subroutine (q := q) (d := d) (e := e) req dim ?_)
  intro i
  have width := (J i).fiber.row_size (xs i) (I := I i) (M := M)
    (fun x hx ↦ ((hs i).1 x hx).1.1) (good i).2.1 (good i).2.2.1
  have call := run _ _ (2 * (J i).n * M) ((J i).fiber.rows (xs i))
    (bounds (c i) (V i) (xs i)) fun j k ↦ (width j k).trans (Nat.size_le_self _)
  have reply : priceReply ((J i).fiber.rows (xs i)) (bounds (c i) (V i) (xs i)) =
      (J i).fiber.testReply (c i) (V i) (xs i) := by
    funext out
    simp only [priceReply,Fiber.testReply,Fiber.rows_iff]
  rwa [reply] at call

theorem minimize {Ω : Type} {J : Ω → Task} (h : FactorCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    (query : Binary src (fun i ↦ (J (π i)).query (I i) (c i))) :
    Procedure src (fun i ↦ (J (π i)).relaxed (I i) (c i)) := by
  obtain ⟨q,d,e,run⟩ := h
  exact Procedure.pre ⟨q,d,e,fun i ↦ run (π i) (I i) (c i)⟩ query

end GroupOptimization.DeltaModularIP.Shared.Gain.StepCode

end

/-! # Executing one iteration of price separation

Infeasibility of the stored inequalities refutes the threshold. A price
that passes those tests is checked against the entire relaxed set by
one optimization. A violation supplies a cheapest word at a new gain.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω Ξ : Type} {J : Ω → Task}

namespace StepCode

/-- Return a terminal decision using the index unit of the request. -/
private theorem answer {src : Ξ → Value} (arg : Binary src (fun _ ↦ .idx 1)) (b : Bool) :
    Binary src (fun _ ↦ .pair (.bit false) (.bit b)) :=
  Act.pair (Act.bool arg false) (Act.bool arg b)

theorem priced (h : FactorCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    {xs : ∀ i, List (Fin (J (π i)).n → ℤ)} {src : Ξ → Value}
    (ht : ∀ i, (J (π i)).fiber.ThresholdAt (J (π i)).S)
    (hs : ∀ i, Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (p : ∀ i, Price (J (π i)).r) (price : Binary src (fun i ↦ (p i).encode))
    (hp : ∀ i, ∀ x ∈ xs i, (J (π i)).fiber.Cut (c i) (V i) x (p i).val) :
    Procedure src (fun i ↦ stepReply (J (π i)) (I i) (c i) (V i) (xs i)) := by
  have seed := arg.fst.fst.fst
  have done := answer seed.fst true
  have obj := Binary.map seed (arg.pair price) fun _ a ↦
    objective a.fst.fst.fst.snd.fst.fst a.fst.fst.snd.snd a.snd
  have query := arg.fst.fst.pair (arg.fst.snd.fst.pair obj)
  have opt := minimize h π query
  refine dispatch (Y := fun i ↦ Fin (J (π i)).n → ℤ)
    (pack := fun _ ↦ Value.integerVector) opt ?_ ?_
  · intro Λ f x word hx
    have cmp := Binary.map (seed.pull f)
      (((obj.pair arg.snd).pair (arg.fst.fst.snd.fst.snd.pair price)).pull f |>.pair word)
      fun _ a ↦ test a.fst.fst.fst a.fst.fst.snd a.fst.snd.fst a.fst.snd.snd a.snd
    refine Procedure.branch cmp ?_ ?_
    · refine ((done.pull f).pull Subtype.val).result fun i ↦ ?_
      refine Or.inl ⟨true,rfl,fun _ ↦ (ht (f i.val) _ _ _).mpr ⟨(p (f i.val)).val,?_⟩,
        fun _ ↦ rfl⟩
      intro y hy
      exact ((p (f i.val)).cut_iff _ _ _ _).mpr
        (i.property.trans ((hx i.val).2 y hy))
    · have tag : Binary src (fun _ ↦ .bit true) := Act.bool seed.fst true
      refine (((tag.pull f).pair word).pull Subtype.val).result fun i ↦ ?_
      exact Or.inr ⟨x i.val,rfl,(hs (f i.val)).add (p := p (f i.val))
        (hx i.val).1 (hx i.val).2 (hp (f i.val)) i.property⟩
  · intro Λ f empty
    refine (done.pull f).result fun i ↦ ?_
    exact Or.inl ⟨true,rfl,fun _ ↦ (ht (f i) _ _ _).mpr
      ⟨(p (f i)).val,fun y hy ↦ (empty i ⟨y,hy⟩).elim⟩,fun _ ↦ rfl⟩

end StepCode

/-- One uniform binary-time step, starting with any valid stored list. -/
theorem FactorCode.step (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {V : Ξ → ℤ}
    {xs : ∀ i, List (Fin (J (π i)).n → ℤ)} {src : Ξ → Value}
    (hs : ∀ i, Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (xs i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i))) :
    Procedure src (fun i ↦ stepReply (J (π i)) (I i) (c i) (V i) (xs i)) := by
  have call := StepCode.prices R M (fun i ↦ good (π i)) hs arg list
  refine StepCode.dispatch (Y := fun i ↦ Price (J (π i)).r)
    (pack := fun _ ↦ Price.encode) call ?_ ?_
  · intro Λ f p price hp
    exact StepCode.priced h (fun i ↦ π (f i)) (fun i ↦ (good (π (f i))).2.2.2)
      (fun i ↦ hs (f i)) (arg.pull f) p price hp
  · intro Λ f infeasible
    refine ((StepCode.answer arg.fst.fst.fst.fst false).pull f).result fun i ↦ ?_
    refine Or.inl ⟨false,rfl,by simp,fun lower ↦ ?_⟩
    obtain ⟨p,hp⟩ := ((good (π (f i))).2.2.2 _ _ _).mp lower
    exact (infeasible i ⟨p,fun x hx ↦ hp x ((hs (f i)).1 x hx).1⟩).elim

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Rescaling a convex mixture and enforcing the original box -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

theorem weighted_const (hw : ∑ i, w i = 1) (a : ℝ) : ∑ i, w i * a = a := by
  rw [← Finset.sum_mul,hw,one_mul]

theorem centered {S : ℕ} {a : ℤ} {u v : ι → ℤ} (hS : 0 < S)
    (hw : ∑ i, w i = 1) (hm : ∑ i, w i * (u i : ℝ) = a)
    (hu : ∀ i, u i = a + (S : ℤ) * v i) :
    ∑ i, w i * (v i : ℝ) = 0 := by
  have h : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  refine (mul_eq_zero.mp (show (S : ℝ) * ∑ i, w i * (v i : ℝ) = 0 from ?_)).resolve_left h
  calc
    _ = ∑ i, (w i * (u i : ℝ) - w i * (a : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hu]
      push_cast
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib,hm,weighted_const hw,sub_self]

theorem enforce_box {N : ℕ} {I : Box N} {c y : Fin N → ℤ} {x : ι → Fin N → ℤ}
    (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i) (hx : ∀ i, I.Contains (x i))
    (hy : (price I c y : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ)) :
    I.Contains y ∧ ((c ⬝ᵥ y : ℤ) : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ) := by
  have hb : (price I c y : ℝ) ≤ (norm c : ℝ) := by
    apply hy.trans
    refine le_trans ?_ (weighted_const hw (norm c)).le
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have ⟨he,hu⟩ := price_in I c (x i) (hx i)
    exact_mod_cast he.ge.trans hu
  have hi : I.Contains y := by
    by_contra hn
    exact (price_out I c y hn).not_ge (by exact_mod_cast hb)
  rw [(price_in I c y hi).1] at hy
  exact ⟨hi,hy⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A counted search using the original decision program

Each iteration reads the current endpoints and the query. When there is
no interior integer, the branch returns the endpoints without another call.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.ValueCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.UnitBox.Recovery (interval advance pack mid midCode interval_size)
open scoped Classical

variable {Ω : Type} {J : Ω → Task} {Ξ : Type} (π : Ξ → Ω)
  {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
  {src : Ξ → Value} {a b : Ξ → ℤ}

private theorem step (h : DecisionCode J)
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i)))
    (ends : Binary src (fun i ↦ .integerPair (a i) (b i))) :
    Binary src (fun i ↦ pack (advance ((J (π i)).answer (I i) (c i)) (a i) (b i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  let C := fun i ↦ b i ≤ a i + 1
  have done : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed ends fun D g ↦ (g.snd.leQ (g.fst.addQ (Run.oneQ D))).iff ?_
    intro i
    unfold C
    norm_cast
  refine Binary.split (C := C) done ?_ ?_
  · exact (ends.pull Subtype.val).congr fun i ↦ by rw [advance, ite_eq_left i.property]; rfl
  let p := Subtype.val (p := fun i ↦ ¬ C i)
  have hm := midCode seed ends
  have ht := h.call π (I := I) (c := c) (V := fun i ↦ mid (a i) (b i)) (arg.pair hm)
  refine Binary.map (seed.pull p) ((ends.pair (hm.pair ht)).pull p) fun D g ↦ ?_
  have yes : SP D (fun i ↦ .bit (decide ((J (π i.val)).answer (I i.val) (c i.val)
      (mid (a i.val) (b i.val)) = true))) := g.snd.snd.congr fun _ ↦ by simp [p]
  have next := yes.ite (g.snd.fst.both g.fst.snd) (g.fst.fst.both g.snd.fst)
  refine next.congr fun i ↦ ?_
  rw [advance, ite_eq_right i.property]
  dsimp only [p, pack, Value.integerPair]
  split <;> rfl

/-- Nested intervals keep register sizes bounded by the initial pair. -/
theorem loop (h : DecisionCode J) {n : Ξ → ℕ}
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i)))
    (ends : Binary src (fun i ↦ .integerPair (a i) (b i)))
    (count : Binary src (fun i ↦ .idx (n i))) (hab : ∀ i, a i < b i) :
    Binary src (fun i ↦ .rat (interval ((J (π i)).answer (I i) (c i)) (a i) (b i) (n i)).1) := by
  let v := fun i ↦ interval ((J (π i)).answer (I i) (c i)) (a i) (b i)
  have out : Binary src (fun i ↦ pack (v i (n i))) := by
    refine Binary.loop (v := fun i j ↦ pack (v i j)) count ends ?_ ?_
    · exact (ends.sized.pull Sigma.fst).mono fun i ↦ interval_size (hab i.1) _ _
    let d := Binary.arg (fun i : Steps n ↦ src i.1)
      (fun i ↦ .pair (.idx i.2.val) (pack (v i.1 i.2.val)))
    exact step (Ξ := Steps n) (fun i ↦ π i.1) (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
      (a := fun i ↦ (v i.1 i.2.val).1) (b := fun i ↦ (v i.1 i.2.val).2)
      h (d.fst.seq (arg.pull Sigma.fst)) d.snd.snd
  exact out.fst

end GroupOptimization.DeltaModularIP.Shared.Gain.ValueCode

end

/-! # Agreement of the counted loop with the value search

The program uses a polynomial count determined by the dimension. Once the
endpoints are adjacent it leaves the interval unchanged. Thus extra iterations
preserve the answer even when the test is not monotone.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.ValueCode

open TrimodularIP.UnitBox.Recovery

variable (q : ℤ → Bool)

private theorem done {a b : ℤ} (h : b ≤ a + 1) (n : ℕ) :
    interval q a b n = (a,b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [interval, ih, advance, ite_eq_left h]

private theorem agreement {a b : ℤ} {f n : ℕ} (hw : b - a ≤ 2^f) (hn : f ≤ n) :
    (interval q a b n).1 = (valueSteps q f a b).1 := by
  induction f generalizing n a b with
  | zero =>
    rw [pow_zero] at hw
    rw [done q (by omega)]
    rfl
  | succ f ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases h : b ≤ a + 1
      · rw [done q h, valueSteps, ite_eq_right (not_lt.mpr h)]
      rw [pow_succ] at hw
      rw [interval_first, advance, ite_eq_right h, valueSteps, ite_eq_left (not_le.mp h)]
      unfold mid
      dsimp only
      split <;> exact ih (by omega) (by omega)

theorem value_eq {N : ℕ} {c : Fin N → ℤ} {n : ℕ} (h : (2 * (norm c).natAbs).size ≤ n)
    (hu : q (norm c + 1) ≠ true) :
    bestValue q c = some (interval q (-norm c) (norm c + 1) n).1 := by
  have hs : 2 * (norm c).natAbs < 2 ^ (2 * (norm c).natAbs).size := Nat.size_le.mp le_rfl
  have hi : (2 : ℤ) * (norm c).natAbs < 2 ^ (2 * (norm c).natAbs).size := by exact_mod_cast hs
  rw [agreement q (by omega) h]
  simp only [bestValue, bestRun, ite_eq_right hu]

end GroupOptimization.DeltaModularIP.Shared.Gain.ValueCode

/-! # Exact objective values by a polynomial number of threshold calls

The objective supplies the norm, while its length alone supplies the loop
count. The width hypothesis is used only to prove sufficiency of that count.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open TrimodularIP.UnitBox.Recovery (sumCode)
open scoped Classical

namespace ValueCode

variable {Ξ : Type} {E : Env Ξ} {n : Ξ → ℕ}

private theorem countCode (k : ℕ) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx ((n i + 2)^k + 1)) := by
  have p : SP E (fun i ↦ .idx ((n i + 2)^k)) := by
    induction k with
    | zero => exact (Run.one E).congr fun _ ↦ by simp
    | succ k ih => exact (ih.mul (hn.add (Run.const E 2))).congr fun _ ↦ by rw [pow_succ]
  exact p.add (Run.one E)

private theorem endpoints {c : ∀ i, Fin (n i) → ℤ}
    (hc : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .integerPair (-norm (c i)) (norm (c i) + 1)) := by
  have m : SP E (fun i ↦ .rat (norm (c i))) := sumCode hc
  exact (m.negQ.both (m.addQ (Run.oneQ E))).congr fun _ ↦ by simp [Value.integerPair]

end ValueCode

/-- Return an empty tag exactly on infeasible requests. Otherwise the returned
integer is a lower bound attained by an exact point in the requested box. -/
theorem DecisionCode.value {Ω : Type} {J : Ω → Task} (h : DecisionCode J) (k : ℕ)
    {Ξ : Type} (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n}
    {c : ∀ i, Fin (J (π i)).n → ℤ} {src : Ξ → Value}
    (hw : ∀ i, (2 * (norm (c i)).natAbs).size ≤ ((J (π i)).n + 2)^k)
    (arg : Binary src (fun i ↦ (J (π i)).query (I i) (c i))) :
    Procedure src (fun i out ↦
      (out = noResult ∧ ¬ ∃ x, (J (π i)).fiber.Exact (I i) x) ∨
      ∃ v : ℤ, out = withResult (.rat v) ∧ (J (π i)).lower (I i) (c i) v ∧
        ∃ x, (J (π i)).fiber.Exact (I i) x ∧ (c i) ⬝ᵥ x ≤ v) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  have ends := Binary.map seed arg.snd.snd fun _ g ↦ ValueCode.endpoints (c := c) g
  let C := fun i ↦ (J (π i)).answer (I i) (c i) (norm (c i) + 1) = true
  have test := h.call π (I := I) (c := c) (V := fun i ↦ norm (c i) + 1) (arg.pair ends.snd)
  refine Procedure.branch (C := C) (test.congr fun _ ↦ by simp [C]) ?_ ?_
  · have no : Binary src (fun _ ↦ noResult) :=
      Binary.map seed arg fun D _ ↦ (Run.no D).both (.no D)
    refine (no.pull Subtype.val).result fun i ↦ Or.inl ⟨rfl, ?_⟩
    apply (bestValue_none _ _ (c i.val) _ ((J (π i.val)).answer_iff (I i.val) (c i.val))).mp
    have hi := i.property
    unfold C at hi
    simp only [bestValue, bestRun, ite_eq_left hi]
  have count := Binary.map seed arg.snd.snd fun _ g ↦ ValueCode.countCode k g.len
  have lo := ValueCode.loop π (I := I) (c := c) (a := fun i ↦ -norm (c i))
    (b := fun i ↦ norm (c i) + 1) h arg ends count fun i ↦ by
      have := norm_nonneg (c i)
      omega
  have yes := Binary.map seed lo fun D g ↦ (Run.yes D).both g
  refine (yes.pull Subtype.val).result fun i ↦ Or.inr ⟨_, rfl, ?_⟩
  exact bestValue_some _ _ (c i.val) _ ((J (π i.val)).answer_iff (I i.val) (c i.val)) _
    (ValueCode.value_eq _ (Nat.le_succ_of_le (hw i.val)) i.property)

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # The two vectors retained between successive pinning calls -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PinCode

open Matrix GroupSFM GroupSFM.Machine TrimodularIP.Margin

variable {n : ℕ} (test : Box n → Bool) (I : Box n)

/-- Discard the transcript. Only the box after the first k pins is needed. -/
def state (k : ℕ) : Box n :=
  (pinSteps test ((List.finRange n).take k) I).1

private theorem append_one (js : List (Fin n)) (j : Fin n) :
    (pinSteps test (js ++ [j]) I).1 =
      let B := (pinSteps test js I).1
      B.pinAt j (test (B.pinAt j false)) := by
  induction js generalizing I with
  | nil => rfl
  | cons i is ih => exact ih _

theorem state_succ (j : Fin n) :
    state test I (j.val + 1) =
      (state test I j.val).pinAt j (test ((state test I j.val).pinAt j false)) := by
  unfold state
  rw [List.take_succ_eq_append_getElem (by simp), append_one]
  simp

theorem state_final (J : Task) (B : Box J.n) (c : Fin J.n → ℤ) (V : ℤ)
    (hu : ∃ x, J.fiber.Exact B x ∧ c ⬝ᵥ x ≤ V) :
    let y := (state (fun D ↦ J.answer D c (V + 1)) B J.n).lower
    J.fiber.Exact B y ∧ c ⬝ᵥ y ≤ V := by
  unfold state
  rw [List.take_of_length_le (by simp)]
  exact pinSteps_correct J.fiber B c V _ (fun D ↦ J.answer_iff D c (V + 1))
    (List.finRange J.n) (fun j hj ↦ False.elim (hj (List.mem_finRange j))) hu

/-- Every endpoint is a bit, even after a pin. This bounds the maximum
register width independently of the number and outcome of previous calls. -/
theorem storage (B : Box n) : size B.input ≤ size I.input + 3 := by
  have hw : B.input.width ≤ 3 := by
    have h (z : ℤ) (hl : 0 ≤ z) (hu : z ≤ 1) : RationalTape.ratSize (z : ℚ) ≤ 3 := by
      rcases (show z = 0 ∨ z = 1 by omega) with e | e <;> rw [e] <;> decide
    exact max_le
      (Value.rats_width fun j ↦ h (B.lower j) (B.bounds j).1
        ((B.bounds j).2.1.trans (B.bounds j).2.2))
      (Value.rats_width fun j ↦ h (B.upper j) ((B.bounds j).1.trans (B.bounds j).2.1)
        (B.bounds j).2.2)
  have he : B.input.words = I.input.words := by
    simp only [Box.input, Value.words, Value.integerVector, Value.rats_words]
  unfold size
  omega

end GroupOptimization.DeltaModularIP.Shared.Gain.PinCode

end

/-! # Compiling one pin with a single threshold call -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.PinCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω Ξ : Type} {E : Env Ξ} {n : Ξ → ℕ}

/-- Select the endpoint before overwriting either vector. -/
theorem pinAt {I : ∀ i, Box (n i)} {j : ∀ i, Fin (n i)} {b : Ξ → Bool}
    (arg : SP E (fun i ↦ (I i).input)) (index : SP E (fun i ↦ .idx (j i).val))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ ((I i).pinAt (j i) (b i)).input) := by
  have high : SP E (fun i ↦ .bit (decide (b i = true))) := bit.congr fun _ ↦ by simp
  let a := fun i ↦ if b i then (I i).upper (j i) else (I i).lower (j i)
  have endpoint : SP E (fun i ↦ .rat (a i)) :=
    (high.iteQ (arg.snd.entry index) (arg.fst.entry index)).congr fun i ↦ by
      unfold a
      split <;> rfl
  exact (Run.update (v := fun i ↦ (I i).lower) (e := fun _ z ↦ .rat z) (a := a)
    arg.fst index endpoint).both
      (Run.update (v := fun i ↦ (I i).upper) (e := fun _ z ↦ .rat z) (a := a)
        arg.snd index endpoint)

variable {J : Ω → Task} {src : Ξ → Value}

/-- The threshold already includes the increment. The cost and threshold
are reused unchanged for the trial box. -/
theorem step (h : DecisionCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {T : Ξ → ℤ}
    {j : ∀ i, Fin (J (π i)).n}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (T i)))
    (index : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ ((I i).pinAt (j i)
      ((J (π i)).answer ((I i).pinAt (j i) false) (c i) (T i))).input) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  have current := arg.fst.snd.fst.pair index
  have trial := Binary.map seed current fun D g ↦
    pinAt (I := I) (j := j) g.fst g.snd (Run.no D)
  have reply := h.call π (I := fun i ↦ (I i).pinAt (j i) false) (c := c) (V := T)
    ((arg.fst.fst.pair (trial.pair arg.fst.snd.snd)).pair arg.snd)
  exact Binary.map seed (current.pair reply) fun _ g ↦
    pinAt (I := I) (j := j) g.fst.fst g.fst.snd g.snd

end GroupOptimization.DeltaModularIP.Shared.Gain.PinCode

end

/-! # Squared gain under a fractional exchange

The loss in the sum of the two squared norms is an explicit
positive multiple of the squared norm of the transfer.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

def energy {r : ℕ} (v : Fin r → ℤ) : ℤ := ∑ i, v i ^ 2

variable {r : ℕ} {v w t : Fin r → ℤ}

theorem energy_pos (hne : t ≠ 0) : 0 < energy t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem energy_exchange {J : ℤ} (he : v - w = J • t) :
    energy v + energy w - (energy (v - t) + energy (w + t)) = 2 * (J - 1) * energy t := by
  simp only [energy,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : v i - w i = J * t i := congrFun he i
  rw [Pi.sub_apply,Pi.add_apply,sub_eq_iff_eq_add.mp hi]
  ring

theorem energy_decrease {J : ℕ} (hJ : 1 < J) (hne : v ≠ w) (he : v - w = (J : ℤ) • t) :
    energy (v - t) + energy (w + t) < energy v + energy w := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (he.trans (smul_zero _)))
  rw [← sub_pos,energy_exchange he]
  exact mul_pos (mul_pos (by decide) (by omega)) (energy_pos ht)

end GroupOptimization.DeltaModularIP.Shared.Gain
