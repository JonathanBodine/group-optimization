module

public import Challenges.DeltaModularIP.Defs
public import Challenges.DeltaModularIP.Shared.Tensors

/-!
# Appendix O. Multilinear forms against tests in other characteristics
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Tensor

/-- Lemma O.1 (Density of nonzero points). A degree-at-most-dP polynomial nonzero
somewhere on the Boolean cube is nonzero at at least 2^(n − dP) points.
Multiplication by 2^dP keeps the bound exact even for dP > n. -/
theorem densityOfNonzeroPoints {K : Type*} [Field K] (n dP : ℕ)
    (f : MvPolynomial (Fin n) K) (hdeg : f.totalDegree ≤ dP)
    (hf : ∃ x : Fin n → Bool, cubeEval f x ≠ 0) :
    2 ^ n ≤ 2 ^ dP * {x : Fin n → Bool | cubeEval f x ≠ 0}.ncard := by
  sorry

/-- Lemma O.2 (Linear forms). At length at least 2dP + 1, a linear form with all
coefficients nonzero and a test of degree at most dP in a different prime characteristic
are both nonzero at some Boolean input. -/
theorem linearForms (p p' dP s : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hs : 2 * dP + 1 ≤ s) (a : Fin s → ZMod p) (ha : ∀ i, a i ≠ 0)
    (P : MvPolynomial (Fin s) (ZMod p')) (hP : IsTest dP P) :
    let ψ := fun x : Fin s → Bool ↦ ∑ i, a i * bit (x i)
    ∃ x : Fin s → Bool, ψ x ≠ 0 ∧ cubeEval P x ≠ 0 := by
  sorry

/-- Equation (O.1) (Threshold for one secondary test). For d ≥ 2 the preceding length
t_{d−1}(dP) determines t_d(dP). -/
theorem oneTestThresholdRecurrence (d dP : ℕ) (hd : 2 ≤ d) :
    t d dP = 1 + (dP + 2) * (3 * t (d - 1) dP + 2 * dP) := by
  sorry

/-- Lemma O.3 (One secondary test). The length t_d(dP) suffices for every d-linear form
with nonzero diagonal and every test of degree at most dP in a different prime
characteristic. Moreover, t_d(dP) ≤ [8(dP + 1)]^d. -/
theorem oneSecondaryTest (p p' d dP : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hd : 1 ≤ d) :
    Sufficient p p' d dP (t d dP) ∧ t d dP ≤ (8 * (dP + 1)) ^ d := by
  sorry

/-- Equation (O.2) (Weight on the low-rank remainder). In Step 3 of Lemma O.3, take any
coordinate set I, let B' be the principal submatrix of B on I and extend x by zeros
outside I. If no Boolean input with this first slot passes both A and P, then
wt(B'x) ≥ t_{d−1}(dP) forces P₀ to vanish at the zero extension of x. -/
theorem weightOnRemainder (p p' d dP s : ℕ) [Fact p.Prime] (hp' : p'.Prime)
    (hne : p ≠ p') (hd : 2 ≤ d) (hs : t d dP ≤ s)
    (A : Form p d s) (P : TestPolynomial p' d s)
    (hA : A.NonzeroDiagonal) (hP : IsTest dP P)
    (I : Finset (Fin s)) (x : I → Bool) :
    let B := firstSlotMatrix A
    let B' := B.submatrix (Subtype.val : I → Fin s) (Subtype.val : I → Fin s)
    let xExt (i : Fin s) := if hi : i ∈ I then x ⟨i, hi⟩ else false
    let first : Fin d := ⟨0, Nat.lt_trans Nat.zero_lt_one hd⟩
    (¬ ∃ y : Input d s, y first = xExt ∧ A.eval y ≠ 0 ∧ testValue P y ≠ 0) →
    t (d - 1) dP ≤ wt (B'.mulVec (fun i ↦ bit (x i))) →
    P₀ P xExt = 0 := by
  sorry

/-- Lemma O.4 (Secondary tests over several primes). Let p, p₂, …, pᵣ be distinct primes
and A a d-linear form over 𝔽ₚ with nonzero diagonal. For 2 ≤ j ≤ r, let Pⱼ be a polynomial
over 𝔽_{pⱼ} of degree at most dP with Pⱼ(0) ≠ 0. At length s ≥ Sᵣ some Boolean input
passes A and every Pⱼ.
Only the indices 2 ≤ j ≤ r of q and P enter the statement, with q j = pⱼ. -/
theorem secondaryTestsOverSeveralPrimes (p r d dP s : ℕ) (hp : p.Prime)
    (hr : 2 ≤ r) (hd : 1 ≤ d) (q : ℕ → ℕ)
    (hq : ∀ j ∈ Set.Icc 2 r, (q j).Prime ∧ q j ≠ p) (hdist : Set.InjOn q (Set.Icc 2 r))
    (hs : S q d dP r ≤ s) (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 r, IsTest dP (P j)) :
    ∃ x : Input d s, A.eval x ≠ 0 ∧ ∀ j ∈ Set.Icc 2 r, testValue (P j) x ≠ 0 := by
  sorry

/-- Equation (O.3) (Nonzero value on a pool). In the induction step of Lemma O.4, assume
its data for r ≥ 3, the restriction to s = t b₀, the disjoint pools and the invariant
for the earlier rows. Choose z = (y^{π,1},…,y^{π,d}) on pool π with A(z) nonzero while
preserving Pᵣ(0) on Σπ, the switch settings of weight at most dP through row π. -/
theorem nonzeroOnPool (p r d dP s : ℕ) (hp : p.Prime) (hr : 3 ≤ r) (hd : 1 ≤ d)
    (q : ℕ → ℕ) (hq : ∀ j ∈ Set.Icc 2 r, (q j).Prime ∧ q j ≠ p)
    (hdist : Set.InjOn q (Set.Icc 2 r)) (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 r, IsTest dP (P j)) :
    let m := S q d dP (r - 1)  -- the number t of pools
    let b₀ := t d (barDegree (q r) d dP m)
    s = m * b₀ →
    ∀ B : Fin m → Finset (Fin s), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, (B i).card = b₀) →
    -- Pool indices start at zero. Lean's π corresponds to pool π.val + 1 in the paper.
    ∀ (π : Fin m) (y : Fin m → Input d s), (∀ a < π, SupportedOn (y a) (B a)) →
    -- The previous invariant switches off every row a ≥ π, leaving only earlier pools.
    -- Several pools may be on in one slot. Disjoint supports make the Boolean OR in
    -- switchedInput equal to the sum at each coordinate.
    (∀ θ : Fin m → Fin d → Bool, (∀ a ≥ π, ∀ j, θ a j = false) →
      testValue (P r) (switchedInput y θ) = MvPolynomial.eval 0 (P r)) →
    ∃ z : Input d s, SupportedOn z (B π) ∧ A.eval z ≠ 0 ∧
      -- Replacing y π by z allows row π to switch on. Rows a > π stay off, so later
      -- entries of y have no effect. The weight counts active (pool, slot) pairs.
      ∀ θ : Fin m → Fin d → Bool, (∀ a > π, ∀ j, θ a j = false) →
        {c : Fin m × Fin d | θ c.1 c.2 = true}.ncard ≤ dP →
        testValue (P r) (switchedInput (Function.update y π z) θ) = MvPolynomial.eval 0 (P r) := by
  sorry

end GroupOptimization.DeltaModularIP
