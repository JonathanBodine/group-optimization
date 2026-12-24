module

public import TrimodularChallenges.Main
public import GroupOptimization.Circuits.Rational

/-!
# Proposition 4.1 (prop:rep-from-split) · Signed support decomposition

The two supports may intersect. Their exterior consists of exactly the
positions where both y and z vanish. The real budget W₀ does not occur
in the machine input, even when the other numerical data are rational.
-/

@[expose] public section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Polyhedra IP GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-- The same hypotheses apply to real data and to the real values of
the rational arrays. The signed form agrees with h on the full space V. -/
structure SignedSupportData {ι κ : Type} [Fintype ι] (T : Matrix κ ι ℤ)
    (p : ℕ) (h : ι → ℤ) (x y z a b : ι → ℝ) (W₀ : ℝ) : Prop where
  tu : T.IsTotallyUnimodular
  modulus : p = 2 ∨ p = 3
  bound : ∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3
  x_mem : x ∈ null T
  y_mem : y ∈ null T
  z_mem : z ∈ null T
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  z_nonneg : 0 ≤ z
  split : y + z ≤ x
  prices : 0 ≤ b
  cover : ∀ q, Circuit (null T) q → 0 ≤ q → ¬ (p : ℤ) ∣ h ⬝ᵥ q → 30 ≤ b ⬝ᵥ realVec q
  dominates : ∀ i, |a i| ≤ b i
  agreement : ∀ v ∈ null T, a ⬝ᵥ v = realVec h ⬝ᵥ v
  positive : ∀ i, y i ≠ 0 → a i = b i
  negative : ∀ i, z i ≠ 0 → a i = -b i
  budget : (∑ i, if y i = 0 ∧ z i = 0 then b i * x i else 0) / 30 ≤ W₀

/-- Real existence and one uniform binary-time program on rational data.
The output represents the character on the entire integer kernel. -/
def SignedSupportRepresentative : Prop :=
  (∀ {ι κ : Type} [Fintype ι] [Fintype κ] (T : Matrix κ ι ℤ) (p : ℕ)
      (h : ι → ℤ) (x y z a b : ι → ℝ) (W₀ : ℝ),
    SignedSupportData T p h x y z a b W₀ →
    ∃ g : ι → ℤ, (∀ v : ι → ℤ, T *ᵥ v = 0 → g ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      (∑ i, |(g i : ℝ)| * x i) ≤ 1170 * W₀) ∧
  ∃ (program : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (p : ℕ)
      (h : Vec ℤ n) (x y z a b : Fractions n) (W₀ : ℝ),
    let val := fun w : Fractions n ↦ fun i ↦ (w.val i : ℝ)
    let input := Value.pair (.integerMatrix T) (.pair (.idx p) (.pair (.integerVector h)
      (.pair (.fractions x) (.pair (.fractions y) (.pair (.fractions z)
        (.pair (.fractions a) (.fractions b)))))))
    SignedSupportData T p h (val x) (val y) (val z) (val a) (val b) W₀ →
    Runs program d e (input.words + input.width) input (fun out ↦
      ∃ g : Vec ℤ n, out = .integerVector g ∧
        (∀ v : Vec ℤ n, T *ᵥ v = 0 → g ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
        (∑ i, |(g i : ℝ)| * val x i) ≤ 1170 * W₀)

end GroupOptimization.TrimodularIP
