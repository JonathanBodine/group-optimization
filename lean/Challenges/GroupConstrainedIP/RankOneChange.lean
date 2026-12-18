module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntervalOptimization
public import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Proposition 15.4. Optimization after a rank-one change
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

/-- Proposition 15.4 (Optimization after a rank-one change).
Under the hypotheses of Theorem 13.1, optimize for T + uvᵀ in deterministic strongly
polynomial time given integral u, v and a fixed bound on minors after adjoining vᵀ.
This also holds for T + a(T − T′) given any integer a and an integral T′ with bounded
minors and rank(T − T′) ≤ 1. -/
theorem rankOneChange
    (Δ h k B C : ℕ) (hΔ : 1 ≤ Δ) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (T : Matrix (Fin p) (Fin n) ℤ) (u : Fin p → ℤ) (v : Fin n → ℤ)
        (lo hi : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Near.RegularDeletion T h k → AllMinors T Δ →
        -- The singleton row index appends vᵀ below T.
        AllMinors (T.fromRows (Matrix.of fun _ : Fin 1 ↦ v)) B →
        Solves q d e (p + n + L.m)
          (.pair (boxInput L c T lo hi l' u') (.pair (.integerVector u) (.integerVector v)))
          (BoxOptimum L c (T + vecMulVec u v) lo hi l' u')) ∧
    (∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (T T' : Matrix (Fin p) (Fin n) ℤ) (a : ℤ)
        (lo hi : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → Near.RegularDeletion T h k → AllMinors T Δ → AllMinors T' C →
        (overQ (T - T')).rank ≤ 1 →
        Solves q d e (p + n + L.m)
          (.pair (boxInput L c T lo hi l' u') (.pair (Value.integerMatrix T') (.rat a)))
          (BoxOptimum L c (T + a • (T - T')) lo hi l' u')) := by
  sorry

end GroupConstrainedIP
end GroupOptimization
