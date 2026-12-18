module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableOracle

/-!
# Proposition C.3. Exact depth with tables
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM GroupSFM.Machine Tables

namespace TableDepth

/-- Proposition 4.1. For finite G, h*(G) is the least bound valid in Theorem 1.2.
That theorem gives a nonempty set of bounds. For a direct sum of cyclic ℓ-groups
Proposition 4.1 computes h*(G) as ∑ i, (ℓ ^ μ i − 1). -/
def hStar (G : Type) [AddCommGroup G] : ℕ := sInf (transversalBounds G)

variable (G : Type) [AddCommGroup G] [Fintype G] (d h : ℕ)

/-- Proposition C.3. Theorem 6.1 with bound h for every Z containing zero,
without imposing the uncrossing condition (6.1). -/
def Transversal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), RingFamily L → ∅ ∈ L →
  ∀ (labels : V → G) (offset : G) (k : ℕ) (T : Fin k → Table V G ℝ d),
    (∀ j, (T j).Valid L) → ∀ F : Finset V → ℝ, Supermodular L F → F ∅ = 0 →
    ∀ Z : Finset G, 0 ∈ Z → DefaultZero offset T → Avoids L labels offset T F Z →
      ∃ P : Finset V, P.card ≤ h ∧ Meets L F P

/-- Proposition C.3. Without (6.1), the depth h suffices in Theorem 6.2. The oracle
bounds use h, and on feasible instances Enum(h) lists a set supporting optimal options. -/
def Minimization : Prop :=
  ∀ e : Fin (Fintype.card G) ≃ G, ∃ (p : Code) (c b : ℕ),
    ∀ (n : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
    ∀ (labels : Fin n → G) (offset r : G) (k : ℕ) (T : Fin k → Table (Fin n) G ℚ d),
      (∀ j, (T j).Valid L) → ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        -- On this same instance require both a bounded oracle algorithm and
        -- coverage of an optimum by Enum(h) whenever a feasible choice exists.
        Solves e h p c b L labels offset r T f ∧
        ((∃ X w, Feasible L labels offset r T X w) →
          ∃ S w, Minimum L labels offset r T f S w ∧ Listed h L f S)

/-- Proposition C.3. Even with (6.1) and Z = {0}, some instance needs h elements
to meet its positive sets. -/
def SharpTransversal : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (L : Finset (Finset V))
    (labels : V → G) (offset : G) (k : ℕ) (T : Fin k → Table V G ℝ d) (F : Finset V → ℝ),
    RingFamily L ∧ ∅ ∈ L ∧ (∀ j, (T j).Valid L) ∧ Supermodular L F ∧ F ∅ = 0 ∧
    Uncross L T F ∧ DefaultZero offset T ∧ Avoids L labels offset T F {0} ∧
    ∀ P, Meets L F P → h ≤ P.card

/-- Proposition C.3. Some feasible instance of (6.3) satisfies (6.1) but no depth
smaller than h lists a set supporting optimal options. -/
def SharpEnumeration : Prop :=
  ∃ (n : ℕ) (L : Finset (Finset (Fin n))) (labels : Fin n → G) (offset r : G)
    (k : ℕ) (T : Fin k → Table (Fin n) G ℚ d) (f : Finset (Fin n) → ℚ),
    RingFamily L ∧ (∀ j, (T j).Valid L) ∧ SubmodularOn L f ∧ Uncross L T (-f) ∧
    (∃ S w, Minimum L labels offset r T f S w) ∧
    ∀ h' < h, ∀ S w, Minimum L labels offset r T f S w → ¬ Listed h' L f S

end TableDepth

open TableDepth

/-- Proposition C.3 (Exact depth with tables). For any finite abelian group G of
prime-power order, d · h*(G) suffices for the transversal bound of Theorem 6.1
and the enumeration depth of Theorem 6.2 without (6.1). Both bounds are attained
even with (6.1), taking Z = {0} for the transversal. -/
theorem primeTableDepth (G : Type) [AddCommGroup G] [Fintype G]
    (order : IsPrimePow (Fintype.card G)) (d : ℕ) (hd : 1 ≤ d) :
    let h := d * hStar G
    Transversal G d h ∧ Minimization G d h ∧ SharpTransversal G d h ∧ SharpEnumeration G d h := by
  sorry

end GroupOptimization.CongruencySubmodular
