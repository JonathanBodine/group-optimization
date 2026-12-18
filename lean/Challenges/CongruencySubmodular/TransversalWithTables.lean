module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableData

/-!
# Theorem 6.1. Transversal with tables
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive Tables

/-- Theorem 6.1 (Transversal with tables). Assume (6.1), zero default label at ∅,
and that every choice of positive net value avoids Z, where 0 ∈ Z. Then at most
β(G,d,Z) elements meet every member on which F is positive. -/
theorem transversalWithTables (G : Type*) [AddCommGroup G] [Fintype G] (d : ℕ) (hd : 1 ≤ d)
    (V : Type*) [DecidableEq V] [Fintype V] (L : Finset (Finset V))
    (hL : RingFamily L) (h0 : ∅ ∈ L) (labels : V → G) (offset : G)
    {k : ℕ} (T : Fin k → Table V G ℝ d) (tables : ∀ j, (T j).Valid L)
    (F : Finset V → ℝ) (hs : Supermodular L F) (hz : F ∅ = 0)
    (hu : Uncross L T F) (Z : Finset G) (hZ : 0 ∈ Z)
    (ht : DefaultZero offset T) (ha : Avoids L labels offset T F Z) :
    ∃ P : Finset V, P.card ≤ beta (Fintype.card G) d Z.card ∧ Meets L F P := by
  sorry

end GroupOptimization.CongruencySubmodular
