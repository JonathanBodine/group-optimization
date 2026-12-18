module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.TableData

/-!
# Section 6. Labels and penalties chosen at tables
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM Tables

/-- Lemma 6.3 (Isolation with tables). For an inclusion-minimal set supporting
an optimum of (6.3), at most h(m,d) requirements of each kind make S the
least minimizer of f alone. The tables satisfy (6.1) for −f as in Theorem 6.2. -/
theorem isolationWithTables (G : Type) [AddCommGroup G] [Fintype G]
    (d : ℕ) (hd : 1 ≤ d) (V : Type) [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (hL : RingFamily L) (labels : V → G) (offset r : G)
    {k : ℕ} (T : Fin k → Table V G ℚ d) (tables : ∀ j, (T j).Valid L)
    (f : Finset V → ℚ) (hf : SubmodularOn L f) (hu : Uncross L T (-f))
    (S : Finset V) (opt : Minimal (fun X ↦ ∃ w, Minimum L labels offset r T f X w) S) :
    let h := depth (Fintype.card G) d
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      Least (pin L P Q) f S := by
  sorry

end GroupOptimization.CongruencySubmodular
