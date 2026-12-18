module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Section 2. Minimization by enumeration
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM GroupSFM.Machine

/-- Lemma 2.1 (Isolation by membership requirements). For an inclusion-minimal
optimum of label r, at most h inclusions and h exclusions make it the least
minimizer of f over L[P,Q]. The transversal bound h must hold on every ground set. -/
theorem isolationByMembership (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)) (hL : RingFamily L)
    (f : Finset V → ℝ) (hf : SubmodularOn L f) (labels : V → G) (r : G) (S : Finset V)
    (opt : Minimal (Minimizes (fiber L labels r) f) S)
    (h : ℕ) (bound : h ∈ transversalBounds G) :
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      Least (pin L P Q) f S := by
  sorry

/-- Section 2.1. Position i contains the least minimizer S for requirement pair i
and the minimum f(S) of f over L[P,Q]. Each eligible pair with nonempty restriction occurs
once, even when different pairs give the same candidate. -/
def Enumerates {n : ℕ} (h : ℕ) (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ)
    (candidates : List (Finset (Fin n) × ℚ)) : Prop :=
  ∃ pairs : List (Finset (Fin n) × Finset (Fin n)), pairs.Nodup ∧
    (∀ P Q, (P, Q) ∈ pairs ↔
      Disjoint P Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧ (pin L P Q).Nonempty) ∧
    List.Forall₂ (fun (P, Q) (S, z) ↦ Least (pin L P Q) f S ∧ z = f S) pairs candidates

/-- Lemma 2.2 (Enumeration of least minimizers). With only the ground-set size
and depth as input, Enum(h) lists at most (n+1)^(2h) least minimizers with their
exact values using at most (n+1)^(2h+1) minimizations. Each call has at most
h inclusions and h+1 exclusions. For every way of breaking ties the whole run costs (n+2)^(O(h+1)),
with register widths polynomial in n, h and the largest reply width. -/
theorem enumerationOfLeastMinimizers :
    ∃ (p : Code) (c b : ℕ), ∀ (n h : ℕ) (L : Finset (Finset (Fin n))), RingFamily L →
      ∀ f : Finset (Fin n) → ℚ, SubmodularOn L f →
        WithRequests (oracleCall L f h) p (.pair (.idx n) (.idx h)) fun t y ↦
          t.calls ≤ (n + 1) ^ (2 * h + 1) ∧
          -- The same run pays for generating the requirements, the calls and the output.
          t.time ≤ (n + 2) ^ (c * (h + 1)) ∧ t.bits ≤ (n + h + 2 + t.seen) ^ b ∧
          ∃ candidates,
            Enumerates h L f candidates ∧ candidates.length ≤ (n + 1) ^ (2 * h) ∧
            y = .ofList (fun (S, z) ↦ .pair (.mask S) (.rat z)) candidates := by
  sorry

end GroupOptimization.CongruencySubmodular
