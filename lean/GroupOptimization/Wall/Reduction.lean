module

public import GroupOptimization.Wall.Bramble

/-!
# Reduction to a generating wall

Auxiliary wall reduction for Theorem 1.3. The parameters N and q are independent of the
unrooted wall theorem. The coefficient is exactly m⁴, for any positive
threshold w at order q. Loops and parallel arcs are allowed.
-/

@[expose] public section

namespace GroupOptimization.Wall

open LinkageWall RootedWall GainGraphs PackingTransversals Finset
open scoped Classical

universe u v z

variable {q w N m : ℕ}

/-- The subgroup conclusion of Theorem 1.3 through order m. -/
def Through (m b : ℕ) : Prop :=
  ∀ (G : Type z) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G → Fintype.card G ≤ m →
    ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] (D : GainMultidigraph V E G),
      gainSpectrum D ≠ Set.univ →
        ∃ (X : Finset V) (H : AddSubgroup G), X.card ≤ b ∧ H ≠ ⊤ ∧
          gainSpectrum (D.deleteVerts X) = H

/-- A single subdivided wall whose near components generate G
after every deletion of fewer than N vertices. -/
def Obstruction (m q N : ℕ) : Prop :=
  ∃ (G : Type z) (_ : AddCommGroup G) (_ : Fintype G),
    2 ≤ Fintype.card G ∧ Fintype.card G ≤ m ∧
    ∃ (V : Type u) (E : Type v) (_ : Fintype V) (_ : Fintype E)
      (D : GainMultidigraph V E G),
      gainSpectrum D ≠ Set.univ ∧ ∃ T : WallSubdivision D.digraph q, Closing (D := D) T N

theorem solve (hw : 0 < w) (hn : 1 ≤ N) (hq : N < q) (hu : Unrooted.{u} q w)
    (clear : ¬ Obstruction.{u,v,z} m q N) (j k : ℕ) (hj : j ≤ m) :
    Solver.{u,v,z} j k (N*w) := by
  induction j using Nat.strong_induction_on generalizing k with
  | ind j small =>
    induction k using Nat.strong_induction_on with
    | ind k split =>
      have ih : Earlier.{u,v,z} j k (N*w) := by
        rintro i l (hi | ⟨rfl,hl⟩)
        · exact small i hi l (hi.le.trans hj)
        · exact split l hl
      intro G _ _ he V E _ _ D hk
      subst j
      by_contra fail
      have h : Critical D k (N*w) := ⟨hk,fail,ih⟩
      exact clear ⟨G,inferInstance,inferInstance,h.bounds.1.trans h.bounds.2,hj,
        V,E,inferInstance,inferInstance,D,
        nonfull_of_unsolved fail,h.wall hw hn hq hu⟩

/-- Wall reduction for Theorem 1.3 with an arbitrary admissible value of w(q). -/
theorem reduction (hw : 0 < w) (hn : 1 ≤ N) (hq : N < q) (hu : Unrooted.{u} q w)
    (fail : ¬ Through.{u,v,z} m (m^4*N*w)) : Obstruction.{u,v,z} m q N := by
  by_contra clear
  apply fail
  intro G _ _ _ hm V E _ _ D ho
  have hc : (gainSpectrum D).ncard ≤ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (gainSpectrum D)
  have hs := solve hw hn hq hu clear _ _ hm G rfl V E D rfl
  refine (hs.mono ?_).proper ho
  exact (budget_mono hm (hc.trans hm)).trans_eq (by unfold budget; ring)

end GroupOptimization.Wall
