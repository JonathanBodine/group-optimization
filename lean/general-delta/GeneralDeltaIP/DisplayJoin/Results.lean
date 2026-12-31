import GeneralDeltaChallenges.DisplayJoin
import GeneralDeltaIP.DisplayOrient.Results
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.DisjointCap.Results

/-! # Cost and cap of reassembled shores -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Binary Saturation Cap Replication
open scoped Classical

private theorem compareCopies {X Y : Type} (e : X ≃ Y)
    (U : Submodule ℚ (Y → ℚ)) (V : Submodule ℚ (X → ℚ)) :
    codimSum U (copies V e.symm) = codimSum (copies U e) V := by
  have h : Function.RightInverse e e.symm := e.symm_apply_apply
  rw [← codimSum_equiv e U (copies V e.symm), copies_leftInverse V h]

private theorem outsideSegment {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (q : Bool) :
    copies (slice L (↑X : Set (Fin n))ᶜ q) (outside X) = segment L Xᶜ q := by
  cases q <;> simp only [segment,slice,Bool.false_eq_true,ite_true,ite_false,
    sectionSpace,project,copies,← Submodule.map_comp]
  · rfl
  exact congrArg (Submodule.map _) (show
    L ⊓ (restrictCoords ℚ (↑X : Set (Fin n))ᶜᶜ).ker =
      L ⊓ (restrictCoords ℚ (↑Xᶜ : Set (Fin n))ᶜ).ker by rw [Finset.coe_compl])

theorem joinCost : JoinCost := by
  intro n L X p q V Y
  refine (codimSum_triangle _ (cutSum (↑X) (slice L (↑X) p)
    (slice L (↑X : Set (Fin n))ᶜ q)) _).trans ?_
  rw [assemble,codimSum_cutSum,compareCopies (outside X),outsideSegment,add_assoc (2 * _)]
  exact Nat.add_le_add (forkCost L (↑X) p q)
    (Nat.add_le_add_right (compareCopies (X.orderIsoOfFin rfl).toEquiv (slice L (↑X) p) V).le _)

theorem joinCap : JoinCap := by
  intro n X V Y
  rw [assemble,disjointCap,rho_copies (X.orderIsoOfFin rfl).symm.surjective,
    rho_copies (outside X).symm.surjective]

end GroupOptimization.GeneralDeltaIP.DisplayTree
