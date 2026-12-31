import GeneralDeltaIP.MatrixPorts.Correction
import GeneralDeltaIP.MatrixPorts.Read
import GeneralDeltaIP.MatrixPorts.Replace

/-!
# A bounded type display for a matrix bag

The type is the signed column on the selected row basis. The tag
reads the first component of its singleton trace. Scalar corrections
lift to reversible transfers, so the port limit bounds every disjoint
packing of admissible token sets.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

theorem Slots.limit (L : Slots D) (e : Fin c ≃ L.rules.Token)
    (v : D.Valid (.matrix r A) K P) : Limit (Admits A e) K := by
  intro m f good disj
  choose x ker fits paid using good
  refine v.limit m x (fun i ↦ L.feasible e v (ker i) (fits i) (paid i)) ?_
  intro i
  rcases L.all i with none | ⟨j, rfl⟩
  · refine ⟨0, ⟨v.zero _, by rw [neg_zero]; exact v.zero _⟩, ?_⟩
    simp [none, Tiny]
  obtain ⟨z, ok, rev, small⟩ := correction disj j (fun i ↦ x i j) (fun i ↦ fits i j)
  refine ⟨pad z, ⟨(L.ok j z).mp ok, ?_⟩, ?_⟩
  · rw [← map_neg]
    exact (L.ok j _).mp rev
  simp_rw [L.read]
  rw [← map_sum, ← map_add]
  exact tiny_pad small


end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

namespace GroupOptimization.GeneralDeltaIP.Packing

open MatrixPorts

theorem matrixPorts : MatrixPorts := by
  classical
  intro I _ a n r K D A P v
  obtain ⟨L⟩ := slots v
  let e := (Fintype.equivFin L.rules.Token).symm
  obtain ⟨τ, stable⟩ := Rules.stable_types v.shape.1 v.shape.2.1 e
  exact ⟨_, τ, Rules.Admits A e, L.tag e, L.limit e v, stable, L.visible e v⟩

end GroupOptimization.GeneralDeltaIP.Packing
