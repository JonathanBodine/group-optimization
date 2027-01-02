import GroupOptimization.DeltaModularIP.Shared.PathBundle.Combine

/-! # Polynomial bounds for arrays of indices and binary matrices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSize

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

open TrimodularIP.Margin

variable {Ω : Type} {N n m : Ω → ℕ} {x y : Ω → Value}

theorem pair (a : Time N (fun i ↦ size (x i))) (b : Time N (fun i ↦ size (y i))) :
    Time N (fun i ↦ size (.pair (x i) (y i))) :=
  ((a.add b).add (.const 1)).mono fun _ ↦ size_pair ..

theorem idx (a : Time N n) : Time N (fun i ↦ size (.idx (n i))) :=
  (a.add (.const 1)).add (.const 0)

theorem pts {c : ∀ i, Fin (n i) → Fin (m i)} (a : Time N n) (b : Time N m) :
    Time N (fun i ↦ size (points (c i))) := by
  have h : Time N (fun i ↦ (points (c i)).words) := by
    refine (((a.mul b).add a).add (.const 1)).mono fun i ↦ ?_
    simp only [points,Value.words]
    have bound := Finset.sum_le_sum (s := univ) (f := fun j ↦ (c i j).val + 1)
      (g := fun _ ↦ m i) (fun j _ ↦ (c i j).isLt)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bound
    omega
  exact h.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)

theorem mat {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (ZMod 2)}
    (a : Time N n) (b : Time N m) :
    Time N (fun i ↦ size (BinaryCode.matrix (A i))) := by
  refine (SignTable.sourceTime (A := A) a b).mono fun i ↦ ?_
  simp only [TrimodularIP.Margin.size,SignTable.source,Value.words,Value.width]
  omega

end GroupOptimization.DeltaModularIP.Shared.PathSize

end
