import GeneralDeltaIP.AstraWalks.Departed

/-! # Inverting the surviving principal block after specialization -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

theorem deleteObjects : DeleteObjects := by
  intro V I P G _ _ _ f p γ χ O M A B
  let C := cutT f p γ χ O
  let Z := C⁻¹.submatrix (fun x : Remain O ↦ x.val) (fun x : Remain O ↦ x.val)
  have mixed (x y : Node I P) (m : x.1 ∈ O) (n : y.1 ∉ O) :
      C⁻¹ x y = 0 ∧ C⁻¹ y x = 0 :=
    deleted_zero f p γ χ O x y m (fun e ↦ n (by rw [e]; exact m))
  have identity : B * Z = 1 := by
    ext x y
    have h := congrArg (fun N ↦ N x.val y.val) (C.mul_nonsing_inv (unit_cut f p γ χ O))
    change (C*C⁻¹) x.val y.val = (1 : Matrix _ _ _) x.val y.val at h
    rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (fun i : Node I P ↦ i.1 ∉ O)] at h
    have n : (∑ i : {i : Node I P // ¬ i.1 ∉ O}, C x.val i.val * C⁻¹ i.val y.val) = 0 :=
      sum_eq_zero fun i _ ↦ by
        rw [(mixed i.val y.val (not_not.mp i.property) y.property).1,mul_zero]
    rw [n,add_zero] at h
    rw [Matrix.mul_apply]
    change (∑ i : Remain O, deleted f p γ χ O x i * C⁻¹ i.val y.val) = _
    simp only [on_remain]
    simpa only [Matrix.one_apply,Subtype.val_inj] using h
  have unit : IsUnit B.det := IsUnit.of_mul_eq_one Z.det (by rw [← det_mul,identity,det_one])
  have eq : B⁻¹ = Z := Matrix.inv_eq_right_inv identity
  exact ⟨unit,C⁻¹,replacement f p γ χ O,fun x y ↦ by rw [eq]; rfl,mixed,
    fun i j u ↦ deleted_zero f p γ χ O (leaf i) (leaf j) u (by simp [leaf,mate])⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
