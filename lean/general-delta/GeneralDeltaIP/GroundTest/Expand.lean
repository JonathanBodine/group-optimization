import GeneralDeltaIP.GroundTest.Links
import GeneralDeltaIP.PathShape.Results

/-! # Summing the edge equations along a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Path

open Finset Matrix Module Cap
open scoped Classical

variable {N n m : ℕ} {π : Fin N → Fin n} {A : Matrix (Fin n) (Fin m) ℤ}

theorem groundFromSums
    (orig : ∀ i j, ∑ e ∈ univ.filter (fun e ↦ π e = i), base π A e j = A i j)
    (extra : ∀ i j, ∑ e ∈ univ.filter (fun e ↦ π e = i), link π e j = 0)
    (simple : ∀ i, Simple (A i)) (root : grounded A) : grounded (expand π A) := by
  rw [criterion _ (shape π A simple)]
  intro x h
  apply links_zero x h
  let y := fun i : Fin m ↦ x (i.castAdd (bridges π).card)
  suffices A.map (Int.castRingHom (ZMod 2)) *ᵥ y = 0 from
    fun i ↦ congrFun ((criterion A simple).mp root y this) i
  funext i
  let B := univ.filter (fun e ↦ π e = i)
  have eq : ∑ e ∈ B, ((expand π A).map (Int.castRingHom (ZMod 2)) *ᵥ x) e = 0 := by
    rw [h]
    simp
  simp only [mulVec,dotProduct,Fin.sum_univ_add,Matrix.map_apply,Int.coe_castRingHom,
    expand, Matrix.of_apply,Fin.append_left,Fin.append_right,sum_add_distrib] at eq
  rw [sum_comm, sum_comm (s := B)] at eq
  simp only [← sum_mul,← Int.cast_sum,B,orig,extra,Int.cast_zero,zero_mul,sum_const_zero,
    add_zero] at eq
  exact eq

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Path
