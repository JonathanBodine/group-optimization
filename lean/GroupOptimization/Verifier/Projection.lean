import GroupOptimization.Verifier.Descent
import GroupOptimization.Verifier.Triangle

/-!
# Correct signed decompositions project to the requested tableau

We use an identity augmentation to recover the action on signed
columns from a kernel statement. Integer gluing implies both linear
algebra tests, even with scale one.
-/

namespace GroupOptimization.Verifier

open Polyhedra StarRefinement LaminarTrees Matrix BinaryMatroids
open private tableau_tu from GroupOptimization.Matroid.Sums

variable {p n : ℕ} {A : Mat ℤ p n}

theorem augmented_tu (h : TotallyUnimodular A) : TotallyUnimodular (tableau A) :=
  tableau_tu h

theorem tableau_action (A : Mat ℤ p n) (z : Vec ℤ (p+n)) (i : Fin p) :
    (tableau A *ᵥ z) i = z (i.castAdd n) + (A *ᵥ fun j ↦ z (j.natAdd p)) i := by
  simp [tableau, mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply, ite_mul]

theorem projection_ok {o : Output} (ho : o.Correct (tableau A)) :
    Projection o.tree A := by
  obtain ⟨_,_,_,_,hg,_⟩ := ho.2.2.1
  constructor
  · intro j
    let v : Vec ℤ n := fun k ↦ if k = j then 1 else 0
    let z := Fin.append (-(A *ᵥ v)) v
    have hz : tableau A *ᵥ z = 0 := by
      ext i
      rw [tableau_action]
      simp [z]
    obtain ⟨x,hx,h⟩ := (hg z).mpr hz
    refine ⟨1,by decide,x,fun b hb ↦ (allows_iff b x).mp (h b hb),fun k ↦ ?_⟩
    simpa [z,v] using hx (k.natAdd p)
  intro x hx i
  have h := (hg (fun i ↦ x i.val)).mp
    ⟨x,fun _ ↦ rfl,fun b hb ↦ (allows_iff b x).mpr (hx b hb)⟩
  have he := congrFun h i
  rw [tableau_action] at he
  exact he

end GroupOptimization.Verifier
