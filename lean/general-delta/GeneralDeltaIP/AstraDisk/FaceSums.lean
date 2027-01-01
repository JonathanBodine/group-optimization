import GeneralDeltaIP.AstraDisk.TurningFaces

/-! # Gradients annihilate the face sums -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

lemma Drawing.endSum (g : Drawing a b J W) (h : Plane → ZMod 2) (e : E) :
    (∑ p ∈ g.finite.toFinset, if p ∈ J e then h p else 0) = h (a e) + h (b e) := by
  have eq : g.finite.toFinset.filter (· ∈ J e) = {a e,b e} := by
    ext p
    simpa using Set.ext_iff.mp (g.vertices e) p
  rw [← Finset.sum_filter,eq,Finset.sum_pair (Arm.ne (g.edge e).2)]

variable [Fintype E] {u : E → ZMod 2}

def Tests (L R : E → Set Plane) (u : E → ZMod 2) :=
  ∀ z : Set Plane → ZMod 2, ∑ e, u e * (z (L e) + z (R e)) = 0

lemma Drawing.annihilate (g : Drawing a b J W) (s : TwoFaces J W L R)
    (grad : Gradient a b u) : Tests L R u := by
  obtain ⟨h,eq⟩ := grad
  intro z
  let f := fun e ↦ z (L e) + z (R e)
  have zero : ∀ p ∈ g.finite.toFinset, (∑ e, if p ∈ J e then f e else 0) = 0 := by
    intro p hp
    rw [← Finset.sum_filter,Finset.sum_subtype _ (p := fun e ↦ p ∈ J e)
      (by simp) f]
    exact g.sectorsEven (g.finite.mem_toFinset.mp hp) s z
  calc
    _ = ∑ e, ∑ p ∈ g.finite.toFinset, h p * (if p ∈ J e then f e else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [eq,← g.endSum h,Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [f,mul_ite,ite_mul]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun p hp ↦ by rw [← Finset.mul_sum,zero p hp,mul_zero]

lemma Tests.faces (test : Tests L R u) : FaceEquations L R u := by
  intro F
  have eq := test fun P ↦ if P = F then 1 else 0
  simpa [mul_add,mul_ite] using eq

lemma FaceEquations.tests (f : FaceEquations L R u) : Tests L R u := by
  intro z
  let S := Finset.univ.image L ∪ Finset.univ.image R
  have sum : ∀ e A, A ∈ S → (∑ F ∈ S, ((if A = F then u e else 0) * z F)) = u e * z A := by
    intro e A h
    simp [ite_mul,h]
  calc
    _ = ∑ e, ∑ F ∈ S, ((if L e = F then u e else 0) +
          (if R e = F then u e else 0)) * z F := by
      apply Finset.sum_congr rfl
      intro e _
      have l : L e ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_univ e))
      have r : R e ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_univ e))
      simp only [add_mul,Finset.sum_add_distrib,sum e _ l,sum e _ r,mul_add]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun F _ ↦ by rw [← Finset.sum_mul,f F,zero_mul]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
