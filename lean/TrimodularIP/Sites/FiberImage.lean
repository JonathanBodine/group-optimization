import TrimodularIP.Sites.ShiftCone

/-!
# Which data survive a change of origin?

For any site vector the two cone fibers have the same image under any
linear map killing the displacement. On the smaller sets of unit lifts
we retain the readings at every site, without identifying individual rays.
See §5, Choosing a global minimum, and Claim 6.D.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites.Projection.SitesMap

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {I : Finset ι} {I' : Finset ι'} {v : Fin n → ℝ}
  (s : SitesMap D F D' F' v I I')

include s

/-- This applies in particular to the quotient by the line through v.
The site coordinates may be arbitrary real values. -/
theorem fiber_image {W : Type} [AddCommGroup W] [Module ℝ W]
    (f : (Fin n → ℝ) →ₗ[ℝ] W) (hv : f v = 0) (u : ι → ℝ) (u' : ι' → ℝ)
    (hu : ∀ i : I, u' (s.e i).val = u i.val) :
    f '' {x | 0 ≤ realMat D *ᵥ x ∧ Over D I x u} =
      (fun y ↦ f (s.L y)) '' {y | 0 ≤ realMat D' *ᵥ y ∧ Over D' I' y u'} := by
  have hz (i : I) : (realMat D *ᵥ v) i.val = 0 := by
    rw [← s.origin,← s.site,mulVec_zero]
    rfl
  ext w
  constructor
  · rintro ⟨x,⟨hx,hxu⟩,rfl⟩
    obtain ⟨y,hy,t,_,he⟩ := s.realize hx
    refine ⟨y,⟨hy,?_⟩,?_⟩
    · intro j hj
      obtain ⟨i,hi⟩ := s.e.surjective ⟨j,hj⟩
      have h := s.coordinate y i
      rw [he,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,hz i,smul_zero,sub_zero,
        hxu _ i.property,← hu,hi] at h
      exact h
    · change f (s.L y) = f x
      rw [he,map_sub,map_smul,hv,smul_zero,sub_zero]
  rintro ⟨y,⟨hy,hyu⟩,rfl⟩
  obtain ⟨x,hx,t,_,rfl⟩ := s.reverse_realize hy
  refine ⟨_,⟨hx,?_⟩,?_⟩
  · intro j hj
    let i : I := ⟨j,hj⟩
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hz i,smul_zero,add_zero,
      ← s.coordinate y i,hyu _ (s.e i).property,hu]
  · rw [map_add,map_smul,hv,smul_zero,add_zero]

/-- Both charts have lifts at a given site. Any two such lifts agree
modulo the kernel of all site rows in the old chart. -/
theorem lift_classes {γ γ' : Fin n → ℤ} (h : LocalData D F γ I)
    (h' : LocalData D' F' γ' I') (i : I) :
    (Lifts D I i.val).Nonempty ∧ (Lifts D' I' (s.e i).val).Nonempty ∧
    ∀ x ∈ Lifts D I i.val, ∀ y ∈ Lifts D' I' (s.e i).val,
      x - s.L y ∈ kernel D I := by
  obtain ⟨r,hr⟩ := lift_exists h i.property
  obtain ⟨r',hr'⟩ := lift_exists h' (s.e i).property
  refine ⟨⟨_,r,hr,rfl⟩,⟨_,r',hr',rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  apply mem_kernel.mpr
  intro j hj
  let k : I := ⟨j,hj⟩
  rw [mulVec_sub,Pi.sub_apply,← s.coordinate (realVec b) k,
    (lift_mem h ha).2 _ hj,(lift_mem h' hb).2 _ (s.e k).property,sub_eq_zero]
  have he := (Correspond.single s i).2.2 k
  simp only [bit,he]
  rfl

end GroupOptimization.TrimodularIP.Sites.Projection.SitesMap
