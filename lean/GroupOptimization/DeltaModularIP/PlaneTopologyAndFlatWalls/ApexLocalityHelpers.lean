import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

private theorem apexLocality_aux_shift {p b α : ℕ} (A : Central p b α)
    {u : Point} (hu : u ∈ sites A.Hc.h) : A.d + u ∈ sites A.H.h := by
  have h := (A.margin u ⟨⟨hu.1,hu.2.2.1⟩,hu.2.1,hu.2.2.2.1⟩).1
  obtain ⟨v,_,_,_,_,eq⟩ := A.square
  rw [eq] at h
  exact h.1

theorem apexLocality_aux_link {p b α : ℕ} (A : Central p b α)
    {l : Point × Point} (hl : l ∈ links A.Hc.h) :
    (A.d + l.1,A.d + l.2) ∈ links A.H.h \ A.H.omitted := by
  refine ⟨⟨apexLocality_aux_shift A hl.1,apexLocality_aux_shift A hl.2.1,?_⟩,
    (A.subwall.2.2.2.2.2.2 l hl).1⟩
  rcases hl.2.2 with h | ⟨h,ho⟩
  · left
    rw [h]
    exact Prod.ext (Nat.add_assoc _ _ _).symm rfl
  · right
    rw [h]
    refine ⟨Prod.ext rfl (Nat.add_assoc _ _ _).symm, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add]
    obtain ⟨i,hi⟩ := A.subwall.2.1
    obtain ⟨j,hj⟩ := A.subwall.2.2.1
    rw [Nat.odd_iff] at ho ⊢
    omega

theorem apexLocality_aux_transfer {p b α : ℕ} (A : Central p b α)
    {u : Point} {v : A.Vtx} (hv : v ∈ A.Hc.owns u) : v ∈ A.H.owns (A.d + u) := by
  refine ⟨apexLocality_aux_shift A hv.1, ?_⟩
  rcases hv.2 with h | ⟨l,hl,rfl,i,hi,hi',rfl⟩
  · exact .inl (h.trans (A.subwall.2.2.2.2.2.1 u hv.1))
  · obtain ⟨_,hlen,hs,_⟩ := A.subwall.2.2.2.2.2.2 l hl.1
    exact .inr ⟨_,apexLocality_aux_link A hl.1,rfl,i,hi,hi'.trans_eq hlen,(hs i hi'.le).symm⟩

open Matrix in
theorem apexLocality_aux_transpose {I J : Type} [Fintype I] [Fintype J]
    (P : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2)) :
    ∃ f : (J → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2), ∀ a z, f a ⬝ᵥ z = a ⬝ᵥ P z := by
  refine ⟨(LinearMap.toMatrix' P).vecMulLinear,fun a z ↦ ?_⟩
  change a ᵥ* LinearMap.toMatrix' P ⬝ᵥ z = _
  rw [← dotProduct_mulVec,LinearMap.toMatrix'_mulVec]

end GroupOptimization.DeltaModularIP
end
