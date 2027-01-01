import GeneralDeltaIP.Paper6.AritySeparate

/-! # Aligning a separating pair of forms with the first-round cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A X : Space E} {S D T : Set E}
  {g : Bits E →ₗ[F] Bits R} {a b : Bits R →ₗ[F] F}
  {q : E → J} {x : Bits E}

theorem mask_disjoint (dis : Disjoint T D) (h : support x ⊆ D) :
    T.indicator x = 0 := by
  funext i
  by_cases hi : i ∈ T
  · rw [Set.indicator_of_mem hi]
    exact by_contra fun ne ↦ Set.disjoint_left.mp dis hi (h ne)
  exact Set.indicator_of_notMem hi _

theorem one_direction [Fintype R] {U : Space R} (dim : finrank F U ≤ 1)
    {u v : Bits R} (hu : u ∈ U) (hv : v ∈ U) (nu : u ≠ 0) (nv : v ≠ 0) : u = v := by
  have eq : Submodule.span F {u} = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)
    rwa [finrank_span_singleton nu]
  rw [← eq] at hv
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hv
  have ne : z ≠ 0 := fun h ↦ nv (hz.symm.trans (by rw [h,zero_smul]))
  rwa [(by decide : ∀ z : F, z ≠ 0 → z = 1) z ne,one_smul] at hz

def Silent (X : Space E) (g : Bits E →ₗ[F] Bits R) (S T : Set E) :=
  ∀ x ∈ X, g (T.indicator (S.indicator x)) = 0

namespace Divide

variable (h : Divide (keep A D) g S a b)
include h

theorem conflict [Fintype R] (inside : LinearMap.ker g ≤ A) (sub : T ⊆ D)
    (thin : width A g T ≤ 1) :
    Silent (keep A D) g S T ∨ Silent (keep A D) g Sᶜ T := by
  by_contra fail
  obtain ⟨left,right⟩ := not_or.mp fail
  unfold Silent at left right
  push Not at left right
  obtain ⟨u,hu,nu⟩ := left
  obtain ⟨v,hv,nv⟩ := right
  let y := T.indicator (S.indicator u)
  let z := T.indicator (Sᶜ.indicator v)
  have my : y ∈ keep A T := mask_inside sub (h.left _ hu)
  have mz : z ∈ keep A T := mask_inside sub (h.right _ hv)
  have eq : g y = g z := one_direction thin ⟨_,my,rfl⟩ ⟨_,mz,rfl⟩ nu nv
  have mem : y-z ∈ keep A D := by
    refine keep_self (inside (LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self]))) ?_
    intro i hi
    by_contra miss
    have yi : y i = 0 := by_contra fun ne ↦ miss (sub (supported_keep my ne))
    have zi : z i = 0 := by_contra fun ne ↦ miss (sub (supported_keep mz ne))
    exact hi (sub_eq_zero.mpr (yi.trans zi.symm))
  have ey : S.indicator (y-z) = y := by
    funext i
    by_cases hi : i ∈ S <;> by_cases ht : i ∈ T <;> simp [y,z,hi,ht]
  have ez : Sᶜ.indicator (y-z) = -z := by
    funext i
    by_cases hi : i ∈ S <;> by_cases ht : i ∈ T <;> simp [y,z,hi,ht]
  apply nu
  have m : y ∈ keep A D := ey ▸ h.left _ mem
  refine h.unique _ ⟨y,m,rfl⟩ ?_ ?_
  · have hit := h.zero _ mem
    rw [ey] at hit
    exact hit
  have rwz := h.away _ mem
  rw [ez,map_neg,map_neg,neg_eq_zero] at rwz
  exact (congrArg b eq).trans rwz

theorem ordered [Fintype R] (inside : LinearMap.ker g ≤ A) (w : Whole q D)
    (thin : ∀ j, width A g (fiber q j) ≤ 1) (j : J) :
    Silent (keep A D) g S (fiber q j) ∨ Silent (keep A D) g Sᶜ (fiber q j) := by
  by_cases hit : Disjoint (fiber q j) D
  · left
    intro x hx
    rw [mask_disjoint hit (supported_keep (h.left _ hx)),map_zero]
  obtain ⟨i,hi,hd⟩ := Set.not_disjoint_iff.mp hit
  exact h.conflict inside (fun _ hj ↦ w (Eq.trans hi (Eq.symm hj)) hd) (thin j)

end Divide

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
