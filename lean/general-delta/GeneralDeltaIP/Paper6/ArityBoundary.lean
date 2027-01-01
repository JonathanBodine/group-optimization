import GeneralDeltaIP.Paper6.ArityDecompose

/-! # Identifying the boundary rank from projection and section -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

open Replication

variable {E H R : Type} {A : Space E} {U : Space H} {K D : Set H}
  {g : Bits E →ₗ[F] Bits R} {u : E → H}

theorem coord_mask (u : E → H) (D : Set H) (x : Bits H) :
    (u ⁻¹' D).indicator (read F u x) = read F u (D.indicator x) :=
  funext fun _ ↦ Set.indicator_comp_right (s := D) (g := x) u

theorem copy_mask (u : E → H) (D : Set H) (B : Space H) :
    keep (copies B u) (u ⁻¹' D) = copies (keep B D) u := by
  ext x
  rw [Wing.mem_keep_iff]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,mask_mem D hy,(coord_mask ..).symm⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨y,hy,rfl⟩ := Wing.mem_keep_iff.mp hw
  exact ⟨_,⟨y,hy,rfl⟩,coord_mask ..⟩

theorem masked_copies (inj : Injective u) (B : Space H) (S : Set E) :
    keep (copies B u) S = copies (keep B (u '' S)) u := by
  rw [← copy_mask,Set.preimage_image_eq _ inj]

theorem small_support {X : Space H} [Fintype H]
    (sub : ∀ x ∈ X, support x ⊆ Set.range u) :
    finrank F (copies X u) = finrank F X := by
  have zero : X ⊓ LinearMap.ker (read F u) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨hx,k⟩
    rw [Submodule.mem_bot]
    funext i
    by_contra ne
    obtain ⟨j,rfl⟩ := sub x hx ne
    exact ne (congrFun (LinearMap.mem_ker.mp k) j)
  have eq := finrank_map_add_finrank_inf_ker X (read F u)
  rwa [zero,finrank_bot,add_zero] at eq

theorem pass_ker [Fintype H] (inj : Injective u) (loc : Set.range u = Kᶜ)
    (ker : LinearMap.ker g = copies (center (dual U) K) u) (S : Set E) :
    keep (copies (dual U) u) S ⊓ LinearMap.ker g =
      copies (center (dual U) (u '' S)ᶜ) u := by
  rw [ker,masked_copies inj]
  apply le_antisymm
  · rintro _ ⟨⟨x,hx,eq⟩,y,hy,rfl⟩
    have sub := supported_keep hx
    refine ⟨y,Wing.mem_center_iff.mpr ⟨hy.1,?_⟩,rfl⟩
    intro j miss
    by_cases hj : j ∈ Set.range u
    · obtain ⟨i,rfl⟩ := hj
      exact (congrFun eq i).symm.trans (by_contra fun ne ↦ miss (sub ne))
    rw [loc] at hj
    exact (Wing.mem_center_iff.mp hy).2 _ (not_not.mp hj)
  rintro _ ⟨x,hx,rfl⟩
  have sub : support x ⊆ u '' S :=
    fun _ hi ↦ by_contra fun no ↦ hi ((Wing.mem_center_iff.mp hx).2 _ no)
  exact ⟨⟨_,keep_self hx.1 sub,rfl⟩,x,Wing.mem_center_iff.mpr ⟨hx.1,fun j hj ↦ by
    by_contra ne
    have hit : j ∈ Set.range u := Set.image_subset_range u S (sub ne)
    rw [loc] at hit
    exact hit hj⟩,rfl⟩

theorem center_dim [Fintype H] (U : Space H) (D : Set H) :
    finrank F (center U Dᶜ) = finrank F (sectionSpace U D) :=
  (finrank_sectionSpace_eq_finrank_inf_ker U D).symm

theorem keep_dim [Fintype H] (U : Space H) (D : Set H) :
    finrank F (keep U D) = finrank F (project U D) := by
  rw [keep,finrank_cutSum,finrank_bot,add_zero]

theorem rank_formula [Fintype E] [Fintype H]
    (inj : Injective u) (loc : Set.range u = Kᶜ)
    (ker : LinearMap.ker g = copies (center (dual U) K) u) (S : Set E) :
    width (copies (dual U) u) g S = cutOrder U (u '' S) := by
  let D := u '' S
  have sub : D ⊆ Set.range u := Set.image_subset_range _ _
  have h1 : finrank F (copies (center (dual U) Dᶜ) u) = finrank F (sectionSpace (dual U) D) :=
    (small_support fun _ hx ↦ Set.Subset.trans (Pair.mem_onSet.mp hx).2 sub).trans (center_dim ..)
  have h2 : finrank F (keep (copies (dual U) u) S) = finrank F (project (dual U) D) := by
    rw [masked_copies inj]
    exact (small_support fun _ hx ↦ Set.Subset.trans (supported_keep hx) sub).trans (keep_dim ..)
  have eq := finrank_map_add_finrank_inf_ker (keep (copies (dual U) u) S) g
  have cut := cutOrder_add_finrank_sectionSpace (dual U) D
  rw [pass_ker inj loc ker,h1,h2] at eq
  rw [cutOrder_dual] at cut
  exact Nat.add_right_cancel (eq.trans cut.symm)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
