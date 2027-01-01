import GeneralDeltaIP.Paper6.ArityBoundary

/-! # An anchor-parallel first cell has no remaining private constraint -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

open Replication

variable {E H R : Type} [Fintype H] {A : Space E} {U : Space H} {K D : Set H}
  {g : Bits E →ₗ[F] Bits R} {u : E → H}

theorem Redundant.cycle (red : Redundant U K) {j} (hj : j ∈ K) :
    ∃ y ∈ dual U, support y ⊆ K ∧ y j ≠ 0 := by
  by_contra! no
  let v : K := ⟨j,hj⟩
  have eq : Pi.single v 1 ∈ dual (sectionSpace (dual U) K) := by
    rw [mem_dual]
    intro z hz
    obtain ⟨y,hy,zero,rfl⟩ := mem_sectionSpace.mp hz
    rw [dotProduct_single,mul_one]
    exact no y hy (fun _ hi ↦ by_contra fun miss ↦ hi (congrFun zero ⟨_,miss⟩))
  rw [dual_sectionSpace,dual_dual] at eq
  obtain ⟨x,hx,one⟩ := mem_project.mp eq
  have only (i) (hi : i ∈ K ∩ support x) : i = j := by
    by_contra diff
    have neq : (⟨i,hi.1⟩ : K) ≠ v := fun e ↦ diff (congrArg Subtype.val e)
    exact hi.2 ((congrFun one ⟨i,hi.1⟩).trans (Pi.single_eq_of_ne neq _))
  have z := red x hx (fun i hi k hk ↦ (only i hi).trans (only k hk).symm) _ hj
  exact one_ne_zero (((congrFun one v).trans (Pi.single_eq_same _ _)).symm.trans z)

theorem frame_pass (pos : Set.range u = Kᶜ) (red : Redundant U K)
    (live : ∀ j ∈ K, Live U j) (one : One K D) (small : cutOrder U D ≤ 1)
    (hit : ¬Disjoint K D) :
    keep (copies (dual U) u) (u ⁻¹' D) ≤ copies (dual U) u := by
  obtain ⟨j,hj,inD⟩ := Set.not_disjoint_iff.mp hit
  obtain ⟨y,hy,sub,ne⟩ := red.cycle hj
  let v := D.indicator y
  have isolated (i) (nz : v i ≠ 0) : i = j :=
    one ⟨sub (show y i ≠ 0 from fun z ↦ nz (by simp [v,Set.indicator,z])),
      Set.support_indicator_subset nz⟩ ⟨hj,inD⟩
  let V := keep (dual U) D
  let W := center (dual U) Dᶜ
  let Z := (copies (dual U) u).comap (read F u)
  have incl : W ≤ V ⊓ Z := by
    intro z hz
    exact ⟨keep_self hz.1 (Pair.mem_onSet.mp hz).2,⟨z,hz.1,rfl⟩⟩
  have outside : v ∈ V ⊓ Z := by
    refine ⟨mask_mem _ hy,Submodule.mem_comap.mpr ?_⟩
    have zero : read F u v = 0 := by
      funext i
      by_contra nz
      have avoid : u i ∈ Kᶜ := pos ▸ (show u i ∈ Set.range u from ⟨i,rfl⟩)
      exact avoid ((isolated _ nz).symm ▸ hj)
    rw [zero]
    exact Submodule.zero_mem _
  have out : v ∉ W := by
    intro hv
    obtain ⟨x,hx,nonzero⟩ := live _ hj
    have zero := mem_dual.mp hv.1 x hx
    rw [dotProduct,sum_eq_single j] at zero
    · exact (mul_ne_zero nonzero (show v j ≠ 0 by rwa [show v j = y j from
        Set.indicator_of_mem inD y])) zero
    · intro i _ diff
      exact mul_eq_zero_of_right _ (by_contra fun nz ↦ diff (isolated i nz))
    simp
  have strict : finrank F W < finrank F ↥(V ⊓ Z) := by
    by_contra! le
    exact out ((Submodule.eq_of_le_of_finrank_le incl le).ge outside)
  have dim : finrank F V ≤ 1 + finrank F W := by
    unfold V W
    rw [center_dim,keep_dim,← cutOrder_add_finrank_sectionSpace,cutOrder_dual]
    exact Nat.add_le_add_right small _
  have total : V ⊓ Z = V :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (show finrank F V ≤ finrank F ↥(V ⊓ Z) by omega)
  rw [copy_mask]
  rintro _ ⟨x,hx,rfl⟩
  exact (total.ge hx).2

theorem build_frame [Fintype E] (inj : Injective u) (pos : Set.range u = Kᶜ)
    (red : Redundant U K) (live : ∀ j ∈ K, Live U j)
    (ker : LinearMap.ker g = copies (center (dual U) K) u) :
    Frame (copies (dual U) u) g U u K := by
  refine ⟨inj,pos,red,?_,rank_formula inj pos ker,fun _ ↦ frame_pass pos red live⟩
  rw [ker]
  exact Submodule.map_mono inf_le_left

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
