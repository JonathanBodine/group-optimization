import GeneralDeltaChallenges.MarkLink
import GeneralDeltaIP.TangleClosure.Cut
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Exterior cuts after a partial contraction

For a cut in the untouched shore, submodularity bounds each shore's
rank loss by the corresponding loss at the boundary. The change of
total rank is common to all these cuts. Preserving the boundary order
therefore suffices to preserve the exterior orders.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Module Block Binary
open scoped Classical

namespace Outside

variable {ι : Type} (B : Submodule (ZMod 2) (ι → ZMod 2))

theorem nested (D S : Set ι) :
    rk (project B D) (Subtype.val ⁻¹' S) = rk B (D ∩ S) := by
  let f : ↥((Subtype.val : D → ι) ⁻¹' S) ≃ ↥(D ∩ S) :=
    { toFun := fun i ↦ ⟨i.val.val,i.val.property,i.property⟩
      invFun := fun i ↦ ⟨⟨i.val,i.property.1⟩,i.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rk,rk,← finrank_copies_equiv f (project B (D ∩ S)),project,project,
    Replication.copies,project,← Submodule.map_comp,← Submodule.map_comp]
  rfl

variable [Fintype ι]

theorem pin_rank (H S : Set ι) : rk (center B H) S + rk B H = rk B (S ∪ H) := by
  have kernel : center B H ⊓ LinearMap.ker (restrictCoords (ZMod 2) S) =
      center B (S ∪ H) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hh⟩,hs⟩
      refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
      funext i
      rcases i.property with hi | hi
      · exact congrFun (LinearMap.mem_ker.mp hs) ⟨i,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hh) ⟨i,hi⟩
    rintro ⟨hx,hz⟩
    have zero := LinearMap.mem_ker.mp hz
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inr i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i,.inl i.property⟩)⟩
  have rank (D : Set ι) : rk B D + finrank (ZMod 2) (center B D) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have h := finrank_map_add_finrank_inf_ker (center B H) (restrictCoords (ZMod 2) S)
  rw [kernel] at h
  change rk (center B H) S + _ = _ at h
  have := rank H
  have := rank (S ∪ H)
  omega

/-- Express the order on retained labels D using ranks on the original ground. -/
theorem minor_order (H D S : Set ι) :
    cutOrder (project (center B H) D) (Subtype.val ⁻¹' S) + rk B H + rk B (D ∪ H) =
      rk B (D ∩ S ∪ H) + rk B (D ∩ Sᶜ ∪ H) := by
  have eq := cutOrder_add_finrank (project (center B H) D) (Subtype.val ⁻¹' S)
  change _ + rk (center B H) D = rk (project (center B H) D) (Subtype.val ⁻¹' S) +
    rk (project (center B H) D) (Subtype.val ⁻¹' S)ᶜ at eq
  rw [← Set.preimage_compl,nested,nested] at eq
  rw [← pin_rank,← pin_rank,← pin_rank]
  omega

end Outside

theorem exteriorOrder : ExteriorOrder := by
  intro ι _ B X Q H S hq hh hold hs
  let D := Q ∪ Xᶜ
  have ds : D ∩ S = S := Set.inter_eq_right.mpr fun _ hi ↦ .inr (hs hi)
  have union : (S ∪ H) ∪ Xᶜ = Xᶜ ∪ H := by
    rw [Set.union_right_comm,Set.union_eq_self_of_subset_left hs]
  have inter : (S ∪ H) ∩ Xᶜ = S := by
    ext i
    have a := @hs i
    have b := @hh i
    simp only [Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b ⊢
    tauto
  have union' : (D ∩ Sᶜ ∪ H) ∪ X = Sᶜ := by
    ext i
    have a := @hs i
    have b := @hh i
    simp only [D,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b ⊢
    tauto
  have inter' : (D ∩ Sᶜ ∪ H) ∩ X = Q ∪ H := by
    ext i
    have a := @hs i
    have b := @hh i
    have c := @hq i
    simp only [D,Set.mem_compl_iff,Set.mem_sdiff,Set.mem_union,Set.mem_inter_iff] at a b c ⊢
    tauto
  have left := finrank_project_submodular B (S ∪ H) Xᶜ
  have right := finrank_project_submodular B (D ∩ Sᶜ ∪ H) X
  rw [union,inter] at left
  rw [union',inter'] at right
  have cut := Outside.minor_order B H D S
  rw [ds] at cut
  have := cutOrder_add_finrank B S
  have := cutOrder_add_finrank B X
  unfold Holds at hold
  unfold rk at hold cut
  dsimp only [D] at cut right
  omega

end GroupOptimization.GeneralDeltaIP.Mark
