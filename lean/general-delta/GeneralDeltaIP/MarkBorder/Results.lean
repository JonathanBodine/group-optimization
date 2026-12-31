import GeneralDeltaChallenges.MarkNetwork
import GeneralDeltaIP.Binary.CutOrder

/-! # Bounding the cut order by differences of boundary potentials

Subtracting the common boundary potential allows the potential on a
shore to be extended by zero. Thus the projection modulo the section
needs at most one difference per boundary vertex other than a reference.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Binary Module
open scoped Classical

namespace RankBoundary

variable {ι V : Type} (G : Ends ι V) (S : Set ι)

theorem supported (v : V → ZMod 2) (c : ZMod 2) (constant : ∀ a ∈ border G S, v a = c) :
    restrictCoords (ZMod 2) S (G.diff v) ∈ sectionSpace (tension G) S := by
  let w := (touches G S).indicator (fun a ↦ v a - c)
  have onS (i : ι) (hi : i ∈ S) (a : V) (ha : Incident G i a) : w a = v a - c :=
    Set.indicator_of_mem (show a ∈ touches G S from ⟨i,hi,ha⟩) _
  have offS (i : ι) (hi : i ∈ Sᶜ) (a : V) (ha : Incident G i a) : w a = 0 := by
    by_cases mem : a ∈ touches G S
    · rw [show w a = v a - c from Set.indicator_of_mem mem _,constant a ⟨mem,i,hi,ha⟩,sub_self]
    exact Set.indicator_of_notMem mem _
  refine mem_sectionSpace.mpr ⟨G.diff w,⟨w,rfl⟩,?_,?_⟩
  · funext i
    change w (G.head i) - w (G.tail i) = 0
    rw [offS i i.property _ (.inr rfl),offS i i.property _ (.inl rfl),sub_self]
  funext i
  change w (G.head i) - w (G.tail i) = v (G.head i) - v (G.tail i)
  rw [onS i i.property _ (.inr rfl),onS i i.property _ (.inl rfl),sub_sub_sub_cancel_right]

theorem bound [Fintype ι] [Fintype V] {κ : Type} [Fintype κ]
    (m : (V → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (constant : ∀ v, m v = 0 → ∃ c, ∀ a ∈ border G S, v a = c) :
    cutOrder (tension G) S ≤ Fintype.card κ := by
  let f := (restrictCoords (ZMod 2) S).comp G.diff
  have image : LinearMap.range f = project (tension G) S := by
    rw [project,tension,LinearMap.range_comp]
  have sub : (LinearMap.ker m).map f ≤ sectionSpace (tension G) S := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨c,hc⟩ := constant v (LinearMap.mem_ker.mp hv)
    exact supported G S v c hc
  have rank := f.finrank_range_add_finrank_ker
  rw [image] at rank
  have le : finrank (ZMod 2) (LinearMap.range m) ≤ Fintype.card κ := by
    simpa only [finrank_pi] using (LinearMap.range m).finrank_le
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_mono (inf_le_right : LinearMap.ker m ⊓ LinearMap.ker f ≤ _)
  have := finrank_map_add_finrank_inf_ker (LinearMap.ker m) f
  have := m.finrank_range_add_finrank_ker
  have := cutOrder_add_finrank_sectionSpace (tension G) S
  omega

end RankBoundary

theorem boundaryRank : BoundaryRank := by
  intro ι V _ _ G S
  by_cases nonempty : (border G S).Nonempty
  · obtain ⟨u,hu⟩ := nonempty
    let D := border G S \ {u}
    let m : (V → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
      { toFun := fun v a ↦ v a - v u
        map_add' := by intro x y; ext; simp; abel
        map_smul' := by intro a v; ext; simp [mul_sub] }
    have size : Fintype.card D = width G S - 1 := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_of_mem hu]
      rfl
    rw [← size]
    refine RankBoundary.bound G S m fun v hv ↦ ⟨v u,fun a ha ↦ ?_⟩
    by_cases same : a = u
    · rw [same]
    exact sub_eq_zero.mp (congrFun hv ⟨a,ha,same⟩)
  refine (RankBoundary.bound G S (κ := Fin 0) 0 ?_).trans (by simp)
  exact fun _ _ ↦ ⟨0,fun a ha ↦ (nonempty ⟨a,ha⟩).elim⟩

end GroupOptimization.GeneralDeltaIP.Mark
