import GeneralDeltaChallenges.BrickCycles
import GeneralDeltaIP.MarkDualPanel.Results

/-! # Brick cycles under coordinate projection and series extension -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Relations Replication Block Function

theorem lift : Lift := by
  intro E I J C _ _ U b c f inj h
  have empty : center U ∅ = U := by
    ext x
    simp [Wing.mem_center_iff]
  have duality := Mark.PanelDuality.dual_copies (V := U) (H := ∅) inj (by simp)
  rw [empty,Set.empty_union] at duality
  constructor
  · intro j
    have mem := h.sum j
    rw [duality] at mem
    obtain ⟨z,hz,eq⟩ := mem
    obtain ⟨live,off⟩ := Wing.mem_center_iff.mp hz
    suffices z = (f '' b j).indicator (1 : Bits E) by rwa [← this]
    funext e
    by_cases hit : e ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hit
      have same : f i ∈ f '' b j ↔ i ∈ b j := inj.mem_set_image
      refine (congrFun eq i).trans ?_
      by_cases hi : i ∈ b j
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem (same.mpr hi)]
        rfl
      rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem (mt same.mp hi)]
    rw [off e hit,Set.indicator_of_notMem (fun he ↦ hit (Set.image_subset_range _ _ he))]
  · intro i j ne same
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact Set.disjoint_left.mp (h.apart i j ne same) hu (inj eq ▸ hv)
  intro j z hz sub
  have mem : read (ZMod 2) f z ∈ dual (copies U f) := by
    rw [duality]
    refine ⟨z,Wing.mem_center_iff.mpr ⟨hz,?_⟩,rfl⟩
    intro e he
    by_contra nz
    obtain ⟨_,_,i,_,eq⟩ := sub (show e ∈ support z from nz)
    exact he ⟨i,eq⟩
  have small : support (read (ZMod 2) f z) ⊆ zone b c (c j) := by
    intro i hi
    obtain ⟨l,hl,v,hv,eq⟩ := sub (show f i ∈ support z from hi)
    exact ⟨l,hl,inj eq ▸ hv⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact h.flat j _ mem small u hu v hv

theorem series : Series := by
  intro E I J C _ _ U W b c f onto eq h
  constructor
  · intro j
    rw [eq]
    refine ⟨_,h.sum j,?_⟩
    funext e
    by_cases he : f e ∈ b j <;> simp [Set.indicator,he]
  · intro i j ne same
    exact (h.apart i j ne same).preimage f
  intro j z hz sub e he d hd
  rw [eq] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  have small : support x ⊆ zone b c (c j) := by
    intro i hi
    obtain ⟨u,rfl⟩ := onto i
    obtain ⟨l,hl,hu⟩ := sub (show u ∈ support (read (ZMod 2) f x) from hi)
    exact ⟨l,hl,hu⟩
  exact h.flat j _ hx small (f e) he (f d) hd

end GroupOptimization.GeneralDeltaIP.Brick
