import GeneralDeltaChallenges.CliquePlane
import GeneralDeltaIP.Binary.Metric
import GeneralDeltaIP.GroupFresh.Basic

/-! # Reading a nonzero linear form by a coordinate of a private plane -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Section

open Module Binary Function Relations Block
open scoped Classical

variable {E M : Type} {X : Space E} {D : Set E} {w : Bits E}

theorem mem {x : Bits E} :
    x ∈ center X Dᶜ ↔ x ∈ X ∧ support x ⊆ D := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_,fun h ↦ ?_⟩
  · exact by_contra fun hn ↦ hi (congrFun h ⟨i,hn⟩)
  · exact funext fun i ↦ show x i = 0 from by_contra fun hn ↦ i.property (h hn)

variable [Fintype E]

/-- On a space of dimension at most one, there is a single word whose
support contains all the other supports. -/
theorem largest (K : Space E) (low : finrank (ZMod 2) K ≤ 1) :
    ∃ v ∈ K, ∀ y ∈ K, support y ⊆ support v := by
  by_cases bot : K = ⊥
  · subst K
    refine ⟨0,Submodule.zero_mem _,fun y hy ↦ ?_⟩
    rw [Submodule.mem_bot] at hy
    rw [hy]
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have eq : Submodule.span (ZMod 2) {v} = K :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      (low.trans_eq (finrank_span_singleton nz).symm)
  refine ⟨v,hv,?_⟩
  intro y hy
  rw [← eq,Submodule.mem_span_singleton] at hy
  obtain ⟨a,rfl⟩ := hy
  intro i hi
  exact fun zero ↦ hi (by simp [zero])

theorem slot (small : finrank (ZMod 2) (center X Dᶜ) ≤ 2)
    (minimal : ∀ x ∈ center X Dᶜ, x ≠ 0 → Pair.Elementary X x)
    (g : Bits E →ₗ[ZMod 2] ZMod 2) (live : ∃ x ∈ center X Dᶜ, g x ≠ 0) :
    ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = g x := by
  let Y := center X Dᶜ
  let K := Y ⊓ LinearMap.ker g
  obtain ⟨u,hu,nu⟩ := live
  have low : finrank (ZMod 2) K ≤ 1 := by
    by_contra! large
    have eq : K = Y := Submodule.eq_of_le_of_finrank_le inf_le_left
      (small.trans large)
    exact nu (LinearMap.mem_ker.mp (show u ∈ K from eq.symm ▸ hu).2)
  obtain ⟨v,hv,big⟩ := largest K low
  have diff : ¬ support u ⊆ support v := by
    intro le
    have un : u ≠ 0 := fun eq ↦ nu (eq ▸ map_zero g)
    have vn : v ≠ 0 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp un
      exact fun eq ↦ le (show i ∈ support u from hi) (congrFun eq i)
    have eq := bits_equal (Set.Subset.antisymm le
      ((minimal v hv.1 vn).2.2 u hu.1 un le))
    exact nu (eq.symm ▸ LinearMap.mem_ker.mp hv.2)
  obtain ⟨e,he,off⟩ := Set.not_subset.mp diff
  have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have ue : u e = 1 := one _ he
  refine ⟨e,(mem.mp hu).2 he,?_⟩
  intro x hx
  have ker : x - g x • u ∈ K :=
    ⟨Y.sub_mem hx (Y.smul_mem _ hu),LinearMap.mem_ker.mpr (by simp [one _ nu])⟩
  have zero : (x - g x • u) e = 0 := by_contra fun ne ↦ off (big _ ker ne)
  simpa [ue,sub_eq_zero] using zero

theorem section_of_rank {f : Bits E →ₗ[ZMod 2] Bits M}
    (kept : w ∈ center X Dᶜ)
    (minimal : ∀ x ∈ center X Dᶜ, x ≠ 0 → Pair.Elementary X x)
    (small : finrank (ZMod 2) (center X Dᶜ) ≤ 2)
    (lower : finrank (ZMod 2) (center X Dᶜ) ≤ finrank (ZMod 2) ((center X Dᶜ).map f))
    (full : finrank (ZMod 2) (X.map f) ≤ finrank (ZMod 2) ((center X Dᶜ).map f)) :
    PublicSection X f w D := by
  let Y := center X Dᶜ
  have eq := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (show Y ≤ X from inf_le_left) (f := f)) full
  refine ⟨kept,eq,?_,?_⟩
  · intro x hx zero
    have rank := finrank_map_add_finrank_inf_ker Y f
    have bot : Y ⊓ LinearMap.ker f = ⊥ :=
      Submodule.finrank_eq_zero.mp (by dsimp [Y] at *; omega)
    have h : x ∈ Y ⊓ LinearMap.ker f := ⟨hx,LinearMap.mem_ker.mpr zero⟩
    rwa [bot,Submodule.mem_bot] at h
  · rintro i ⟨y,hy,nz⟩
    rw [← eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact slot small minimal ((LinearMap.proj i).comp f) ⟨x,hx,nz⟩

end GroupOptimization.GeneralDeltaIP.Clique.Section
