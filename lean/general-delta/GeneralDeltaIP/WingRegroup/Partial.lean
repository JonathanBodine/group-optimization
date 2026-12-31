import GeneralDeltaChallenges.WingRebuild
import GeneralDeltaIP.BlockGood.Step
import GeneralDeltaIP.BlockDetach.Results

/-! # Restoring an order-one family that covers only the private slots

The ungrouped coordinates remain in the expansion throughout. We release
the slots of good groups, then read the complement of the bad groups.
Clearing slots in those bad groups does not change this reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Regroup

open Finset Binary Block
open scoped Classical

variable {ι C κ : Type} {W : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {J : Set ι}

private theorem split_slots {c : C} {T : Finset C} (hc : c ∉ T) :
    Disjoint (fiber p c) (region p T ∩ J) ∧
      region p (insert c T) ∩ J = (region p T ∩ J) ∪ (fiber p c ∩ J) := by
  constructor
  · refine Set.disjoint_left.mpr fun i hi h ↦ hc ?_
    exact (show p i = c from hi) ▸ (show p i ∈ T from h.1)
  ext i
  simp only [region,fiber,Set.mem_inter_iff,Set.mem_union,Set.mem_preimage,mem_coe,
    mem_insert,Set.mem_singleton_iff]
  tauto

private theorem clear (T : Finset C) (S : Set ι) (hs : S ⊆ (region p T)ᶜ)
    (pins : ∀ c ∈ T, Private W (fiber p c) J) :
    project W S = project (center W (region p T ∩ J)) S := by
  refine le_antisymm ?_ (project_mono inf_le_left S)
  induction T using Finset.induction_on with
  | empty =>
    rintro _ ⟨x,hx,rfl⟩
    exact mem_project.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr
      (funext fun i ↦ (notMem_empty _ i.property.1).elim)⟩,rfl⟩
  | @insert c T hc ih =>
    obtain ⟨dis,eq⟩ := split_slots (p := p) (J := J) hc
    rw [eq]
    have sub : S ⊆ (region p T)ᶜ := fun _ hi ht ↦ hs hi (mem_insert_of_mem ht)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_project.mp (ih sub (fun d hd ↦ pins d (mem_insert_of_mem hd)) hx)
    obtain ⟨z,hz,out,_⟩ := GoodExpansion.prepare (pins c (mem_insert_self ..)) dis hy
    exact mem_project.mpr ⟨z,hz,funext fun i ↦
      out i fun h ↦ hs i.property (mem_insert.mpr (.inl h))⟩

variable [Fintype ι]

private theorem release (T G : Finset C) (dis : Disjoint G T)
    (good : ∀ c ∈ G, Private W (fiber p c) J ∧ Good W (fiber p c)) :
    Expansion (center W (region p (G ∪ T) ∩ J)) (center W (region p T ∩ J)) := by
  induction G using Finset.induction_on with
  | empty => rw [empty_union]; exact .refl
  | @insert c G hc ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp dis
    obtain ⟨hpin,hgood⟩ := good c (mem_insert_self ..)
    have miss : c ∉ G ∪ T := fun h ↦ (mem_union.mp h).elim hc hn
    obtain ⟨sep,eq⟩ := split_slots (p := p) (J := J) miss
    rw [insert_union,eq]
    exact (GoodExpansion.step hpin sep hgood .refl).trans
      (ih hd (fun d hd ↦ good d (mem_insert_of_mem hd)))

/-- Coordinates outside the selected family need no order or regularity
assumptions as long as they have no slots. -/
theorem restore [Fintype C] [Fintype κ] {A : Submodule (ZMod 2) (κ → ZMod 2)}
    (F : Finset C) (cover : J ⊆ region p F)
    (groups : ∀ c ∈ F, Private W (fiber p c) J ∧
      cutOrder W (fiber p c) ≤ 1 ∧ Flag.Small W (fiber p c))
    (prev : Expansion A (center W J)) :
    regularDistance W ≤ 2 * 2 ^ (Flag.nonregularity W + 1) + 4 * regularDistance A := by
  let T := F.filter fun c ↦ Bad W (fiber p c)
  have sub : T ⊆ F := filter_subset _ _
  obtain ⟨_,_,V,_,_,_,cost,bound⟩ := detach W p T fun c hc ↦
    ⟨(mem_filter.mp hc).2,(groups c (sub hc)).2.2⟩
  have good : ∀ c ∈ F \ T, Private W (fiber p c) J ∧ Good W (fiber p c) := by
    intro c hc
    obtain ⟨hf,ht⟩ := mem_sdiff.mp hc
    obtain ⟨hp,ho,hs⟩ := groups c hf
    exact ⟨hp,ho,hs.1,fun h ↦ ht (mem_filter.mpr ⟨hf,h⟩)⟩
  have expand := release T (F \ T) sdiff_disjoint good
  rw [sdiff_union_of_subset sub,Set.inter_eq_right.mpr cover] at expand
  refine (regularDistance_triangle W V).trans (Nat.add_le_add cost (bound.trans ?_))
  rw [clear T _ Set.Subset.rfl (fun c hc ↦ (groups c (sub hc)).1)]
  exact ((prev.trans expand).read (Subtype.val : ↥(region p T)ᶜ → ι)).bound

end GroupOptimization.GeneralDeltaIP.Wing.Regroup
