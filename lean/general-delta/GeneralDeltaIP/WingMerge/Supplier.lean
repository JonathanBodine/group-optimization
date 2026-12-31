import GeneralDeltaChallenges.WingPartition
import GeneralDeltaIP.BlockMerge.Results

/-! # Replacing a lost supplier in a merged wing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

theorem exterior_word (he : project V Xᶜ = project U Xᶜ) {x : ι → ZMod 2} (hx : x ∈ V) :
    ∃ y ∈ U, ∀ i ∈ Xᶜ, y i = x i := by
  have hm : restrictCoords (ZMod 2) Xᶜ x ∈ project U Xᶜ :=
    he ▸ mem_project.mpr ⟨x,hx,rfl⟩
  obtain ⟨y,hy,ha⟩ := mem_project.mp hm
  exact ⟨y,hy,fun i hi ↦ congrFun ha ⟨i,hi⟩⟩

/-- An old internal representative stays internal because the exterior
projection does not change. -/
theorem sums_external (hd : D ⊆ Xᶜ) (he : project V Xᶜ = project U Xᶜ)
    (hs : Sums U D D) : Sums V D D := by
  rintro i hi j hj ⟨x,hx,hn⟩
  obtain ⟨y,hy,he'⟩ := exterior_word he hx
  obtain ⟨k,hk,h⟩ := hs i hi j hj ⟨y,hy,by rwa [he' i (hd hi),he' j (hd hj)]⟩
  refine ⟨k,hk,?_⟩
  intro z hz
  obtain ⟨t,ht,ht'⟩ := exterior_word he hz
  rw [← ht' k (hd hk),← ht' i (hd hi),← ht' j (hd hj)]
  exact h t ht

/-- A supplier lost inside X is now a form on X. A large wing
represents it afresh. In the triple case the old private word prevents
any loss in the first place. -/
theorem sums_replace (hd : D ⊆ Xᶜ) (he : project V Xᶜ = project U Xᶜ)
    (hkeep : ∀ x ∈ V, (∀ i ∈ X, x i = 0) → x ∈ U)
    (hnew : Shows V X X ∨ X.indicator (1 : ι → ZMod 2) ∈ U)
    (hs : Sums U D Set.univ) : Sums V D Set.univ := by
  rintro i hi j hj ⟨x,hx,hn⟩
  obtain ⟨y,hy,he'⟩ := exterior_word he hx
  obtain ⟨k,_,h⟩ := hs i hi j hj ⟨y,hy,by rwa [he' i (hd hi),he' j (hd hj)]⟩
  by_cases hk : k ∈ X
  · rcases hnew with showX | triple
    · let g : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2) := (LinearMap.proj i : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2)) + LinearMap.proj j
      have hg : Reads V X g := fun z hz hz' ↦
        (h z (hkeep z hz hz')).symm.trans (hz' k hk)
      have hn' : g x ≠ 0 := (by decide :
        ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0) _ _ hn
      obtain ⟨l,_,hl⟩ := showX g hg ⟨x,hx,hn'⟩
      exact ⟨l,Set.mem_univ _,hl⟩
    have he'' := h _ triple
    rw [Set.indicator_of_mem hk,Set.indicator_of_notMem (hd hi),
      Set.indicator_of_notMem (hd hj),zero_add,Pi.one_apply] at he''
    exact (one_ne_zero he'').elim
  refine ⟨k,Set.mem_univ _,?_⟩
  intro z hz
  obtain ⟨t,ht,ht'⟩ := exterior_word he hz
  rw [← ht' k hk,← ht' i (hd hi),← ht' j (hd hj)]
  exact h t ht

theorem merge_member (hs : ∀ i ∈ X, i ∉ I) :
    center U (mergePins I X K) ≤ center U I := by
  intro x hx
  refine ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
  exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inr ⟨i.property,fun h ↦ hs _ h i.property⟩⟩

theorem merge_keeps (x : ι → ZMod 2) (hx : x ∈ center U (mergePins I X K))
    (hz : ∀ i ∈ X, x i = 0) : x ∈ center U I := by
  refine ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
  by_cases h : i.val ∈ X
  · exact hz i h
  exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Or.inr ⟨i.property,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Wing
