import GeneralDeltaChallenges.WallGraphSpans
import GeneralDeltaIP.TrackMobile.Results

/-! # Routing a prescribed partition of separated wall vertices -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks Relations

theorem channel : Channel := by
  intro M V I J _ _ a b X h W n x f small size clear
  have inj : Function.Injective x := by
    intro i j eq
    apply clear.2
    simp only [Function.comp_apply,eq,within,close]
    omega
  have deep : ∀ v ∈ Set.range x, inside (owner W.d v) (margin n) := by
    rintro _ ⟨i,rfl⟩
    exact clear.1 i
  have apart : Switch.Apart (owner W.d) (far (margin n)) (Set.range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ near
    exact congrArg x (clear.2 i j near)
  obtain ⟨_,choose⟩ := wallMobile h n W.d _ size deep apart small x f inj Set.Subset.rfl
  obtain ⟨t,star,_,read⟩ := choose (fun _ ↦ true)
  refine ⟨fun j ↦ W.nodes '' (t ⁻¹' {some j}),?_,?_,fun i ↦ ⟨_,read i,rfl⟩⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,same⟩
    obtain rfl := W.vertices same
    exact ne (Option.some.inj ((show t v = some i from hu).symm.trans hv))
  intro j
  refine ⟨Set.image_subset_range _ _,?_⟩
  rintro w eq _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  refine star.2.1 (some j) (w ∘ W.nodes) ?_ u hu v hv
  intro e he hf
  exact eq _ ⟨_,he,rfl⟩ _ ⟨_,hf,rfl⟩ ⟨_,W.sub e,W.reads e⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
