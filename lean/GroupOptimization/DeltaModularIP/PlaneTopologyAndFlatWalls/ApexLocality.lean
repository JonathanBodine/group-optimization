import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexLocalityHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickIncidencesHelpers
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

private theorem apexLocality_aux_owner {V E : Type} {G : PlaneWall.Graph V E}
    (H : Wall G) {e : E} (he : e ∈ H.edges) {v : V} (hv : v ∈ Set.range (G e)) :
    ∃ u ∈ H.location e, v ∈ H.owns u := by
  obtain ⟨l,hl,hp⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨i,hi,rfl⟩ := brickIncidences_aux_step H hp hv
  rcases hi.eq_or_lt with rfl | hs
  · exact ⟨l.2, ⟨l,hl,hp,by simp⟩, hl.2.1, .inl (H.finish _ hp.1)⟩
  refine ⟨l.1, ⟨l,hl,hp,by simp⟩, hl.1, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact .inl (H.start _ hp.1)
  exact .inr ⟨l,hp.1,rfl,i,h,hs,rfl⟩

/-- Theorem 8.14, Step 3 (L), Locality. Under the standing assumptions of
Steps 1–3 each subedge reads its two ends and each retained part has its
charges and potential readings confined to the owners in its location. -/
theorem apexLocality {p b α : ℕ} (A : Central p b α) :
    ∀ e : A.R, let owned := ⋃ u ∈ A.loc e, A.Hc.owns u
               (e.val ∈ A.Hc.edges → Set.range (A.G e.val) ⊆ owned ∧
                 ∀ a, gradient A.G a e.val = a (A.G e.val true) - a (A.G e.val false)) ∧
               ∀ Q ∈ A.retained, e.val ∈ Q →
                 (∀ z ∈ A.T, support z ⊆ Q → support (A.charge z) ⊆ owned) ∧
                 ∃ φ : (A.Vtx → ZMod 2) →ₗ[ZMod 2] (A.E → ZMod 2),
                   (∀ a, ∀ z ∈ A.T, support z ⊆ Q → φ a ⬝ᵥ z = a ⬝ᵥ A.charge z) ∧
                   ∀ a a', Set.EqOn a a' owned → Set.EqOn (φ a) (φ a') Q := by
  intro e owned
  constructor
  · intro he
    refine ⟨fun v hv ↦ ?_,fun _ ↦ rfl⟩
    obtain ⟨u,hu,hv⟩ := apexLocality_aux_owner A.Hc he hv
    exact Set.mem_iUnion₂.mpr ⟨u,.inl hu,hv⟩
  intro Q hQ he
  have hs : ∀ z ∈ A.T, support z ⊆ Q → support (A.charge z) ⊆ owned := by
    intro z hz hq v hv
    have hne : v ∈ ({A.H.vertex A.o}ᶜ : Set A.Vtx) := by
      by_contra h
      exact hv (Set.indicator_of_notMem h _)
    have read : v ∈ readsPart A.T A.P Q \ {A.H.vertex A.o} :=
      ⟨⟨z,hz,hq,fun h ↦ hv ((Set.indicator_of_mem hne _).trans h)⟩,hne⟩
    obtain ⟨w,hw,hw'⟩ := hQ.2
    have ho : ∃ u, v ∈ A.Hc.owns u := by
      rcases A.retainedReads Q hQ.1 w hw hw' read with ⟨u,hu,rfl⟩ | h
      · exact ⟨u,hu,.inl rfl⟩
      obtain ⟨f,hf,hv⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨u,_,hu⟩ := apexLocality_aux_owner A.Hc hf hv
      exact ⟨u,hu⟩
    obtain ⟨u,hu⟩ := ho
    have h := apexLocality_aux_transfer A hu
    exact Set.mem_iUnion₂.mpr ⟨u,.inr ⟨hu.1,Q,hQ,he,h.1,v,h,read⟩,hu⟩
  obtain ⟨f,hf⟩ := apexLocality_aux_transpose A.P
  let keep := Shared.Relations.Splitting.restrict (I := A.Vtx)
  refine ⟨hs,f.comp ((keep {A.H.vertex A.o}ᶜ).comp (keep owned)),?_,?_⟩
  · intro a z hz hq
    rw [LinearMap.comp_apply, LinearMap.comp_apply,hf]
    change ({A.H.vertex A.o}ᶜ : Set A.Vtx).indicator (owned.indicator a) ⬝ᵥ A.P z = _
    rw [Shared.Clique.Pasting.dot_cut,Shared.Clique.Pasting.dot_cut]
    exact congrArg (a ⬝ᵥ ·) (Shared.Relations.Splitting.keep (hs z hz hq))
  · intro a a' eq
    have same : keep owned a = keep owned a' := by
      funext i
      change owned.indicator a i = owned.indicator a' i
      by_cases hi : i ∈ owned
      · simp [hi,eq hi]
      · simp [hi]
    simp only [LinearMap.comp_apply,same]
    exact Set.eqOn_refl _ _

end GroupOptimization.DeltaModularIP
end
