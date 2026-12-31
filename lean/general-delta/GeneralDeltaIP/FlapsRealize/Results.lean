import GeneralDeltaChallenges.FlapsScene
import GeneralDeltaIP.Scenery.Results

/-! # Extending the old exterior readings by zero on replacement edges -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations Scenery
open scoped Classical

theorem realize : Realize := by
  intro E V M G S l r
  let pad : Bits E →ₗ[ZMod 2] Bits (Out S M) := {
    toFun := fun z ↦ Sum.elim 0 (z ∘ Subtype.val)
    map_add' := by
      intro x y
      funext i
      cases i <;> simp
    map_smul' := by
      intro a x
      funext i
      cases i <;> simp }
  let H : Set (Out S M) := Set.range Sum.inl ∪ Sum.inr '' (Subtype.val ⁻¹' G.graph)
  have vanishes (z : Bits E) (hz : ∀ e ∈ G.graph, z e = 0) :
      ∀ e ∈ H, pad z e = 0 := by
    rintro _ (⟨e,rfl⟩|⟨e,he,rfl⟩)
    · rfl
    exact hz _ he
  let F : Scene (Out S M) V := {
    a := Sum.elim l (G.a ∘ Subtype.val)
    b := Sum.elim r (G.b ∘ Subtype.val)
    graph := H
    rim := G.rim
    extra := pad.comp G.extra
    hidden := G.hidden.map pad
    quiet := fun x ↦ vanishes _ (G.quiet x)
    privateZero := by
      rintro _ ⟨z,hz,rfl⟩
      exact vanishes _ (G.privateZero z hz)
    outside := by
      intro x c hx
      rw [LinearMap.comp_apply,G.outside x c hx,map_zero] }
  have read (x : Bits V) (z : Bits E) :
      wave F F.graph x (pad z) = rewritten G S l r x z := by
    funext i
    cases i with
    | inl e =>
      have he : Sum.inl e ∈ F.graph := .inl (Set.mem_range_self _)
      rw [wave,ite_eq_left he]
      rfl
    | inr e =>
      have he : Sum.inr e ∈ F.graph ↔ e.val ∈ G.graph := by
        simp [F,H]
      simp only [wave,he,rewritten,Sum.elim_inr,Function.comp_apply]
      rfl
  refine ⟨F,rfl,rfl,rfl,rfl,?_⟩
  intro y
  rw [totalSpec]
  constructor
  · rintro ⟨x,_,⟨z,hz,rfl⟩,eq⟩
    exact ⟨x,z,hz,(read x z).symm.trans eq⟩
  rintro ⟨x,z,hz,rfl⟩
  exact ⟨x,pad z,⟨z,hz,rfl⟩,read x z⟩

end GroupOptimization.GeneralDeltaIP.Flaps
