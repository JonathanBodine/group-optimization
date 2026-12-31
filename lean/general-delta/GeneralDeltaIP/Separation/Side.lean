import GeneralDeltaChallenges.Separation
import GeneralDeltaIP.Panel.Basic
import GeneralDeltaIP.OddChart.Basic

/-!
# Linear readings of cleared words

The private coordinates separate the private summand. Either projection
is injective on the cleared words. Consequently the public readings
extend linearly to all words on either shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Separation

open Binary Replication Trace

variable {X Z E K : Type} [Field K] {n : ℕ}

/-- The linear trace on the image of the two independent summands. -/
theorem side_of_sum (S : Submodule K (X → K)) (T : Submodule K (E → K))
    (I : Fin n → X) (f : X → E) (H : Z → E)
    (hs : Set.InjOn (read K I) (↑S)) (ht : Set.InjOn (read K f) (↑T))
    (hz : ∀ z ∈ T, read K I (read K f z) = 0)
    (hh : Set.InjOn (read K H) (↑T)) (ho : T.map (read K H) = ⊤) :
    ∃ U : Side K X Z, U.privateSpace = S ∧
      ∀ z ∈ T, read K f z ∈ U.space ∧ U.trace (read K f z) = read K H z := by
  let F : S × T →ₗ[K] (X → K) := S.subtype.coprod ((read K f).comp T.subtype)
  have hF : LinearMap.ker F = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,z⟩ (he : x.val + read K f z.val = 0)
    have hX : x.val = 0 := by
      apply hs x.property S.zero_mem
      simpa [hz z.val z.property] using congrArg (read K I) he
    have hZ : z.val = 0 := by
      apply ht z.property T.zero_mem
      simpa [hX] using he
    exact Prod.ext (Subtype.ext hX) (Subtype.ext hZ)
  obtain ⟨G,hG⟩ := F.exists_leftInverse_of_injective hF
  let g := (read K H).comp (T.subtype.comp ((LinearMap.snd K S T).comp G))
  have hg (p : S × T) : g (F p) = read K H p.2.val := by
    change read K H (G (F p)).2.val = _
    rw [show G (F p) = p from DFunLike.congr_fun hG p]
  have htop : F.range.map g = ⊤ := by
    apply top_unique
    intro y hy
    obtain ⟨z,hz,hzy⟩ := show y ∈ T.map (read K H) by rwa [ho]
    exact ⟨_,⟨(0,⟨z,hz⟩),rfl⟩,(hg _).trans hzy⟩
  refine ⟨⟨F.range,g,htop⟩,?_,?_⟩
  · apply le_antisymm
    · intro v hv
      obtain ⟨⟨x,z⟩,rfl⟩ := hv.1
      have h : read K H z.val = 0 := (hg (x,z)).symm.trans hv.2
      have he : z.val = 0 := hh z.property T.zero_mem (by rwa [map_zero])
      change x.val + read K f z.val ∈ S
      simp [he]
    · intro v hv
      let p : S × T := (⟨v,hv⟩,0)
      have he : F p = v := by
        change v + read K f 0 = v
        simp
      exact ⟨⟨p,he⟩,LinearMap.mem_ker.mpr (show g v = 0 from
        he ▸ (hg p).trans (map_zero _))⟩
  · intro z hz
    let p : S × T := (0,⟨z,hz⟩)
    have he : F p = read K f z := zero_add _
    exact ⟨⟨p,he⟩,show g (read K f z) = _ from he ▸ hg p⟩

end GroupOptimization.GeneralDeltaIP.Separation
