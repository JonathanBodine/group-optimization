import GeneralDeltaChallenges.Scenery

/-! # Constructing a scene from a displayed graph -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations Function
open scoped Classical

theorem fromDisplayOf (totalSpec : TotalSpec) : FromDisplay := by
  rintro E V J inst U i a b P inj ⟨r,K,space,edges,hidden,off⟩
  let extra : Bits V →ₗ[ZMod 2] Bits E := {
    toFun x e := if e ∈ Set.range i then 0 else r x e
    map_add' x y := by
      funext e
      by_cases h : e ∈ Set.range i <;> simp [h, -Set.mem_range]
    map_smul' c x := by
      funext e
      by_cases h : e ∈ Set.range i <;> simp [h, -Set.mem_range] }
  let d : E → V := fun _ ↦ Classical.choice inst
  let G : Scene E V := {
    a := extend i a d
    b := extend i b d
    graph := Set.range i
    rim := P
    extra := extra
    hidden := K
    quiet := fun x e h ↦ by simp [extra,h, -Set.mem_range]
    privateZero := by
      rintro z hz _ ⟨j,rfl⟩
      exact congrFun (hidden z hz) j
    outside := by
      intro x c hx
      funext e
      by_cases h : e ∈ Set.range i
      · simp [extra,h, -Set.mem_range]
      · simp [extra,off x c hx e h] }
  have read (x : Bits V) (z : Bits E) (hz : z ∈ K) :
      wave G G.graph x z = r x + z := by
    funext e
    by_cases h : e ∈ Set.range i
    · obtain ⟨j,rfl⟩ := h
      have val : r x (i j) = x (a j) + x (b j) := congrFun (edges x) j
      have zero : z (i j) = 0 := congrFun (hidden z hz) j
      simp [wave,G,inj.extend_apply,val,zero]
    · simp [wave,G,h,extra, -Set.mem_range]
  refine ⟨G,?_,funext (inj.extend_apply a d),funext (inj.extend_apply b d),rfl,rfl⟩
  ext u
  rw [totalSpec,space,Submodule.mem_sup]
  constructor
  · rintro ⟨x,z,hz,rfl⟩
    exact ⟨r x,⟨x,rfl⟩,z,hz,(read x z hz).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,z,hz,rfl⟩
    exact ⟨x,z,hz,read x z hz⟩

end GroupOptimization.GeneralDeltaIP.Scenery
