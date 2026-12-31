import GeneralDeltaChallenges.QuotientPieces
import GeneralDeltaIP.Binary.CutOrder

/-! # Inheritance of cut order when private sections are unchanged -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Block Focus Replication
open scoped Classical

/-- A word supported on a single fiber is already private. -/
private theorem private_word {E C : Type} (U : Space E) (t : E → C) (c : C)
    (x : Bits E) (hx : x ∈ U) (zero : restrictCoords (ZMod 2) (fiber t c)ᶜ x = 0) :
    x ∈ pieces U t := by
  have off (i : E) (ne : t i ≠ c) : x i = 0 := congrFun zero ⟨i,ne⟩
  intro A
  by_cases h : c ∈ A
  · suffices (t ⁻¹' A).indicator x = x by rwa [this]
    funext i
    by_cases hi : t i = c
    · exact Set.indicator_of_mem (show i ∈ t ⁻¹' A by simp [hi,h]) x
    simp [Set.indicator,off i hi]
  suffices (t ⁻¹' A).indicator x = 0 by rw [this]; exact U.zero_mem
  funext i
  by_cases hi : t i = c
  · exact Set.indicator_of_notMem (show i ∉ t ⁻¹' A from fun m ↦ h (hi ▸ m)) x
  simp [Set.indicator,off i hi]

/-- Restricting the parent block to the child maps both the projection
and its supported section onto the corresponding spaces on the child. -/
theorem inherited : Inherited := by
  intro E C I _ U t p ref same e
  let S := fiber p (p e)
  let T := fiber t (t e)
  have sub : S ⊆ T := fun i hi ↦ ref i e hi
  let f := read (ZMod 2) (Set.inclusion sub)
  have proj : (project U T).map f = project U S := by
    rw [project,project,← Submodule.map_comp]
    rfl
  have sec : (sectionSpace U T).map f = sectionSpace U S := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hz
      have priv : x ∈ pieces U p := same.ge (private_word U t (t e) x hx zero)
      refine mem_sectionSpace.mpr ⟨S.indicator x,priv {p e},?_,?_⟩
      · exact funext fun i ↦ Set.indicator_of_notMem i.property x
      exact funext fun i ↦ Set.indicator_of_mem i.property x
    intro hy
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    refine ⟨_,mem_sectionSpace.mpr ⟨x,hx,?_,rfl⟩,rfl⟩
    exact funext fun i ↦ congrFun zero ⟨i,fun h ↦ i.property (sub h)⟩
  have bound := distance_map_le (sectionSpace U T) (project U T) f
  rw [sec,proj,← cutOrder_eq_distance,← cutOrder_eq_distance] at bound
  exact bound

end GroupOptimization.GeneralDeltaIP.QuotientDevice
