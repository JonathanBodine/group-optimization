import GeneralDeltaChallenges.WingPorts
import GeneralDeltaIP.CellMinor.Factor
import GeneralDeltaIP.BlockClear.Pins

/-! # Localizing triangle readings and finding copies in the center

Factor the three readings through the block projection. Clearing the
private slots of this block preserves the readings by the boundary
kernel identity. Clearing the remaining slots leaves the projection
unchanged, so each marker is still nonzero on the center.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Block Binary
open scoped Classical

theorem localize : Localize := by
  rintro ι _ B D ⟨g,hg,reg⟩
  let f : (ι → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) := LinearMap.pi g
  have kill (x) (hx : x ∈ B) (zero : restrictCoords (ZMod 2) D x = 0) : f x = 0 := by
    exact funext ((hg.kernel x hx).mpr (by rw [zero]; exact Submodule.zero_mem _))
  obtain ⟨u,hu⟩ := Pair.CellMinor.factor kill
  let F := u.comp (restrictCoords (ZMod 2) D)
  let l : Ports ι := fun j ↦ (LinearMap.proj j).comp F
  have same (x) (hx : x ∈ B) (j) : l j x = g j x := congrFun (hu x hx) j
  have eq (x) (hx : x ∈ B) : mark D l x = mark D g x := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact same x hx j
  have image : B.map (mark D l) = B.map (mark D g) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(eq x hx).symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,eq x hx⟩
  refine ⟨l,⟨fun x hx ↦ ?_,by rw [image]; exact hg.triangle⟩,?_,by rw [image]; exact reg⟩
  · simp_rw [same x hx]
    exact hg.kernel x hx
  intro x y he j
  have restricted : restrictCoords (ZMod 2) D x = restrictCoords (ZMod 2) D y :=
    funext fun i ↦ he i i.property
  exact congrFun (congrArg u restricted) j

namespace CopyPorts

variable {ι C : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I : Set ι}
    {g : Ports ι} {p : ι → C}

theorem live (b : Boundary B D g) (j : Fin 3) : ∃ x ∈ B, g j x = 1 := by
  obtain ⟨_,⟨x,hx,rfl⟩,x₀,_,x₂⟩ := (b.triangle.2 1 0 1).mpr (add_zero _).symm
  obtain ⟨_,⟨y,hy,rfl⟩,_,y₁,_⟩ := (b.triangle.2 0 1 1).mpr (zero_add _).symm
  fin_cases j
  · exact ⟨x,hx,x₀⟩
  · exact ⟨y,hy,y₁⟩
  exact ⟨x,hx,x₂⟩

theorem live_center [Fintype C] (hp : Pivots B p I) (hd : Whole p D)
    (b : Boundary B D g) (loc : Local D g) (j : Fin 3) :
    ∃ x ∈ center B I, g j x ≠ 0 := by
  obtain ⟨x,hx,one⟩ := live b j
  obtain ⟨z,hz,supp,eq⟩ := hp.clear_on hd x
  have privateWord : restrictCoords (ZMod 2) D z ∈ sectionSpace B D := by
    refine mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩
    exact funext fun i ↦ show z i = 0 from by_contra fun h ↦ i.property (supp h)
  have zero := (b.kernel z hz).mpr privateWord j
  have cleared : restrictCoords (ZMod 2) D (x - z) ∈ project (center B I) D := by
    rw [hp.project_center hd]
    refine ⟨mem_project.mpr ⟨_,B.sub_mem hx hz,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i ↦ sub_eq_zero.mpr (eq _ i.property).symm
  obtain ⟨y,hy,read⟩ := mem_project.mp cleared
  have same := loc y (x - z) (fun i hi ↦ congrFun read ⟨i,hi⟩) j
  exact ⟨y,hy,by rw [same,map_sub,one,zero,sub_zero]; exact one_ne_zero⟩

end CopyPorts

theorem copyPorts : CopyPorts := by
  intro ι C _ _ B p P T I g sys large good
  have witness (c : ↥T) (j : Fin 3) :
      ∃ i, ∀ x ∈ center B I, x i = g c j x := by
    have whole : Whole p (fiber p c.val) := fun _ _ eq hi ↦ eq.symm.trans hi
    obtain ⟨boundary,loc,_⟩ := good c
    have read : Reads (center B I) (fiber p c.val) (g c j) := fun x _ h ↦
      (loc x 0 h j).trans (map_zero _)
    obtain ⟨i,_,hi⟩ := (sys.wings c.val (large c)).2.1 _ read
      (CopyPorts.live_center sys.pins whole boundary loc j)
    exact ⟨i,hi⟩
  choose r hr using witness
  exact ⟨fun cj ↦ r cj.1 cj.2,fun x hx c j ↦ hr c j x hx⟩

end GroupOptimization.GeneralDeltaIP.Wing
