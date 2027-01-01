import GeneralDeltaIP.Paper3.WallWidthDelete

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

open Binary Relations Device Function Replication BlockWidth
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


open Block

def extend (S : Set E) : Bits S →ₗ[ZMod 2] Bits E where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ S <;> simp [h]

theorem extendEq (S : Set E) (x : Bits E) :
    extend S (restrictCoords (ZMod 2) S x) = S.indicator x := by
  ext i
  by_cases h : i ∈ S <;> simp [extend,h]

theorem centerProject {P S : Set E} (Y : Space E) (h : P ⊆ S) :
    center (project Y S) (Subtype.val ⁻¹' P) = project (center Y P) S := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,hx,rfl⟩,zero⟩ := Wing.mem_center_iff.mp hz
    exact ⟨x,Wing.mem_center_iff.mpr ⟨hx,fun i hi ↦ zero ⟨i,h hi⟩ hi⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  exact Wing.mem_center_iff.mpr ⟨⟨_,mem,rfl⟩,fun i hi ↦ zero _ hi⟩

variable (t s f) (X : Set C)

def trim : Bits (t ⁻¹' X) →ₗ[ZMod 2] Bits (s ⁻¹' X) :=
  (restrictCoords (ZMod 2) (s ⁻¹' X)).comp (f.comp (extend (t ⁻¹' X)))

theorem mask (A : Set C) (x : Bits E) :
    (within t X ⁻¹' A).indicator (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (t ⁻¹' X) ((t ⁻¹' A).indicator x) := by
  ext i
  by_cases h : t i.val ∈ A <;> simp [within,h]

variable {t s f} (fr : Frame t s Y f)
include fr

theorem trimApply (x : Bits E) (hx : x ∈ Y) :
    trim t s f X (restrictCoords (ZMod 2) (t ⁻¹' X) x) =
      restrictCoords (ZMod 2) (s ⁻¹' X) (f x) := by
  rw [trim,LinearMap.comp_apply,LinearMap.comp_apply,extendEq,fr.blockMap _ _ hx]
  ext i
  exact Set.indicator_of_mem i.property _

theorem trimMap (le : U ≤ Y) :
    (project U (t ⁻¹' X)).map (trim t s f X) = project (U.map f) (s ⁻¹' X) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(trimApply X fr x (le hx)).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,trimApply X fr x (le hx)⟩

theorem trimFrame : Frame (within t X) (within s X) (project Y (t ⁻¹' X)) (trim t s f X) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro A _ ⟨x,hx,rfl⟩
    exact ⟨_,fr.blocks A x hx,(mask t X A x).symm⟩
  · rintro A _ ⟨x,hx,rfl⟩
    rw [mask,trimApply X fr _ (fr.blocks _ _ hx),fr.blockMap _ _ hx,trimApply X fr _ hx,mask]
  · rw [trimMap X fr le_rfl]
    exact withinCells _ _ _ fr.shape
  · intro j
    obtain ⟨x,hx,ne⟩ := fr.live j.val
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [trimApply X fr x hx]
    exact ne
  · intro i j eq same
    apply Subtype.ext
    apply fr.distinct i.val j.val eq
    intro x hx
    have h := same _ ⟨x,hx,rfl⟩
    rw [trimApply X fr x hx] at h
    exact h
  intro j
  obtain ⟨P,sub,eq⟩ := fr.expose j.val
  refine ⟨Subtype.val ⁻¹' P,fun _ hi ↦ sub hi,?_⟩
  have incl : P ⊆ t ⁻¹' X := by
    intro i hi
    change t i ∈ X
    exact (show t i = s j.val from sub hi).symm ▸ (show s j.val ∈ X from j.property)
  have pre : {j} = (Subtype.val ⁻¹' {j.val} : Set (s ⁻¹' X)) := by
    ext i
    exact Subtype.ext_iff
  rw [centerProject Y incl,trimMap X fr (show center Y P ≤ Y from inf_le_left),
    trimMap X fr le_rfl,eq,pre,centerProject _ (Set.singleton_subset_iff.mpr j.property)]

theorem trimReal (real : Realizes Y f U) :
    Realizes (project Y (t ⁻¹' X)) (trim t s f X) (project U (t ⁻¹' X)) := by
  refine ⟨Submodule.map_mono real.1,?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
  have zero := LinearMap.mem_ker.mp hz
  rw [trimApply X fr x hx] at zero
  refine ⟨_,real.2 ⟨fr.blocks X x hx,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [fr.blockMap _ _ hx]
    ext i
    by_cases h : i ∈ s ⁻¹' X
    · rw [Set.indicator_of_mem h]
      exact congrFun zero ⟨i,h⟩
    exact Set.indicator_of_notMem h _
  ext i
  exact Set.indicator_of_mem i.property _

theorem imageOutside [Fintype E] [Fintype M] [Fintype C] (real : Realizes Y f U) :
    branchWidth (project (U.map f) (s ⁻¹' X)) ≤
      3 + 3 * branchWidth (project U (t ⁻¹' X)) := by
  rw [← trimMap X fr real.1]
  exact imageWidth (trimFrame X fr) (trimReal X fr real)

omit fr in
theorem deviceWidth [Fintype E] [Fintype M] [Fintype C] (h : CompressionOn t U V) (c : C) :
    branchWidth V ≤ 6 + 3 * branchWidth (project U (t ⁻¹' {c})ᶜ) := by
  obtain ⟨I, _, u, R, s, g, inputs, L, le, rfl⟩ := h
  obtain ⟨f, list, eq, ker⟩ := inputList _ _ _ _ _ inputs L
  obtain ⟨t', ht, frame⟩ := split_refining list
  have small : (s ⁻¹' {c}).ncard ≤ 3 := by
    rcases list.shape c with (one|⟨e,inj,ran,_⟩)|two
    · exact (Set.ncard_le_one_iff_subsingleton.mpr one).trans (by decide)
    · rw [← ran,Set.ncard_range_of_injective inj]
      simp
    omega
  let A : Set (C × Option M) := Prod.fst ⁻¹' {c}ᶜ
  have hA : t' ⁻¹' A = (t ⁻¹' {c})ᶜ := by ext i; simp [A,ht]
  have hB : Device.split s ⁻¹' A = (s ⁻¹' {c})ᶜ := rfl
  have b := imageOutside A frame (realizes_feed (V.comap (LinearMap.pi g)) ker)
  rw [hA,hB,inputs.map_feed _ eq,Submodule.map_comap_eq,inf_eq_right.mpr le] at b
  have := delete V (s ⁻¹' {c})ᶜ
  rw [compl_compl] at this
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth
