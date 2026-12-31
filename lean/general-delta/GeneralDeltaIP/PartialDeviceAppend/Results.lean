import GeneralDeltaChallenges.PartialDevice
import GeneralDeltaIP.WingCost.Basic

/-! # Adjoining freely varying singleton labels to a device frame -/

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Binary Relations Device Block
open scoped Classical

variable {E M C I : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

/-- A pin set exposing an old mark still exposes it after adjoining
ordinary labels. A replacement word keeps the ordinary entries fixed. -/
private theorem expose_right (I : Type) {j : M} {P : Set E}
    (eq : (center Y P).map f = center (Y.map f) {j}) :
    (center (directSum ⊤ Y) (Sum.inr '' P)).map (plus I f) =
      center ((directSum ⊤ Y).map (plus I f)) {Sum.inr j} := by
  ext z
  rw [Wing.mem_center_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
    have hit : f (marks I E x) ∈ (center Y P).map f := by
      refine ⟨_,Wing.mem_center_iff.mpr ⟨mem.2,?_⟩,rfl⟩
      exact fun i hi ↦ zero _ ⟨i,hi,rfl⟩
    rw [eq] at hit
    refine ⟨⟨x,mem,rfl⟩,?_⟩
    rintro _ rfl
    exact (Wing.mem_center_iff.mp hit).2 j rfl
  rintro ⟨⟨x,hx,rfl⟩,zero⟩
  have hit : f (marks I E x) ∈ center (Y.map f) {j} := by
    refine Wing.mem_center_iff.mpr ⟨⟨_,hx.2,rfl⟩,?_⟩
    rintro _ rfl
    exact zero _ rfl
  rw [← eq] at hit
  obtain ⟨y,hy,same⟩ := hit
  obtain ⟨mem,pins⟩ := Wing.mem_center_iff.mp hy
  refine ⟨Sum.elim (phys I E x) y,Wing.mem_center_iff.mpr ⟨⟨Submodule.mem_top,mem⟩,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pins i hi
  funext k
  cases k with
  | inl => rfl
  | inr m => exact congrFun same m

private theorem shape_right (I : Type) {c : C} (shape : Shape (Y.map f) (s ⁻¹' {c})) :
    Shape ((directSum ⊤ Y).map (plus I f)) (Sum.map (id : I → I) s ⁻¹' {Sum.inr c}) := by
  rcases shape with small|⟨e,inj,range,zero⟩
  · left
    rintro (i|i) hi (j|j) hj <;> simp at hi hj
    exact congrArg Sum.inr (small hi hj)
  refine .inr ⟨Sum.inr ∘ e,Sum.inr_injective.comp inj,?_,?_⟩
  · rw [Set.range_comp,range]
    ext (i|i) <;> simp
  rintro _ ⟨x,hx,rfl⟩
  exact zero _ ⟨marks I E x,hx.2,rfl⟩

private theorem right_part (t : E → C) (A : Set (I ⊕ C)) (x : Bits (I ⊕ E)) :
    marks I E ((Sum.map id t ⁻¹' A).indicator x) =
      (t ⁻¹' (Sum.inr ⁻¹' A)).indicator (marks I E x) := by
  funext i
  exact (Set.indicator_comp_right (s := Sum.map id t ⁻¹' A) (g := x) Sum.inr).symm

theorem append : Append := by
  intro E M C I _ _ _ _ t s Y f fr
  constructor
  · intro A x hx
    refine ⟨Submodule.mem_top,?_⟩
    change marks I E _ ∈ Y
    rw [right_part]
    exact fr.blocks _ _ hx.2
  · intro A x hx
    funext j
    cases j with
    | inl i =>
      by_cases hi : Sum.inl i ∈ A <;> simp [plus,phys,Replication.read,hi]
    | inr j =>
      change f (marks I E _) j = marks I M ((Sum.map id s ⁻¹' A).indicator (plus I f x)) j
      rw [right_part,right_part]
      exact congrFun (fr.blockMap (Sum.inr ⁻¹' A) (marks I E x) hx.2) j
  · rintro (i|c)
    · left
      rintro (j|j) hj (k|k) hk <;> simp at hj hk
      exact congrArg Sum.inl (hj.trans hk.symm)
    exact shape_right I (fr.shape c)
  · rintro (i|j)
    · exact ⟨Sum.elim (1 : Bits I) (0 : Bits E),⟨Submodule.mem_top,Y.zero_mem⟩,one_ne_zero⟩
    obtain ⟨y,hy,nz⟩ := fr.live j
    exact ⟨Sum.elim (0 : Bits I) y,⟨Submodule.mem_top,hy⟩,nz⟩
  · rintro (i|i) (j|j) eq same <;> simp at eq
    · exact congrArg Sum.inl eq
    exact congrArg Sum.inr (fr.distinct _ _ eq fun y hy ↦
      same (Sum.elim (0 : Bits I) y) ⟨Submodule.mem_top,hy⟩)
  rintro (i|j)
  · refine ⟨{Sum.inl i},Set.singleton_subset_iff.mpr rfl,?_⟩
    ext z
    rw [Wing.mem_center_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
      refine ⟨⟨x,mem,rfl⟩,?_⟩
      rintro _ rfl
      exact zero _ rfl
    rintro ⟨⟨x,hx,rfl⟩,zero⟩
    refine ⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩
    rintro _ rfl
    exact zero _ rfl
  obtain ⟨P,sub,eq⟩ := fr.expose j
  refine ⟨Sum.inr '' P,?_,expose_right I eq⟩
  rintro _ ⟨i,hi,rfl⟩
  exact congrArg Sum.inr (show t i = s j from sub hi)

end GroupOptimization.GeneralDeltaIP.PartialDevice
