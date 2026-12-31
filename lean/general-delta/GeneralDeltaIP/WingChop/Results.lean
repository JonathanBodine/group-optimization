import GeneralDeltaChallenges.WingPin
import GeneralDeltaIP.FlagChain.Results
import GeneralDeltaIP.Sum.Regular

/-! # Rank and flags after pinning and deleting coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Module Binary Block Replication
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {X Y : Set ι} {x : ι → ZMod 2}

private theorem mem_pinned :
    x ∈ center U Y ↔ x ∈ U ∧ ∀ i ∈ Y, x i = 0 := by
  rw [center,Submodule.mem_inf,LinearMap.mem_ker]
  exact and_congr_right fun _ ↦ ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,
    fun h ↦ funext fun i ↦ h i i.property⟩

theorem mem_chop :
    x ∈ chop U X Y ↔ ∃ y ∈ U, (∀ i ∈ Y, y i = 0) ∧ Xᶜ.indicator y = x := by
  rw [chop,keep,mem_cutSum,mem_project,Submodule.mem_bot]
  constructor
  · rintro ⟨⟨y,hy,he⟩,hz⟩
    obtain ⟨hu,hY⟩ := mem_pinned.mp hy
    refine ⟨y,hu,hY,?_⟩
    funext i
    by_cases hi : i ∈ Xᶜ
    · rw [Set.indicator_of_mem hi]
      exact congrFun he ⟨i,hi⟩
    rw [Set.indicator_of_notMem hi]
    exact (congrFun hz ⟨i,hi⟩).symm
  rintro ⟨y,hy,hY,rfl⟩
  refine ⟨⟨y,mem_pinned.mpr ⟨hy,hY⟩,?_⟩,?_⟩
  · exact funext fun i ↦ (Set.indicator_of_mem i.property y).symm
  exact funext fun i ↦ Set.indicator_of_notMem i.property y

/-- A masked reading on D loses exactly the words already pinned on Z
which also vanish on the surviving part of D. -/
theorem chopRank : ChopRank := by
  intro ι _ B Y Z D
  let f : (ι → ZMod 2) →ₗ[ZMod 2] (D → ZMod 2) :=
    { toFun := fun y i ↦ Yᶜ.indicator y i
      map_add' := by
        intro x y
        funext i
        by_cases hi : i.val ∈ Y <;> simp [hi]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i.val ∈ Y <;> simp [hi] }
  have image : project (chop B Y Z) D = (center B Z).map f := by
    ext x
    rw [mem_project,Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hZ,rfl⟩ := mem_chop.mp hy
      exact ⟨z,mem_pinned.mpr ⟨hz,hZ⟩,rfl⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hb,hZ⟩ := mem_pinned.mp hz
    exact ⟨_,mem_chop.mpr ⟨z,hb,hZ,rfl⟩,rfl⟩
  have kernel : center B Z ⊓ LinearMap.ker f = center B ((D \ Y) ∪ Z) := by
    ext x
    rw [Submodule.mem_inf,mem_pinned,LinearMap.mem_ker,mem_pinned]
    constructor
    · rintro ⟨⟨hb,hZ⟩,hx⟩
      refine ⟨hb,?_⟩
      rintro i (⟨hd,hy⟩|hz)
      · exact (Set.indicator_of_mem (show i ∈ Yᶜ from hy) x).symm.trans
          (congrFun hx ⟨i,hd⟩)
      exact hZ i hz
    rintro ⟨hb,h⟩
    refine ⟨⟨hb,fun i hi ↦ h i (.inr hi)⟩,?_⟩
    funext i
    change Yᶜ.indicator x i.val = 0
    by_cases hi : i.val ∈ Yᶜ
    · rw [Set.indicator_of_mem hi,h i (.inl ⟨i.property,hi⟩)]
    exact Set.indicator_of_notMem hi _
  have h := finrank_map_add_finrank_inf_ker (center B Z) f
  rw [kernel,← image] at h
  have pin (S : Set ι) : finrank (ZMod 2) (project B S) +
      finrank (ZMod 2) (center B S) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have := pin Z
  have := pin ((D \ Y) ∪ Z)
  omega

/-- A grade after chopping is obtained by adding zero labels to the
corresponding grade with the pinned set included in both endpoints. -/
private theorem regular_grade_chop {P Q : Set ι}
    (h : Regular (Flag.grade U ((P \ X) ∪ Y) ((Q \ X) ∪ Y))) :
    Regular (Flag.grade (chop U X Y) P Q) := by
  let A := (P \ X) ∪ Y
  let B := (Q \ X) ∪ Y
  let j : ↥(Q \ P) → ↥(B \ A) ⊕ Unit :=
    fun i ↦ if hi : i.val ∈ B \ A then .inl ⟨i,hi⟩ else .inr ()
  have decode (z : ι → ZMod 2) (hz : ∀ i ∈ A, z i = 0)
      (v : ↥(B \ A) ⊕ Unit → ZMod 2) (hv : ∀ i : ↥(B \ A), z i = v (.inl i))
      (h0 : v (.inr ()) = 0) (i : ↥(Q \ P)) :
      v (j i) = Xᶜ.indicator z i.val := by
    dsimp only [j]
    split_ifs with hi
    · have live : i.val ∈ Xᶜ :=
        hi.1.elim (fun h ↦ h.2) (fun h ↦ (hi.2 (.inr h)).elim)
      rw [Set.indicator_of_mem live]
      exact (hv ⟨i,hi⟩).symm
    rw [h0]
    by_cases live : i.val ∈ Xᶜ
    · have ha : i.val ∈ A := by
        by_contra ha
        exact hi ⟨.inl ⟨i.property.1,live⟩,ha⟩
      rw [Set.indicator_of_mem live,hz _ ha]
    exact (Set.indicator_of_notMem live _).symm
  have eq : Flag.grade (chop U X Y) P Q =
      copies (directSum (Flag.grade U A B) (⊥ : Submodule (ZMod 2) (Unit → ZMod 2))) j := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hP,hQ⟩ := Flag.mem_grade.mp hy
      obtain ⟨z,hu,hY,rfl⟩ := mem_chop.mp hx
      have hz : ∀ i ∈ A, z i = 0 := by
        rintro i (⟨hp,live⟩|hy)
        · exact (Set.indicator_of_mem (show i ∈ Xᶜ from live) z).symm.trans (hP i hp)
        exact hY i hy
      let v := Sum.elim (restrictCoords (ZMod 2) (B \ A) z) (0 : Unit → ZMod 2)
      refine mem_copies.mpr ⟨v,mem_directSum.mpr ⟨Flag.mem_grade.mpr
        ⟨z,hu,hz,fun _ ↦ rfl⟩,by rw [Submodule.mem_bot]; rfl⟩,?_⟩
      exact funext fun i ↦ (decode z hz v (fun _ ↦ rfl) rfl i).trans (hQ i)
    intro hy
    obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
    obtain ⟨hw,h0⟩ := mem_directSum.mp hv
    obtain ⟨z,hu,hz,hv⟩ := Flag.mem_grade.mp hw
    refine Flag.mem_grade.mpr ⟨_,mem_chop.mpr ⟨z,hu,fun i hi ↦ hz i (.inr hi),rfl⟩,?_,?_⟩
    · intro i hi
      by_cases live : i ∈ Xᶜ
      · rw [Set.indicator_of_mem live,hz i (.inl ⟨hi,live⟩)]
      exact Set.indicator_of_notMem live _
    rw [Submodule.mem_bot] at h0
    exact fun i ↦ (decode z hz v hv (congrFun h0 ()) i).symm
  rw [eq]
  exact regular j (h.directSum regular_bot)

theorem chopFlags : ChopFlags := by
  intro ι _ B Y Z
  refine Flag.bound_of_chains _ ?_ _ (Flag.nonregularity_mem (chop B Y Z))
  intro G k mono bad
  refine Flag.chain_le B (fun i ↦ (G i \ Y) ∪ Z) k ?_ ?_
  · intro i j hij
    exact Set.union_subset_union (Set.sdiff_subset_sdiff_left (mono hij)) Set.Subset.rfl
  exact fun i hi h ↦ bad i hi (regular_grade_chop h)

end GroupOptimization.GeneralDeltaIP.Wing
