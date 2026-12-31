import GeneralDeltaChallenges.DeviceExtract
import GeneralDeltaIP.DeviceTouch.Results
import GeneralDeltaIP.FlagLaws.Results

/-! # Flags of injective coordinate readings -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Replication Function Finset
open GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E M C : Type} {U : Space E} {r : C → Fin 3 → E} {J : Finset C}

namespace Reading

theorem pad (e : M ≃ E) (U : Space E) (A B : Set M) :
    padded (copies U e) A B = copies (padded U (e '' A) (e '' B)) e := by
  have eq (x : Bits E) : keep B (read (ZMod 2) e x) =
      read (ZMod 2) e (keep (e '' B) x) := by
    funext i
    change B.indicator (x ∘ e) i = (e '' B).indicator x (e i)
    by_cases hi : i ∈ B <;> simp [hi]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨⟨x,hx,rfl⟩,off⟩ := Wing.mem_center_iff.mp hy
    refine ⟨_,⟨x,Wing.mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩,(eq x).symm⟩
    rintro _ ⟨i,hi,rfl⟩
    exact off _ hi
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hx
  exact ⟨_,Wing.mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,fun i hi ↦ off _ ⟨i,hi,rfl⟩⟩,eq x⟩

theorem relabel [Fintype E] [Fintype M] (U : Space E) (e : M ≃ E) :
    nonregularity (copies U e) ≤ nonregularity U := by
  apply flagTransfer U _ (fun A ↦ e '' A) (fun _ _ ↦ Set.image_mono)
    (Set.image_empty _) (Set.image_univ_of_surjective e.surjective)
  intro A B _ reg
  rw [pad]
  exact regular _ reg

theorem injective [Fintype E] [Fintype M] (U : Space E) {l : M → E} (inj : Injective l) :
    nonregularity (copies U l) ≤ nonregularity U := by
  let e := Equiv.ofInjective l inj
  have eq : copies (Binary.project U (Set.range l)) e = copies U l := by
    rw [copies,Binary.project,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (relabel _ e).trans ((Nat.le_add_right _ _).trans (concat _ _))

end Reading

theorem readMinor : ReadMinor := by
  intro E M _ _ U P l inj dis
  refine ⟨?_,(regularDistance_copies_le l _).trans (Wing.center_distance U P)⟩
  let p : M → ↥(Pᶜ) := fun i ↦ ⟨l i,Set.disjoint_right.mp dis (Set.mem_range_self i)⟩
  have ip : Injective p := fun _ _ he ↦ inj (congrArg Subtype.val he)
  have eq : copies (Block.center U P) l = copies (sectionSpace U Pᶜ) p := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨_,mem_sectionSpace.mpr ⟨x,hx.1,?_,rfl⟩,rfl⟩
      rw [compl_compl]
      exact LinearMap.mem_ker.mp hx.2
    rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hy
    rw [compl_compl] at zero
    exact ⟨x,⟨hx,LinearMap.mem_ker.mpr zero⟩,rfl⟩
  rw [eq]
  exact (Reading.injective _ ip).trans ((Nat.le_add_left _ _).trans (concat U P))

end GroupOptimization.GeneralDeltaIP.Device
