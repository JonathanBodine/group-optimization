import GeneralDeltaChallenges.DeviceSteps
import GeneralDeltaIP.DeviceClip.Results
import GeneralDeltaIP.DeviceClipRank.Results
import GeneralDeltaIP.DeviceNear.Results

/-! # Restoring the marks of one compressed cell -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Module Function Replication
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {Y U : Space E} {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {b : ℕ}

theorem distance_keep (U : Space E) (A : Set E) :
    distance U (U.map (keep Aᶜ)) ≤ A.ncard := by
  let r := restrictCoords (ZMod 2) A
  have common : U ⊓ LinearMap.ker r ≤ U ⊓ U.map (keep Aᶜ) := by
    rintro x ⟨hx,h⟩
    refine ⟨hx,x,hx,?_⟩
    funext i
    by_cases hi : i ∈ A
    · exact (Set.indicator_of_notMem (show i ∉ Aᶜ from fun out ↦ out hi) x).trans
        (congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩).symm
    exact Set.indicator_of_mem (show i ∈ Aᶜ from hi) x
  have := Submodule.finrank_mono common
  have := finrank_map_add_finrank_inf_ker U r
  have dim := (U.map r).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at dim
  rw [distance,max_eq_left (Submodule.finrank_map_le _ _)]
  omega

omit [Fintype E] [Fintype M] [Fintype C] in
theorem Frame.keep_map (fr : Frame t s Y f) (h : Realizes Y f U) (B : Set C) :
    (U.map f).map (keep (s ⁻¹' B)) = (U.map (keep (t ⁻¹' B))).map f := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,fr.blockMap B x (h.1 hx)⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,rfl⟩,(fr.blockMap B x (h.1 hx)).symm⟩

theorem Frame.near_keep (fr : Frame t s Y f) (h : Realizes Y f U) (B : Set C)
    (small : Tight (project U (t ⁻¹' B)) b) :
    Near ((U.map f).map (keep (s ⁻¹' B))) b := by
  let l : M → ↥(Set.univ : Set M) := fun i ↦ ⟨i,trivial⟩
  have inj : Injective l := fun _ _ eq ↦ congrArg Subtype.val eq
  have near := (clipRank t s Y f fr U h Set.univ B b small).copies inj
  have eq : copies (clipped U f (t ⁻¹' B) Set.univ) l =
      (U.map (keep (t ⁻¹' B))).map f := by
    rw [copies,clipped,project,← Submodule.map_comp]
    exact Submodule.map_id _
  rwa [eq,← fr.keep_map h] at near

theorem Frame.near (fr : Frame t s Y f) (h : Realizes Y f U) (small : Tight U b) :
    Near (U.map f) b := by
  have near := fr.near_keep h Set.univ (small.projection _)
  have eq : keep (Set.univ : Set M) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Set.indicator_univ x
  rwa [Set.preimage_univ,eq,Submodule.map_id] at near

theorem shortOutside : ShortOutside := by
  intro E M C _ _ _ t s Y f fr U h c b
  have size : (s ⁻¹' {c}).ncard ≤ 3 := by
    rcases fr.shape c with sub|⟨e,inj,eq,_⟩
    · exact (Set.ncard_le_one_iff_subsingleton.mpr sub).trans (by decide)
    rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin]
  have cost := (distance_keep (U.map f) (s ⁻¹' {c})).trans size
  constructor
  · intro low
    refine (finrank_le_finrank_add_distance _ _).trans (Nat.add_le_add ?_ cost)
    rw [← Set.preimage_compl,fr.keep_map h]
    exact (Submodule.finrank_map_le _ _).trans ((finrank_keep U _).trans_le low)
  intro small
  obtain ⟨R,pieces,dist⟩ := fr.near_keep h {c}ᶜ (b := b) (by convert small using 1 <;> rfl)
  exact ⟨R,pieces,(distance_triangle _ _ _).trans
    ((Nat.add_le_add cost dist).trans_eq (Nat.add_comm ..))⟩

end GroupOptimization.GeneralDeltaIP.Device
