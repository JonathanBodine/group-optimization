import GeneralDeltaChallenges.QuotientRank
import GeneralDeltaIP.DeviceClip.Results

/-! # Additivity of rank on unions of independent blocks -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Device Mark

theorem privateRank : PrivateRank := by
  intro E C _ U t ind A B
  let W (S : Set C) := U.map (keep (t ⁻¹' S))
  have mem (S : Set C) (x) : x ∈ W S ↔ x ∈ U ∧ ∀ i, t i ∉ S → x i = 0 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨ind S y hy,fun i hi ↦ Set.indicator_of_notMem
        (show i ∉ t ⁻¹' S from hi) y⟩
    rintro ⟨hx,zero⟩
    refine ⟨x,hx,?_⟩
    funext i
    by_cases hi : t i ∈ S
    · exact Set.indicator_of_mem (show i ∈ t ⁻¹' S from hi) x
    exact (Set.indicator_of_notMem (show i ∉ t ⁻¹' S from hi) x).trans (zero i hi).symm
  have mono : Monotone W := by
    intro S T st x hx
    obtain ⟨hu,zero⟩ := (mem S x).mp hx
    exact (mem T x).mpr ⟨hu,fun i hi ↦ zero i (fun h ↦ hi (st h))⟩
  have meet : W A ⊓ W B = W (A ∩ B) := by
    refine le_antisymm ?_ (le_inf (mono Set.inter_subset_left) (mono Set.inter_subset_right))
    rintro x ⟨ha,hb⟩
    obtain ⟨hu,za⟩ := (mem A x).mp ha
    refine (mem _ x).mpr ⟨hu,?_⟩
    intro i hi
    by_cases h : t i ∈ A
    · exact ((mem B x).mp hb).2 i (fun h' ↦ hi ⟨h,h'⟩)
    exact za i h
  have join : W A ⊔ W B = W (A ∪ B) := by
    refine le_antisymm (sup_le (mono Set.subset_union_left) (mono Set.subset_union_right)) ?_
    rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,_,mono (show B \ A ⊆ B from Set.sdiff_subset)
      (show keep (t ⁻¹' (B \ A)) x ∈ W (B \ A) from ⟨x,hx,rfl⟩),?_⟩
    funext i
    by_cases a : t i ∈ A <;> by_cases b : t i ∈ B <;> simp [keep,a,b]
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (W A) (W B)
  rw [join,meet] at rank
  simpa only [W,finrank_keep,rk] using rank.symm

end GroupOptimization.GeneralDeltaIP.QuotientDevice
