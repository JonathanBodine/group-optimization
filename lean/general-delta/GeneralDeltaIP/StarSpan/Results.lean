import GeneralDeltaChallenges.StarLists
import GeneralDeltaIP.Saturation.Basis
import GeneralDeltaIP.Binary.Metric

/-! # Binary stars retained by a signed realization -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Binary Module Subdivision Saturation Relations
open scoped Classical

variable {E V : Type}

private theorem retained (a z : E → V) (S : Finset V) :
    Submodule.span (ZMod 2) (Set.range (fun v : V ↦
      if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1))) ≤ tension (ZMod 2) a z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  dsimp only
  split
  · exact Submodule.zero_mem _
  exact ⟨_,rfl⟩

theorem parity (a z : E → V) (S : Finset V) [Fintype E] [Fintype V] :
    distance (Submodule.span (ZMod 2) (Set.range (fun v : V ↦
      if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1))))
      (tension (ZMod 2) a z) ≤ S.card := by
  let col (v : V) := diff (ZMod 2) a z (Pi.single v 1)
  let W := Submodule.span (ZMod 2) (Set.range (fun v : V ↦ if v ∈ S then 0 else col v))
  let D := Submodule.span (ZMod 2) (col '' (S : Set V))
  have cost : finrank (ZMod 2) D ≤ S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  have cover : tension (ZMod 2) a z ≤ W ⊔ D := by
    rintro _ ⟨x,rfl⟩
    have eq : x = ∑ v, x v • (Pi.single v 1 : Bits V) := by
      funext i
      rw [Finset.sum_apply,Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [ne.symm]
      simp
    rw [eq,map_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hv : v ∈ S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,hv,rfl⟩)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨v,ite_eq_right hv⟩)
  rw [distance_of_le (retained a z S)]
  change finrank (ZMod 2) (tension (ZMod 2) a z) - finrank (ZMod 2) W ≤ S.card
  have upper := Submodule.finrank_mono cover
  have dim := Submodule.finrank_sup_add_finrank_inf_eq W D
  omega

private theorem bit (a z : E → V) (v : V) (e : E) :
    diff (ZMod 2) a z (Pi.single v 1) e = if e ∈ star a z v then 1 else 0 := by
  change (Pi.single v 1 : Bits V) (z e) - (Pi.single v 1 : Bits V) (a e) = _
  by_cases same : a e = z e
  · simp [star,same]
  have neg : (-1 : ZMod 2) = 1 := by decide
  by_cases ha : a e = v
  · have hz : z e ≠ v := fun h ↦ same (ha.trans h.symm)
    simp [star,ha,hz,hz.symm,neg]
  by_cases hz : z e = v
  · simp [star,hz,ha]
  simp [star,same,hz,ha]

theorem binarySpan : BinarySpan := by
  intro E V _ _ a z S M marked
  let W := Submodule.span (ZMod 2) (Set.range (fun v : V ↦
    if v ∈ S then 0 else diff (ZMod 2) a z (Pi.single v 1)))
  have sub : W ≤ modTwo (generated M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    dsimp only
    split
    · exact Submodule.zero_mem _
    rename_i hv
    have lift (e : E) : ∃ r : ℤ, (r : ℚ) = M v e ∧
        (r : ZMod 2) = diff (ZMod 2) a z (Pi.single v 1) e := by
      rw [bit]
      have h := marked v e
      by_cases he : e ∈ star a z v
      · rw [ite_eq_left he]
        rw [ite_eq_left (And.intro hv he)] at h
        rcases h with h|h
        · exact ⟨1,by simp [h],by simp⟩
        exact ⟨-1,by simp [h],by decide⟩
      rw [ite_eq_right he]
      rw [ite_eq_right (show ¬ (v ∉ S ∧ e ∈ star a z v) from fun h ↦ he h.2)] at h
      exact ⟨0,by simp [h],by simp⟩
    choose r integral red using lift
    refine mem_modTwo.mpr ⟨r,?_,funext red⟩
    rw [show (fun i ↦ (r i : ℚ)) = M v from funext integral]
    exact Submodule.subset_span ⟨v,rfl⟩
  have inc : W ≤ tension (ZMod 2) a z := retained a z S
  have cost : distance W (tension (ZMod 2) a z) ≤ S.card := parity a z S
  rw [distance_of_le inc] at cost
  have overlap := Submodule.finrank_mono (le_inf sub inc)
  have rank := Submodule.finrank_mono sub
  rw [finrank_modTwo] at rank
  rw [distance,finrank_modTwo]
  omega

end GroupOptimization.GeneralDeltaIP.StarRepair
