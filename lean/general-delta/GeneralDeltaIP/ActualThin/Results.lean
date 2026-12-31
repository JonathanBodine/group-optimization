import GeneralDeltaChallenges.Actual
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Binary.Metric

/-! # Bounding all violations by the supports of independent relations -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Module Binary Submodule
open scoped Classical

private theorem cover {m d : ℕ} (U : Submodule ℚ (Fin m → ℚ))
    (S : Set (Fin m)) [Fintype S] (y : Fin m → Fin m → ℚ)
    (inside : ∀ v ∈ S, y v ∈ U) (hits : ∀ v ∈ S, y v v ≠ 0)
    (small : ∀ v ∈ S, #{j | y v j ≠ 0} ≤ d) :
    S.toFinset.card ≤ d * finrank ℚ U := by
  obtain ⟨B,sub,_,spans,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ y) (Set.empty_subset S)
  let part (i : Fin m) : Finset (Fin m) := {j | y i j ≠ 0}
  have rank : B.toFinset.card ≤ finrank ℚ U := by
    have hi : LinearIndependent ℚ (y ∘ (Subtype.val : B → Fin m)) := ind
    rw [Set.toFinset_card,← finrank_span_eq_card hi,Set.range_comp,Subtype.range_coe]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact inside i (sub hi)
  have incl : S.toFinset ⊆ B.toFinset.biUnion part := by
    intro j hj
    have mem := Set.mem_toFinset.mp hj
    by_contra miss
    have zero : span ℚ (y '' B) ≤ LinearMap.ker (LinearMap.proj j : (Fin m → ℚ) →ₗ[ℚ] ℚ) := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      apply LinearMap.mem_ker.mpr
      by_contra ne
      exact miss (mem_biUnion.mpr ⟨i,Set.mem_toFinset.mpr hi,
        mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    exact hits j mem (LinearMap.mem_ker.mp (zero (spans (Set.mem_image_of_mem y mem))))
  rw [Nat.mul_comm d]
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul _ part d
    (fun i hi ↦ small i (sub (Set.mem_toFinset.mp hi)))).trans (Nat.mul_le_mul_right d rank))

theorem violations : Violations := by
  intro N m t d A L R dist sparse
  let f : (Fin N → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    LinearMap.pi fun v ↦ dotProductBilin ℚ ℚ ((A.map (Int.castRingHom ℚ)).col v)
  have rank : finrank ℚ ((dual L).map f) ≤ t := by
    have ker : dual (readings ℚ A) ≤ LinearMap.ker f := by
      intro r hr
      apply LinearMap.mem_ker.mpr
      funext v
      exact mem_dual.mp hr _ (subset_span (Set.mem_range_self v))
    have cmp := Submodule.finrank_mono (inf_le_inf (le_refl (dual L)) ker)
    have loss := ((distance_le_iff _ _).mp
      ((distance_dual L (readings ℚ A)).trans_le dist)).1
    have dim := finrank_map_add_finrank_inf_ker (dual L) f
    omega
  let S := {v | v ∉ keep A R}
  have witness (v) (hv : v ∈ S) : ∃ r ∈ R, f r v ≠ 0 := by
    by_contra! none
    exact hv (mem_filter.mpr ⟨mem_univ _,none⟩)
  choose! r hr hit using witness
  have bound := cover (d := d) ((dual L).map f) S (fun v ↦ f (r v))
    (fun v hv ↦ ⟨r v,(sparse _ (hr v hv)).1,rfl⟩) hit
    (fun v hv ↦ (sparse _ (hr v hv)).2)
  have all : (univ : Finset (Fin m)) ⊆ keep A R ∪ S.toFinset :=
    fun v _ ↦ mem_union.mpr ((em (v ∈ keep A R)).imp_right Set.mem_toFinset.mpr)
  simpa only [card_univ,Fintype.card_fin] using
    (card_le_card all).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (bound.trans (Nat.mul_le_mul_left d rank)) _))

end GroupOptimization.GeneralDeltaIP.Actual
