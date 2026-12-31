import GeneralDeltaChallenges.GridShorten
import GeneralDeltaIP.GridLong.Component
import GeneralDeltaIP.GridBundle.Basic
import GeneralDeltaIP.GridDepend.Results

/-! # Bounding the number of strands crossing a cut -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)} {S : Set E}

theorem Bundle.independent (h : Bundle U P) (sub : S ⊆ ⋃₀ P) (miss : ∀ C ∈ P, ¬ C ⊆ S) :
    rk U S = S.ncard := by
  refine le_antisymm (Capacity.card U S) (le_of_not_gt ?_)
  intro dep
  obtain ⟨T,ts,circ⟩ := find_circuit dep
  obtain ⟨i,hi⟩ := circ.nonempty
  obtain ⟨C,c,ic⟩ := sub (ts hi)
  rcases h.whole T (ts.trans sub) circ.dependency C c with empty|full
  · exact empty.subset ⟨hi,ic⟩
  exact miss C c (full.trans ts)

/-- After one strand is present, each additional strand supplies a new
dependency, witnessed by pinning the earlier strands. -/
theorem Bundle.size (h : Bundle U P) : P.ncard ≤ nullity U (⋃₀ P) + 1 := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert C P fresh _ ih =>
    rw [Set.ncard_insert_of_notMem fresh,Set.sUnion_insert]
    rcases P.eq_empty_or_nonempty with rfl | ⟨D,d⟩
    · simp
    have rest := ih (h.subset (Set.subset_insert _ _))
    have c : C ∈ insert C P := Set.mem_insert _ _
    have apart : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i ic ⟨T,t,it⟩
      exact Set.disjoint_left.mp (h.apart C c T (Set.mem_insert_of_mem _ t)
        (fun eq ↦ fresh (eq ▸ t))) ic it
    have dep := (h.pair C c D (Set.mem_insert_of_mem _ d)
      (fun eq ↦ fresh (eq ▸ d))).pin (⋃₀ P)
    have eq : (C ∪ D) \ (⋃₀ P) = C := by
      refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨.inl hi,Set.disjoint_left.mp apart hi⟩)
      rintro i ⟨mem,out⟩
      exact mem.resolve_right (fun id ↦ out (Set.subset_sUnion_of_mem d id))
    rw [eq] at dep
    obtain ⟨T,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
    have pos := nullity_mono (center U (⋃₀ P)) sub
    rw [circ.nullity_eq] at pos
    have rank := Outside.pin_rank U (⋃₀ P) C
    have card := Capacity.card U (⋃₀ P)
    unfold nullity at rest pos ⊢
    rw [Set.ncard_union_eq apart]
    omega

theorem crossCount : CrossCount := by
  intro E _ U P A h
  let Q := straddling P A
  let W := ⋃₀ Q
  have b : Bundle U Q := h.subset fun _ hc ↦ hc.1
  have left : rk U (W ∩ A) = (W ∩ A).ncard := by
    apply b.independent Set.inter_subset_left
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.2
    exact ia (sub ic).2
  have right : rk U (W \ A) = (W \ A).ncard := by
    apply b.independent Set.sdiff_subset
    rintro C hc sub
    obtain ⟨i,ic,ia⟩ := hc.2.1
    exact (sub ic).2 ia
  have rank : overlap U (W ∩ A) (W \ A) = nullity U W := by
    rw [overlap,left,right,Set.inter_union_sdiff,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
    rfl
  refine b.size.trans (Nat.add_le_add_right ?_ 1)
  rw [← rank_cut,← rank]
  exact overlap_mono _ Set.inter_subset_right (fun _ hi ↦ hi.2)

end GroupOptimization.GeneralDeltaIP.Grid
