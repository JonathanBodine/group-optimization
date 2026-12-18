module

public import GroupOptimization.Wall.Overlap
public import GroupOptimization.Wall.Returns

/-!
# A square crop for the exterior access argument

Keeping whole rings and a prefix of spokes at each descent allows
direct use of WallAccess's square-wall geometry. Fewer spokes cannot
increase the cycle group. The proof works with any realization of
the starting wall by actual arcs.
-/

@[expose] public section

namespace GroupOptimization.Wall

open LinkageWall GainGraphs WallAccess PackingTransversals Sizes
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {m w h i : ℕ}
  [AddCommGroup G] [Fintype E] [Fintype V] [Fintype G] {K : AddSubgroup G}

structure Ready (W : InteriorWall D w) (m h : ℕ) (K : AddSubgroup G) : Prop where
  proper : K ≠ ⊤
  width : w = U m*h
  pos : 1 ≤ h
  scale : K ≠ ⊥ → 2 ≤ h
  gains : ∀ e ∈ wallArcs W, D.gain e ∈ K
  bands : GeneratesBands W K h
  nails : ∀ M : AddSubgroup G, M ≠ ⊤ → NailCycleAccess W M (N m)

private theorem descend {C : CropWindow} {T : WallSubdivision D.digraph C.q}
    {H : Realization T} {W : InteriorWall D C.w} (hm : 2 ≤ m)
    (hj : Fintype.card G ≤ m) (hw : Represents C H W) (hc : Closing (D := D) T (N m))
    (ho : gainSpectrum (onArcs D H.arcs) ≠ Set.univ)
    (size : C.w = U m ^ (i+1))
    (small : Fintype.card (cycleGroup (onArcs D (wallArcs W))) < 2 ^ (i+1)) :
    ∃ (φ : V → G) (w h : ℕ) (K : AddSubgroup G) (Z : InteriorWall (switched D φ) w),
      Ready Z m h K := by
  induction i using Nat.strong_induction_on generalizing C with
  | ind i ih =>
    let K := cycleGroup (onArcs D (wallArcs W))
    let h := U m ^ i
    have h₀ := margin hm
    have h₁ := walks hm
    have hu : m ≤ U m := le_trans (by have := extra hm; omega) h₀.le
    have hh : 1 ≤ h := Nat.one_le_pow _ _ (by omega)
    have width : C.w = U m*h := by rw [size,pow_succ']
    by_cases gen : GeneratesBands W K h
    · have hK : K ≠ ⊤ := by
        intro htop
        have hg : Uniform W 0 C.w h K := fun c _ hb ↦ gen c (by simpa using hb)
        have hk : Fintype.card K ≤ m :=
          (Fintype.card_le_of_injective _ Subtype.val_injective).trans hj
        have room : (Fintype.card K-1)*h ≤ C.w := width ▸ Nat.mul_le_mul_right _ (by omega)
        have he := uniform_spectrum hg room (le_refl K)
        rw [htop] at he
        exact ho (Set.eq_univ_of_forall fun g ↦ region_le _ _
          (grow _ hw.subset (he ▸ AddSubgroup.mem_top g)))
      obtain ⟨φ,hφ⟩ := wall_potential W (le_refl K)
      let Z := changeWall W (switched D φ).gain
      have wide : N m ≤ C.w := width ▸ h₀.le.trans (Nat.le_mul_of_pos_right _ hh)
      refine ⟨φ,C.w,h,K,Z,hK,width,hh,final_scale hm small,?_,?_,?_⟩
      · exact fun e he ↦ hφ e ((show wallArcs Z = wallArcs W from change_band ..) ▸ he)
      · exact fun c ht ↦ (switched_band W φ c h).trans (gen c ht)
      · exact fun M hM ↦ switch_access φ (access hw hc wide M hM)
    unfold GeneratesBands at gen
    push Not at gen
    obtain ⟨c,ht,hne⟩ := gen
    let C' := subcrop C c h hh ht
    obtain ⟨Y,hy⟩ := crop C' H
    have hl : cycleGroup (onArcs D (bandArcs W c h)) ≤ K :=
      group_mono (band_subset_wall W c h)
    have hyK : cycleGroup (onArcs D (wallArcs Y)) < K :=
      lt_of_le_of_lt (group_mono (nested hw hy)) (hl.lt_of_ne hne)
    have hsmall := falls hyK small
    cases i with
    | zero => exact False.elim (hsmall.not_ge Fintype.card_pos)
    | succ i => exact ih i (by omega) hy hc ho rfl hsmall

theorem square {T : WallSubdivision D.digraph (q m)}
    (hm : 2 ≤ m) (hj : Fintype.card G ≤ m) (H : Realization T)
    (hc : Closing (D := D) T (N m)) (ho : gainSpectrum (onArcs D H.arcs) ≠ Set.univ) :
    ∃ (φ : V → G) (w h : ℕ) (K : AddSubgroup G) (Z : InteriorWall (switched D φ) w),
      Ready Z m h K := by
  have hu : 0 < U m := (Nat.zero_le _).trans_lt (margin hm)
  let C : CropWindow := ⟨q m,1,U m ^ L m,by decide,Nat.pow_pos hu,by unfold q; omega⟩
  obtain ⟨W,hw⟩ := crop C H
  exact descend (i := Nat.log 2 m) hm hj hw hc ho rfl
    (level_bound ((Fintype.card_le_of_injective _ Subtype.val_injective).trans hj))

end GroupOptimization.Wall
