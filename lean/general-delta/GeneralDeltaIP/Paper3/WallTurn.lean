import GeneralDeltaIP.Paper3.Compression
import GeneralDeltaIP.BlockWidthRestrict.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth

open Binary Relations Device Function Replication BlockWidth
open scoped Classical

variable {E M C : Type} {U Y : Space E} {V : Space M}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M}


theorem mapOrder [Fintype E] [Fintype M] (S : Set E) (T : Set M)
    (h : (Cuts.sides U S).map f ≤ Cuts.sides (U.map f) T) :
    cutOrder (U.map f) T ≤ cutOrder U S := by
  have le : Cuts.sides U S ≤ U :=
    sup_le (fun _ hx ↦ (Pair.mem_onSet.mp hx).1) (fun _ hx ↦ (Pair.mem_onSet.mp hx).1)
  have := Submodule.finrank_mono h
  have := Cuts.rank U S
  have := Cuts.rank (U.map f) T
  have := finrank_map_add_finrank_inf_ker U f
  have := finrank_map_add_finrank_inf_ker (Cuts.sides U S) f
  have := Submodule.finrank_mono
    (show Cuts.sides U S ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker f from inf_le_inf le le_rfl)
  linarith!

variable [Fintype C] {r : C → Fin 3 → E}

theorem labels (h : Apart r Finset.univ) :
    ∃ a : E → C ⊕ E, (∀ i, Block.fiber a (.inl i) = Set.range (r i)) ∧
      ∀ e, Block.fiber a (.inr e) ⊆ {e} := by
  let a (e : E) : C ⊕ E := if he : ∃ i, e ∈ Set.range (r i)
    then .inl he.choose else .inr e
  refine ⟨a,?_,?_⟩
  · intro i
    ext e
    change a e = Sum.inl i ↔ _
    unfold a
    split
    · rename_i he
      constructor
      · intro eq
        exact Sum.inl.inj eq ▸ he.choose_spec
      intro hi
      apply congrArg Sum.inl
      by_contra ne
      exact Set.disjoint_left.mp (h.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) ne)
        he.choose_spec hi
    rename_i he
    exact iff_of_false (by simp) (fun hx ↦ he ⟨_,hx⟩)
  intro i e he
  change a e = Sum.inr i at he
  unfold a at he
  split at he
  · contradiction
  exact Sum.inr.inj he

variable [Fintype E]

theorem turnWidth (h : Apart r Finset.univ) (free : Free U r Finset.univ) :
    branchWidth (U.map (turn r Finset.univ)) ≤ 3 + 3*branchWidth U := by
  obtain ⟨a,tri,single⟩ := labels h
  have size : Bound a 3 := by
    rintro (i|e)
    · rw [tri]
      rw [Set.ncard_range_of_injective (h.1 i (Finset.mem_univ _))]
      simp
    exact (Set.ncard_le_ncard (single e)).trans (by simp)
  have con : Consistent a (dual U) := by
    apply triangles
    rintro (i|e)
    · refine .inr ⟨r i,h.1 i (Finset.mem_univ _),(tri i).symm,?_⟩
      intro x hx
      rw [← shift_dot (h.1 i (Finset.mem_univ _))]
      exact mem_dual.mp hx _ (free i (Finset.mem_univ _))
    exact .inl (fun _ hi _ hj ↦ (show _ = e from single e hi).trans (show _ = e from single e hj).symm)
  have side (B : Set (C ⊕ E)) :
      (Pair.onSet U (a ⁻¹' B)).map (turn r Finset.univ) ≤
        Pair.onSet (U.map (turn r Finset.univ)) (a ⁻¹' B) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨mem,supp⟩ := Pair.mem_onSet.mp hx
    refine Pair.mem_onSet.mpr ⟨⟨_,mem,rfl⟩,?_⟩
    intro e he
    by_contra out
    apply he
    have zero : x e = 0 := by_contra fun ne ↦ out (supp ne)
    by_cases occurs : ∃ i, e ∈ Set.range (r i)
    · obtain ⟨i,j,rfl⟩ := occurs
      have eq (k) : a (r i k) = Sum.inl i :=
        show r i k ∈ Block.fiber a (.inl i) by rw [tri]; exact Set.mem_range_self _
      have z (k) : x (r i k) = 0 := by
        by_contra ne
        exact out (show a (r i j) ∈ B by rw [eq,← eq k]; exact supp ne)
      rw [h.turn_link (Finset.mem_univ i),Device.parity,z,z,z,z,zero_add,zero_add,zero_add]
    rw [turn_off x e (fun i _ hi ↦ occurs ⟨i,hi⟩),zero]
  rw [← branchWidth_dual U]
  refine transfer _ _ a a 3 size ?_ con
  intro B
  rw [cutOrder_dual]
  refine mapOrder _ _ ?_
  rw [Cuts.sides,Cuts.sides,Submodule.map_sup,← Set.preimage_compl]
  exact sup_le_sup (side _) (side _)

variable [Fintype M]

theorem injectiveWidth (U : Space E) {l : M → E} (inj : Injective l) :
    branchWidth (copies U l) ≤ branchWidth U := by
  let e := Equiv.ofInjective l inj
  have eq : copies (project U (Set.range l)) e = copies U l := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (branchWidth_copies_le e _).trans (branchWidth_project_le _ _)

theorem minorWidth (U : Space E) {l : M → E} {P : Set E}
    (inj : Injective l) (dis : Disjoint P (Set.range l)) :
    branchWidth (copies (Block.center U P) l) ≤ branchWidth U := by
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
  exact (injectiveWidth _ ip).trans (branchWidth_section_le _ _)

theorem imageWidth (fr : Frame t s Y f) (real : Realizes Y f U) :
    branchWidth (U.map f) ≤ 3 + 3*branchWidth U := by
  obtain ⟨I,_,r,P,l,apart,even,inj,dis,eq⟩ := extract _ _ _ _ fr U real
  have le := minorWidth U inj dis
  rw [eq] at le
  have bound := turnWidth apart (apart.free_comap (U.map f))
  rw [even.map_comap_turn] at bound
  exact bound.trans (by gcongr)

end GroupOptimization.GeneralDeltaIP.Paper.S3.WallWidth
