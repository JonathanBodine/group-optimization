import GeneralDeltaChallenges.InterpolationCover
import GeneralDeltaIP.RepairTransport.Results

/-! # Separated rows and bases of their approximants -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Function Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {D : Set J} {C : Set I} {k : ℕ}

/-- Rows at distance more than four require distinct approximants. -/
private theorem far_card (sep : far f C D) (low : cost f D C k) : D.ncard ≤ 2^k := by
  obtain ⟨V,rank,near⟩ := low
  choose v mem close using fun i : D ↦ near i i.property
  let g : D → V := fun i ↦ ⟨v i,mem i⟩
  have inj : Injective g := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have same : v i = v j := congrArg Subtype.val eq
    have bound := (size_sub C _ _).trans (Nat.add_le_add (close i) (close j))
    rw [same,sub_sub_sub_cancel_right] at bound
    exact (sep i i.property j j.property ne).not_ge bound
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective g inj).trans
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  exact Nat.pow_le_pow_right (by decide) rank

theorem farOrCover : FarOrCover := by
  intro I J _ _ f D C k
  let F := {R | R ⊆ D ∧ far f C R}
  have empty : ∅ ∈ F := ⟨Set.empty_subset _,by simp [far]⟩
  obtain ⟨R,⟨sub,sep⟩,best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_,empty⟩
  by_cases small : R.ncard ≤ 2^k
  · right
    refine ⟨insert 0 (f '' R),Set.mem_insert _ _,?_,?_⟩
    · exact (Set.ncard_insert_le ..).trans (Nat.add_le_add_right
        (le_trans Set.ncard_image_le small) _)
    intro i hi
    by_cases hit : i ∈ R
    · exact ⟨_,Set.mem_insert_of_mem _ ⟨i,hit,rfl⟩,by simp [size]⟩
    by_contra miss
    have gap (j) (hj : j ∈ R) : 4 < size C (f i - f j) :=
      lt_of_not_ge fun h ↦ miss ⟨_,Set.mem_insert_of_mem _ ⟨j,hj,rfl⟩,h⟩
    have bigger : insert i R ∈ F := by
      refine ⟨Set.insert_subset hi sub,?_⟩
      rintro a (rfl|ha) b (rfl|hb) ne
      · exact (ne rfl).elim
      · exact gap b hb
      · have eq : support (f a - f b) = support (f b - f a) := by
          ext t
          simp [sub_eq_zero,ne_comm]
        unfold size
        rw [eq]
        exact gap a ha
      exact sep a ha b hb ne
    have le := best _ bigger
    rw [Set.ncard_insert_of_notMem hit] at le
    exact (Nat.lt_irrefl _) le
  obtain ⟨T,inside,count⟩ := Set.exists_subset_card_eq
    (show 2^k+1 ≤ R.ncard from lt_of_not_ge small)
  have sepT : far f C T := fun i hi j hj ↦ sep i (inside hi) j (inside hj)
  exact .inl ⟨T,inside.trans sub,count.le,fun ok ↦
    (Nat.lt_irrefl _) (count.symm.le.trans (far_card sepT ok))⟩

private theorem changes_bound {v w : Fin k → Bits I}
    (small : ∀ i, size Set.univ (v i - w i) ≤ 6) : (changes v w).ncard ≤ 6*k := by
  let P (i) := (support (v i - w i)).toFinset
  have card (i) (_ : i ∈ Finset.univ) : (P i).card ≤ 6 := by
    unfold P
    rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    simpa only [size,Set.inter_univ] using small i
  have sub : changes v w ⊆ (↑(Finset.univ.biUnion P) : Set I) := by
    rintro j ⟨i,ne⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Set.mem_toFinset.mpr (sub_ne_zero.mpr ne)⟩
  apply (Set.ncard_le_ncard sub).trans
  rw [Set.ncard_coe_finset]
  simpa only [Finset.card_univ,Fintype.card_fin,mul_comm] using
    Finset.card_biUnion_le_card_mul Finset.univ P 6 card

theorem coverBasis : CoverBasis := by
  rintro I J _ _ f D k F zero cover ⟨V,rank,fit⟩
  choose x mem close using fun i : D ↦ fit i i.property
  choose y inside near using fun i : D ↦ cover i i.property
  -- Select a basis among the approximants, and embed it into k positions.
  obtain ⟨K,g,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) x
  let _ : Finite K := Finite.of_injective g inj
  let _ := Fintype.ofFinite K
  have sub : Submodule.span (ZMod 2) (Set.range x) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  obtain ⟨p⟩ : Nonempty (K ↪ Fin k) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← finrank_span_eq_card ind,span]
    exact (Submodule.finrank_mono sub).trans rank
  let v := extend p (y ∘ g) (0 : Fin k → Bits I)
  let w := extend p (x ∘ g) (0 : Fin k → Bits I)
  have pad (i) (off : i ∉ Set.range p) : v i = 0 ∧ w i = 0 :=
    ⟨extend_apply' _ _ _ off,extend_apply' _ _ _ off⟩
  refine ⟨v,w,?_,changes_bound ?_,?_⟩
  · intro i
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show v (p j) = y (g j) from p.injective.extend_apply _ _ _]
      exact inside _
    rwa [(pad i hit).1]
  · intro i
    by_cases hit : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hit
      rw [show v (p j) = y (g j) from p.injective.extend_apply _ _ _,
        show w (p j) = x (g j) from p.injective.extend_apply _ _ _]
      have bound := (size_sub Set.univ _ _).trans (Nat.add_le_add (close (g j)) (near (g j)))
      rwa [sub_sub_sub_cancel_left] at bound
    simp [(pad i hit).1,(pad i hit).2,size]
  have all : Submodule.span (ZMod 2) (Set.range x) ≤ codes w := by
    rw [← span]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,p.injective.extend_apply _ _ _⟩
  intro i hi
  exact ⟨x ⟨i,hi⟩,all (Submodule.subset_span (Set.mem_range_self _)),close ⟨i,hi⟩⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
