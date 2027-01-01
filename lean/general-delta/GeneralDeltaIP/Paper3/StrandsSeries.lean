import GeneralDeltaIP.Paper3.StrandsHomogeneous

/-!
# Whole series classes in homogeneous restrictions
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


variable {R L : Set (Set E)} {G : Set E}

theorem Homogeneous.sub (h : Homogeneous U.rk R) (inc : L ⊆ R) :
    Homogeneous U.rk L := by
  obtain ⟨ε,le,law⟩ := h.2.2
  refine ⟨fun C c ↦ h.1 C (inc c),fun C c D d ↦ h.2.1 C (inc c) D (inc d),ε,le,?_⟩
  intro X sub
  have eq : {C ∈ R | C ⊆ X} = {C ∈ L | C ⊆ X} := by
    refine Set.Subset.antisymm ?_ (fun _ m ↦ ⟨inc m.1,m.2⟩)
    rintro C ⟨c,all⟩
    obtain ⟨x,hx⟩ := h.1 C c
    obtain ⟨D,d,dx⟩ := sub (all hx)
    have same : C = D := by
      by_contra ne
      exact Set.disjoint_left.mp (h.2.1 C c D (inc d) ne) hx dx
    exact ⟨same.symm ▸ d,all⟩
  rw [← eq]
  exact law X (sub.trans (Set.sUnion_mono inc))

theorem whole_all (R : Set (Set E)) : whole R (⋃₀ R) = R :=
  Set.Subset.antisymm (fun _ h ↦ h.1) (fun _ h ↦ ⟨h,Set.subset_sUnion_of_mem h⟩)

theorem Homogeneous.nullity_bound (h : Homogeneous U.rk R) :
    R.ncard - 1 ≤ nullity U (⋃₀ R) := by
  obtain ⟨ε,le,law⟩ := h.2.2
  have eq : nullity U (⋃₀ R) = (whole R (⋃₀ R)).ncard - ε := law _ Set.Subset.rfl
  rw [whole_all] at eq
  omega

theorem dual_nullity (U : Rank E) (inc : X ⊆ G) :
    rk (dual U G) X + nullity U (G \ X) = nullity U G := by
  have a := dual_inside U inc
  have b := Set.ncard_sdiff_add_ncard_of_subset inc
  have := U.card G
  have := U.card (G \ X)
  unfold nullity
  omega

theorem Homogeneous.one (h : Homogeneous U.rk R) (big : 2 ≤ R.ncard)
    (c : C ∈ R) (inc : X ⊆ C) (ne : X.Nonempty) :
    rk (dual U (⋃₀ R)) X = 1 := by
  obtain ⟨ε,le,law⟩ := h.2.2
  have eq : whole R ((⋃₀ R) \ X) = R \ {C} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro B ⟨b,sub⟩
      refine ⟨b,?_⟩
      rintro (rfl : B = C)
      obtain ⟨e,he⟩ := ne
      exact (sub (inc he)).2 he
    rintro B ⟨b,off⟩
    exact ⟨b,fun i hi ↦ ⟨⟨B,b,hi⟩,fun hit ↦ Set.disjoint_left.mp (h.2.1 B b C c off) hi (inc hit)⟩⟩
  have a : nullity U (⋃₀ R) = (whole R (⋃₀ R)).ncard - ε := law _ Set.Subset.rfl
  have b : nullity U ((⋃₀ R) \ X) = (whole R ((⋃₀ R) \ X)).ncard - ε :=
    law _ Set.sdiff_subset
  rw [whole_all] at a
  rw [eq,Set.ncard_sdiff_singleton_of_mem c] at b
  have := dual_nullity U (inc.trans (Set.subset_sUnion_of_mem c))
  omega

theorem Homogeneous.two (h : Homogeneous U.rk R) (big : 3 ≤ R.ncard)
    (c : C ∈ R) (other : e ∈ (⋃₀ R) \ C) :
    2 ≤ rk (dual U (⋃₀ R)) (insert e C) := by
  obtain ⟨ε,le,law⟩ := h.2.2
  obtain ⟨B,b,be⟩ := other.1
  have off : B ∈ R \ {C} := ⟨b,fun eq ↦ other.2 ((show B = C from eq) ▸ be)⟩
  let X := insert e C
  have sub : whole R ((⋃₀ R) \ X) ⊆ (R \ {C}) \ {B} := by
    rintro D ⟨d,inc⟩
    refine ⟨⟨d,?_⟩,?_⟩
    · rintro (rfl : D = C)
      obtain ⟨x,hx⟩ := h.1 _ c
      exact (inc hx).2 (Set.mem_insert_of_mem _ hx)
    rintro (rfl : D = B)
    exact (inc be).2 (Set.mem_insert _ _)
  have count := Set.ncard_le_ncard sub
  rw [Set.ncard_sdiff_singleton_of_mem off,Set.ncard_sdiff_singleton_of_mem c] at count
  have a : nullity U (⋃₀ R) = (whole R (⋃₀ R)).ncard - ε := law _ Set.Subset.rfl
  have b' : nullity U ((⋃₀ R) \ X) = (whole R ((⋃₀ R) \ X)).ncard - ε :=
    law _ Set.sdiff_subset
  rw [whole_all] at a
  have := dual_nullity U (Set.insert_subset other.1 (Set.subset_sUnion_of_mem c))
  unfold X at *
  omega

theorem dual_mono (U : Rank E) (inc : S ⊆ G) (X : Set E) :
    rk (dual U S) X ≤ rk (dual U G) X := by
  rw [dual_restrict U inc]
  exact pin_le _ _ _

theorem cut_le_one (U : Rank E) (inc : X ⊆ G) (price : rk (dual U G) X ≤ 1) :
    cut U.rk G X ≤ 1 := by
  have := cut_dual_eq U inc
  have := U.card X
  omega

theorem Homogeneous.full (h : Homogeneous U.rk R) (big : 3 ≤ R.ncard)
    (inc : ⋃₀ R ⊆ G) (c : C ∈ R) (low : rk (dual U G) C ≤ 1) : FullSeries U.rk G C := by
  have sub := (Set.subset_sUnion_of_mem c).trans inc
  have ambient := dual_mono U inc
  have one := h.one (by omega) c Set.Subset.rfl (h.1 C c)
  have eq : rk (dual U G) C = 1 := le_antisymm low (one.symm.le.trans (ambient C))
  refine ⟨sub,eq,?_,?_⟩
  · intro e he
    have live := h.one (by omega) c (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty _)
    exact le_antisymm ((dual U G).one e) (live.symm.le.trans (ambient _))
  rintro e ⟨eg,off⟩ nonloop
  have up := (dual U G).insert_le e C
  change rk (dual U G) (insert e C) = 2
  refine le_antisymm (by omega) ?_
  by_cases mem : e ∈ ⋃₀ R
  · exact (h.two big c ⟨mem,off⟩).trans (ambient _)
  have down := (dual U (⋃₀ R)).one e
  have a := dual_restrict U inc
  have mono := (dual U G).gain C (Set.singleton_subset_iff.mpr
    (show e ∈ G \ ⋃₀ R from ⟨eg,mem⟩))
  have pin := pin_rank (dual U G) (G \ ⋃₀ R) C
  rw [← a,one,Set.union_comm C] at pin
  rw [Set.singleton_union] at mono
  change rk (dual U G) {e} = 1 at nonloop
  omega

theorem size_of_classes (U : Rank E) (R : Set (Set E)) (h : ∀ C ∈ R, U.rk C ≤ 1) :
    U.rk (⋃₀ R) ≤ R.ncard := by
  induction R, Set.toFinite R using Set.Finite.induction_on with
  | empty => simp
  | @insert C R off _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem off,Nat.add_comm]
    exact (U.add _ _).trans (Nat.add_le_add (h _ (Set.mem_insert _ _))
      (ih fun _ m ↦ h _ (Set.mem_insert_of_mem _ m)))

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
