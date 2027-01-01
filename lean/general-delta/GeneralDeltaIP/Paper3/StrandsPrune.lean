import GeneralDeltaIP.Paper3.StrandsSeries
import GeneralDeltaIP.Paper3.StrandsLink

/-!
# Pruning high-rank strands and retaining ambient series classes
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


variable {R : Set (Set E)} {G : Set E} {k d : ℕ}

theorem drop_eq (h : Homogeneous U.rk R) (c : C ∈ R) :
    ⋃₀ (R \ {C}) = (⋃₀ R) \ C := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨B,⟨b,off⟩,bx⟩
    exact ⟨⟨B,b,bx⟩,Set.disjoint_left.mp (h.2.1 B b C c off) bx⟩
  rintro x ⟨⟨B,b,bx⟩,off⟩
  exact ⟨B,⟨b,fun eq ↦ off ((show B = C from eq) ▸ bx)⟩,bx⟩

theorem remove_inside (sub : C ⊆ X) : (G \ C) \ (X \ C) = G \ X := by
  ext i
  have := @sub i
  simp only [Set.mem_sdiff]
  tauto

theorem drop_cut (h : Homogeneous U.rk R) (big : 3 ≤ R.ncard) (inc : ⋃₀ R ⊆ G)
    (c : C ∈ R) (bad : 1 < rk (dual U G) C) :
    cut U.rk (G \ C) (⋃₀ (R \ {C})) < cut U.rk G (⋃₀ R) := by
  have sub := Set.subset_sUnion_of_mem c
  have a := dual_inside U sub
  have b := dual_inside U (sub.trans inc)
  have one := h.one (by omega) c Set.Subset.rfl (h.1 C c)
  have hi := U.add_sdiff (G \ C) ((⋃₀ R) \ C)
  rw [remove_inside sub] at hi
  unfold cut
  rw [drop_eq h c,remove_inside sub]
  omega

theorem keep_strands (h : Homogeneous U.rk R) (inc : ⋃₀ R ⊆ G)
    (bound : cut U.rk G (⋃₀ R) ≤ k) (hd : 3 ≤ d) (size : d+k ≤ R.ncard) :
    ∃ L ⊆ R, L.ncard = d ∧
      ∀ C ∈ L, rk (dual U ((G \ ⋃₀ R) ∪ ⋃₀ L)) C ≤ 1 := by
  induction k using Nat.strong_induction_on generalizing R G with
  | ind k ih =>
    by_cases good : ∀ C ∈ R, rk (dual U G) C ≤ 1
    · obtain ⟨L,sub,eq⟩ := Set.exists_subset_card_eq (show d ≤ R.ncard by omega)
      have inc' := Set.union_subset (Set.sdiff_subset : G \ ⋃₀ R ⊆ G)
        ((Set.sUnion_mono sub).trans inc)
      exact ⟨L,sub,eq,fun C c ↦ (dual_mono U inc' _).trans (good C (sub c))⟩
    push Not at good
    obtain ⟨C,c,bad⟩ := good
    have lt := drop_cut h (by omega) inc c bad
    have sub : ⋃₀ (R \ {C}) ⊆ G \ C := by
      rw [drop_eq h c]
      exact fun _ m ↦ ⟨inc m.1,m.2⟩
    have eq : (G \ C) \ ⋃₀ (R \ {C}) = G \ ⋃₀ R := by
      rw [drop_eq h c,remove_inside (Set.subset_sUnion_of_mem c)]
    have smaller := (Set.sdiff_subset : R \ {C} ⊆ R)
    obtain ⟨L,sub',sz,low⟩ := ih _ (lt.trans_le bound) (h.sub smaller) sub le_rfl
      (by rw [Set.ncard_sdiff_singleton_of_mem c]; omega)
    rw [eq] at low
    exact ⟨L,sub'.trans smaller,sz,low⟩

theorem pruning : Pruning := by
  intro E _ M D k d hom cap hd size
  obtain ⟨L,sub,sz,low⟩ := keep_strands hom (Set.subset_univ _) cap hd size
  refine ⟨L,sub,sz,?_⟩
  intro G inc inside
  have sub' : G ⊆ (Set.univ \ ⋃₀ D) ∪ ⋃₀ L := by
    intro e he
    exact (inside he).imp_left (fun h ↦ ⟨Set.mem_univ _,h⟩)
  have price (C) (c : C ∈ L) : rk (dual M G) C ≤ 1 :=
    (dual_mono M sub' C).trans (low C c)
  have h := hom.sub sub
  constructor
  · have total := size_of_classes _ L price
    have lower := h.nullity_bound
    have eq := cut_dual_eq M inc
    have card := M.card (⋃₀ L)
    unfold nullity at lower
    omega
  intro C c
  exact ⟨h.full (by omega) inc c (price C c),
    cut_le_one M ((Set.subset_sUnion_of_mem c).trans inc) (price C c)⟩

end Strand

/-- Lemma 3.15, all three parts. -/
theorem gridExclusions : GridExclusions := by
  intro t q ht _
  exact ⟨Strand.linear_size ht,Strand.extraction ht,Strand.linking ht,Strand.pruning⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
