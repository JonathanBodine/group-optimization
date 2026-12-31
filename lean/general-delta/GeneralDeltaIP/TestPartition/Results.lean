import GeneralDeltaChallenges.RelationLists
import GeneralDeltaIP.GroupBlocks.Results
import GeneralDeltaIP.GroupTriple.Results

/-! # Complementary pairs of distinct tested subsets -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block Function Finset
open scoped Classical

variable {E M I : Type} [Fintype M] {L : Rel E M} {D Z : Set E}
    {P : E → Set M} {g : M → I} {i : I} {F : Set M}

private theorem literal_of_mem (valid : Valid L g D Z P)
    (mem : F ∈ P '' D) (sub : F ⊆ fiber g i) :
    ∃ d ∈ D, P d = F ∧ Literal L g d i F := by
  obtain ⟨d,hd,rfl⟩ := mem
  obtain ⟨k,lit⟩ := valid.2 d hd
  obtain ⟨a,ha⟩ := lit.1.1
  have ik : i = k := (show g a = i from sub ha).symm.trans (lit.1.2.1 ha)
  exact ⟨d,hd,rfl,ik.symm ▸ lit⟩

private theorem complement (valid : Valid L g D Z P) (paired : Paired g D P)
    (mem : F ∈ P '' D) (prop : proper g i F) :
    ∃ e ∈ D, P e = fiber g i \ F ∧ Literal L g e i (fiber g i \ F) := by
  obtain ⟨d,hd,rfl⟩ := mem
  obtain ⟨e,he,eq⟩ := paired _ hd i prop
  exact literal_of_mem valid ⟨e,he,eq⟩ Set.sdiff_subset

theorem partitions : Partitions := by
  intro E M I _ _ _ T L s r g C D Z P even mx grp all valid paired
  let J := ↥(P '' D)
  have pick (F : J) : ∃ i, proper g i F.val := by
    obtain ⟨d,hd,eq⟩ := F.property
    obtain ⟨i,lit⟩ := valid.2 d hd
    exact ⟨i,eq ▸ lit.1⟩
  choose owner prop using pick
  have lit (F : J) := literal_of_mem valid F.property (prop F).2.1
  have comp (F : J) := complement valid paired F.property (prop F)
  have same (F G : J) (eq : owner G = owner F) :
      G = F ∨ G.val = fiber g (owner F) \ F.val := by
    obtain ⟨d,_,_,hd⟩ := lit F
    obtain ⟨e,_,_,he⟩ := comp F
    obtain ⟨u,_,_,hu⟩ := lit G
    obtain ⟨v,_,_,hv⟩ := comp G
    rw [eq] at hu hv
    exact (Literal.complementary even mx grp all hd he hu hv).imp_left Subtype.ext
  have blocks : Blocks (Subtype.val : J → Set M) := by
    refine ⟨fun F ↦ (prop F).1,fun F G ne ↦ Set.disjoint_left.mpr ?_⟩
    intro a ha hb
    have eq : owner G = owner F :=
      (show g a = owner G from (prop G).2.1 hb).symm.trans ((prop F).2.1 ha)
    have other := (same F G eq).resolve_left ne.symm
    exact (show a ∈ fiber g (owner F) \ F.val from other ▸ hb).2 ha
  -- Each occupied group has exactly two distinct subsets.
  have two (F : J) : (univ.filter fun G ↦ owner G = owner F).card = 2 := by
    obtain ⟨e,he,eq,lit'⟩ := comp F
    let G : J := ⟨_,e,he,eq⟩
    have ne : F ≠ G := by
      obtain ⟨a,ha⟩ := (prop F).1
      intro h
      have ha' : a ∈ G.val := h ▸ ha
      exact (show a ∈ fiber g (owner F) \ F.val from ha').2 ha
    have go : owner G = owner F := by
      obtain ⟨a,ha⟩ := lit'.1.1
      exact (show g a = owner G from (prop G).2.1 ha).symm.trans ha.1
    refine card_eq_two.mpr ⟨F,G,ne,?_⟩
    ext H
    rw [mem_filter,and_iff_right (mem_univ _),mem_insert,mem_singleton]
    constructor
    · exact fun h ↦ (same F H h).imp_right Subtype.ext
    rintro (rfl|rfl)
    · rfl
    exact go
  have size : (P '' D).ncard = (univ : Finset J).card := by
    rw [card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  refine ⟨blocks,?_,?_⟩
  · have into : Set.MapsTo owner (univ : Finset J) (univ.image owner : Finset I) :=
      fun F h ↦ mem_image.mpr ⟨F,h,rfl⟩
    rw [size,card_eq_sum_card_fiberwise into]
    apply even_sum
    intro i hi
    obtain ⟨F,_,rfl⟩ := mem_image.mp hi
    rw [two]
    exact even_two
  intro large y more hit
  rw [size] at large
  have pos : 0 < (univ : Finset J).card := by omega
  obtain ⟨F,_⟩ := card_pos.mp pos
  obtain ⟨d,hd,eqd,ld⟩ := lit F
  obtain ⟨e,he,eqe,le⟩ := comp F
  have first := hit d hd
  have other := hit e he
  rw [eqd] at first
  rw [eqe] at other
  have constant (G : J) : owner G = owner F := by
    by_contra ne
    obtain ⟨u,hu,equ,lu⟩ := lit G
    have zero := noTriple T L s r g C y d _ _ even mx grp all more ld first
      e u _ _ (Ne.symm ne) le lu other
    rw [← equ,hit u hu] at zero
    exact one_ne_zero zero
  have eq : (univ.filter fun G ↦ owner G = owner F) = univ :=
    filter_true_of_mem fun G _ ↦ constant G
  rw [← eq,two] at large
  omega

end GroupOptimization.GeneralDeltaIP.Relations
