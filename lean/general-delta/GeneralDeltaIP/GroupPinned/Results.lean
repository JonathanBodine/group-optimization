import GeneralDeltaChallenges.RelationCut
import GeneralDeltaIP.GroupBlocks.Results
import GeneralDeltaIP.GroupRead.Results

/-! # Two parities per group determine the pinned mark image

Keep each group parity and one side of its complementary pair, if present.
A mark word annihilated by these tests lifts into the grouped section.
Stability and the pins then make this lift vanish on all pinned positions,
and isolation forces it to vanish everywhere.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Function Block Wing

namespace PinnedRank

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    {T L : Rel E M} {g : M → I} {s r : ℕ} {C : Space I} {D : Set E}

theorem choose_side (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ) (i : I) :
    ∃ F : Set M, ∀ z : Bits M, collapse g z = 0 → parity F z = 0 →
      ∀ d e G, Literal L g d i G → Literal L g e i (fiber g i \ G) → parity G z = 0 := by
  by_cases pair : ∃ d e F, Literal L g d i F ∧ Literal L g e i (fiber g i \ F)
  · obtain ⟨d,e,F,hf,hc⟩ := pair
    refine ⟨F,fun z zero pin u v G hg hk ↦ ?_⟩
    rcases Literal.complementary even mx grp all hf hc hg hk with rfl | eq
    · exact pin
    rw [eq,parity_diff hf.1.2.1,pin,add_zero]
    exact congrFun zero i
  exact ⟨∅,fun _ _ _ d e F hf hc ↦ (pair ⟨d,e,F,hf,hc⟩).elim⟩

theorem detects (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (stable : Stable T L g D) (iso : Isolates T D (pureSet L g))
    (z : Bits M) (hz : z ∈ attainable T D) (zero : collapse g z = 0)
    (tests : ∀ i d e G, Literal L g d i G → Literal L g e i (fiber g i \ G) →
      parity G z = 0) : z = 0 := by
  obtain ⟨y,hy,eq⟩ := hz
  obtain ⟨x,hx,hz⟩ := grp.lift (z := z) (by rw [all]; exact Set.subset_univ _)
    (zero.symm ▸ C.zero_mem)
  have code : codeMap E g x = 0 := (congrArg (collapse g) hz).trans zero
  have pin : x ∈ pinned T D := by
    refine mem_center_iff.mpr ⟨grp.le hx,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    rcases readLaws T L s r g C d even mx grp all with pure|⟨i,G,lit⟩
    · exact pure x hx code
    rw [lit.2 x hx,hz]
    by_cases comp : ∃ e, Literal L g e i (fiber g i \ G)
    · obtain ⟨e,he⟩ := comp
      exact tests i d e G lit he
    have weaker : y ∈ pinned T (D ∩ rest L) := by
      refine mem_center_iff.mpr ⟨hy.1,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact (mem_center_iff.mp hy).2 _ ⟨u,hu.1,rfl⟩
    have residualZero := stable d hd i G lit comp y weaker
    rw [residual_apply,(mem_center_iff.mp hy).2 _ ⟨d,hd,rfl⟩,zero_add,eq] at residualZero
    exact residualZero
  have vanish := iso x pin (fun d hd ↦ hd.1 x hx code)
  rw [← hz,vanish,map_zero]

end PinnedRank

theorem pinnedRank : PinnedRank := by
  intro E M I _ _ _ T L s r g C even mx grp all D _ stable iso
  choose F test using PinnedRank.choose_side even mx grp all
  let read : Bits M →ₗ[ZMod 2] Bits I × Bits I :=
    (collapse g).prod (LinearMap.pi fun i ↦ parity (F i))
  let f := read.domRestrict (attainable T D)
  have inj : Injective f := by
    intro x y eq
    have zero : f (x-y) = 0 := by rw [map_sub,eq,sub_self]
    have group : collapse g (x-y).val = 0 := congrArg Prod.fst zero
    have sides (i) : parity (F i) (x-y).val = 0 := congrFun (congrArg Prod.snd zero) i
    apply sub_eq_zero.mp
    exact Subtype.ext (PinnedRank.detects even mx grp all stable iso _ (x-y).property
      group (fun i ↦ test i _ group (sides i)))
  have le := (LinearMap.range f).finrank_le
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_pi,grp.count] at le
  rwa [two_mul]

end GroupOptimization.GeneralDeltaIP.Relations
