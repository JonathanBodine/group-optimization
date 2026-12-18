module

import GroupOptimization.CongruencySubmodular.Lemmas.TransversalsOfPositiveSets
public import GroupOptimization.Local.Basic
public import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Small supports for sums and short zero-sum subsequences

The existence conclusion of Lemma 3.5, including the form with a prescribed seed used in the
proof of Lemma C.2. Unlike the translated supports for quotient feasibility, the bound here
depends on the size of the actual sumset. Every summand contains zero.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical Pointwise

variable {G ι : Type*} [AddCommGroup G]

/-- Additive periods of a finite set. -/
def periods (D : Finset G) : AddSubgroup G := AddAction.stabilizer G D

theorem mem_periods {D : Finset G} {a : G} :
    a ∈ periods D ↔ ∀ ⦃b⦄, b ∈ D → a + b ∈ D :=
  AddAction.mem_stabilizer_finset'

section Sumset

variable [Fintype G] {A : ι → Finset G} {I J B : Finset ι}

/-- Sums with one summand drawn independently from each active set. -/
def sums (A : ι → Finset G) (J : Finset ι) : Finset G :=
  univ.filter fun g ↦ ∃ a : ι → G, (∀ j ∈ J, a j ∈ A j) ∧ ∑ j ∈ J, a j = g

@[simp] theorem mem_sums {g : G} :
    g ∈ sums A J ↔ ∃ a : ι → G, (∀ j ∈ J, a j ∈ A j) ∧ ∑ j ∈ J, a j = g := by
  simp [sums]

theorem zero_mem_sums (h : ∀ j ∈ J, 0 ∈ A j) : 0 ∈ sums A J :=
  mem_sums.mpr ⟨fun _ ↦ 0, h, by simp⟩

theorem sums_mono (h : ∀ j ∈ J, 0 ∈ A j) (hI : I ⊆ J) : sums A I ⊆ sums A J := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := mem_sums.mp hg
  let b (i : ι) := if i ∈ I then a i else 0
  refine mem_sums.mpr ⟨b, fun j hj ↦ ?_, ?_⟩
  · by_cases hi : j ∈ I
    · simpa [b, hi] using ha j hi
    · simpa [b, hi] using h j hj
  rw [← sum_subset hI (f := b) (fun j _ hj ↦ by simp [b, hj])]
  exact sum_congr rfl fun j hj ↦ by simp [b, hj]

theorem mem_sums_singleton {i : ι} {a : G} (ha : a ∈ A i) : a ∈ sums A {i} :=
  mem_sums.mpr ⟨fun _ ↦ a, by simpa using ha, by simp⟩

theorem add_mem_sums_insert [DecidableEq ι] {i : ι} {a g : G}
    (hi : i ∉ I) (ha : a ∈ A i) (hg : g ∈ sums A I) : a + g ∈ sums A (insert i I) := by
  obtain ⟨b, hb, rfl⟩ := mem_sums.mp hg
  let c (j : ι) := if j = i then a else b j
  refine mem_sums.mpr ⟨c, fun j hj ↦ ?_, ?_⟩
  · rcases mem_insert.mp hj with rfl | hj
    · simpa [c] using ha
    · simpa [c, ne_of_mem_of_not_mem hj hi] using hb j hj
  rw [sum_insert hi]
  congr 1
  · simp [c]
  exact sum_congr rfl fun j hj ↦ by simp [c, ne_of_mem_of_not_mem hj hi]

open GroupOptimization.CongruencySubmodular

/-- An indexed scan records occurrences, even when two tables have identical gains. -/
private theorem scan {H : Type} [AddCommGroup H] [Fintype H] (q : G ≃+ H)
    (A : ι → Finset G) (B J : Finset ι) (hb : B ⊆ J)
    (hc : B.card ≤ 1) (hsize : B.card + 1 ≤ (sums A B).card) (h0 : ∀ j ∈ B, 0 ∈ A j) :
    let F := fun i ↦ (A i).image q
    ∃ l : List ι, l.toFinset = J ∧ sumset (l.map F) = (sums A J).image q ∧
      ∃ I ⊆ J, B ⊆ I ∧ I.card = (greedySelection (l.map F)).1.length ∧
        (sums A I).image q = sumset (greedySelection (l.map F)).1 ∧
        ∀ j ∈ J, j ∉ I → F j ∈ (greedySelection (l.map F)).2 := by
  intro F
  have add (I : Finset ι) (j : ι) (hj : j ∉ I) :
      (sums A (insert j I)).image q = (sums A I).image q + F j := by
    ext g
    constructor
    · intro hg
      obtain ⟨_,hm,rfl⟩ := mem_image.mp hg
      obtain ⟨f,hf,rfl⟩ := mem_sums.mp hm
      rw [sum_insert hj, map_add,add_comm (q (f j))]
      exact mem_add.mpr ⟨_,mem_image_of_mem _ (mem_sums.mpr
        ⟨f,fun i hi ↦ hf i (mem_insert_of_mem hi),rfl⟩),_,
        mem_image_of_mem _ (hf _ (mem_insert_self ..)), rfl⟩
    · intro hg
      obtain ⟨_,hi,_,ha,rfl⟩ := mem_add.mp hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨a,hm,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨_,add_mem_sums_insert hj hm hx,by rw [map_add,add_comm]⟩
  have empty : (sums A ∅).image q = {0} := by ext; simp [sums,eq_comm]
  induction J using Finset.strongInductionOn with
  | _ J ih =>
   by_cases hbj : J ⊆ B
   · obtain rfl := Subset.antisymm hb hbj
     rcases B.eq_empty_or_nonempty with rfl|⟨i,hi⟩
     · exact ⟨[],rfl,empty.symm,∅,Subset.rfl,Subset.rfl,rfl,empty,by simp⟩
     have hi' : B = {i} := eq_singleton_iff_unique_mem.mpr
       ⟨hi,fun _ hj ↦ card_le_one.mp hc _ hj _ hi⟩
     subst B
     have z : ({0} : Finset H) + F i = F i := zero_add _
     have he : (sums A {i}).image q = F i := by
       rw [show ({i} : Finset ι) = insert i ∅ from rfl, add _ _ (by simp),empty,z]
     have hz : 0 ∈ F i := by
       rw [← he]
       exact mem_image.mpr ⟨0,zero_mem_sums h0,map_zero _⟩
     have inc : ({0} : Finset H) ⊂ F i := by
       refine ⟨singleton_subset_iff.mpr hz,fun h ↦ ?_⟩
       have le := card_le_card h
       rw [← he,card_image_of_injective _ q.injective] at le
       simp at hsize le
       omega
     exact ⟨[i],by simp,by simp [sumset,he,z],{i},Subset.rfl,Subset.rfl,
       by simp [greedySelection,sumset,z,inc],by simp [greedySelection,sumset,z,inc,he],by simp⟩
   · obtain ⟨j,hj,hjB⟩ := not_subset.mp hbj
     have ih := ih (J.erase j) (erase_ssubset hj) (subset_erase.mpr ⟨hb,hjB⟩)
     rw [← insert_erase hj]
     have hj : j ∉ J.erase j := by simp
     generalize J.erase j = K at ih hj ⊢
     obtain ⟨l,hl,hs,I,hI,hb,hn,he,hd⟩ := ih
     refine ⟨l ++ [j],by simp [hl],?_,?_⟩
     · rw [List.map_append,List.map_singleton,add _ _ hj,← hs]
       simp [sumset]
     rw [List.map_append,List.map_singleton,greedyStep]
     obtain ⟨k,d,eq⟩ : ∃ k d, greedySelection (l.map F) = (k,d) := ⟨_,_,rfl⟩
     rw [eq] at hn he hd ⊢
     dsimp only at hn he hd ⊢
     split
     · have hji : j ∉ I := fun h ↦ hj (hI h)
       refine ⟨insert j I,insert_subset_insert j hI,hb.trans (subset_insert ..),
         by simp [card_insert_of_notMem hji,hn],?_,?_⟩
       · rw [add _ _ hji,he]; simp [sumset]
       · intro i hi hi'
         simp only [mem_insert,not_or] at hi hi'
         exact hd i (hi.resolve_left hi'.1) hi'.2
     · refine ⟨I,hI.trans (subset_insert ..),hb,hn,he,?_⟩
       intro i hi hi'
       rcases mem_insert.mp hi with rfl|hi
       · simp
       · exact List.mem_append_left _ (hd i hi hi')
 
/-- Apply Lemma 3.5 after putting the marked table first. -/
theorem select_marked_summands (h : ∀ j ∈ J, 0 ∈ A j) (hb : B ⊆ J) (hc : B.card ≤ 1)
    (hsize : B.card + 1 ≤ (sums A B).card) :
    ∃ I ⊆ J, B ⊆ I ∧ I.card + 1 ≤ (sums A J).card ∧ sums A I = sums A J ∧
      ∀ j ∈ J, j ∉ I → ∀ a ∈ A j, a ∈ periods (sums A J) := by
  let : Small.{0} G := small_of_injective (Fintype.equivFin G).injective
  let q := (Shrink.addEquiv.{0} (α := G)).symm
  let F := fun j ↦ (A j).image q
  obtain ⟨l,hl,hs,I,hi,hw,hn,he,hd⟩ := scan q A B J hb hc hsize (fun i hi ↦ h _ (hb hi))
  have hz : ∀ C ∈ l.map F, 0 ∈ C := by
    intro C hC
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hC
    exact mem_image.mpr ⟨0,h j (by rw [← hl]; simpa using hj),map_zero _⟩
  obtain ⟨bound,eq,discarded⟩ := greedySelectionOfSummands _ _ hz
  change sumset (l.map F) = _ at hs
  rw [hs,card_image_of_injective _ q.injective] at bound
  rw [hs] at eq discarded
  have hp := card_pos.mpr (show (sums A J).Nonempty from ⟨0,zero_mem_sums h⟩)
  refine ⟨I,hi,hw,by rw [hn]; exact Nat.succ_le_of_lt (lt_of_le_of_lt bound (by omega)),?_,?_⟩
  · exact (image_injective q.injective) (he.trans eq)
  intro j hj hj' a ha
  have per := discarded _ (hd j hj hj') _ (mem_image_of_mem _ ha)
  refine mem_periods.mpr fun b hb ↦ ?_
  have hh := AddAction.mem_stabilizer_finset'.mp per (mem_image_of_mem q hb)
  change q a + q b ∈ _ at hh
  rw [← map_add] at hh
  obtain ⟨x,hx,eq⟩ := mem_image.mp hh
  rwa [← q.injective eq]

end Sumset

section SubsetSums

variable {a : ι → G} {I : Finset ι}

/-- All sums of sublists, with equal labels at distinct indices treated independently. -/
def changes (a : ι → G) (I : Finset ι) : Finset G :=
  I.powerset.image fun B ↦ ∑ i ∈ B, a i

@[simp] theorem mem_changes {b : G} :
    b ∈ changes a I ↔ ∃ B ⊆ I, ∑ i ∈ B, a i = b := by
  simp [changes]

theorem zero_mem_changes : 0 ∈ changes a I :=
  mem_changes.mpr ⟨∅, empty_subset _, sum_empty⟩

/-- If no nonempty sublist sums to zero, each additional entry gains at least one
new sum. This proves the prefix-sums estimate without choosing an ordering. -/
theorem card_changes (h : ∀ B ⊆ I, B.Nonempty → ∑ i ∈ B, a i ≠ 0) :
    I.card + 1 ≤ (changes a I).card := by
  induction I using Finset.induction_on with
  | empty => simp [changes]
  | @insert j I hj ih =>
    have hcard := ih fun B hb ↦ h B (hb.trans (subset_insert ..))
    let f (b : G) := a j + b
    have hsub : (changes a I).image f ⊂ changes a (insert j I) := by
      constructor
      · intro g hg
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
        obtain ⟨B, hBi, rfl⟩ := mem_changes.mp hb
        exact mem_changes.mpr ⟨insert j B, insert_subset_insert j hBi,
          sum_insert (fun h ↦ hj (hBi h))⟩
      intro hb
      obtain ⟨b, hb, heq⟩ := mem_image.mp (hb zero_mem_changes)
      obtain ⟨B, hBi, rfl⟩ := mem_changes.mp hb
      exact h (insert j B) (insert_subset_insert j hBi) (insert_nonempty _ _)
        ((sum_insert (fun h ↦ hj (hBi h))).trans heq)
    have hlt := card_lt_card hsub
    rw [card_image_of_injective _ (add_right_injective _)] at hlt
    rw [card_insert_of_notMem hj]
    omega

theorem short_zero_sum [Fintype G] (a : ι → G) (h : Fintype.card G ≤ I.card) :
    ∃ B ⊆ I, B.Nonempty ∧ B.card ≤ Fintype.card G ∧ ∑ i ∈ B, a i = 0 := by
  obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq h
  by_contra! hf
  have hg := card_changes (a := a) (I := T)
    (fun B hb hn ↦ hf B (hb.trans ht) hn ((card_le_card hb).trans hcard.le))
  exact Nat.not_succ_le_self (Fintype.card G) (by simpa [hcard] using hg.trans (card_le_univ _))

end SubsetSums

end GroupOptimization.Positive.Local
