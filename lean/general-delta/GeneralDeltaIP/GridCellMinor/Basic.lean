import GeneralDeltaChallenges.GridBiclique
import GeneralDeltaIP.GridInvisible.Results

/-! # Clearing nonincident components by pinning outside the chosen cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {K I Y J C D : Set E} {e : E}
    {P Q A B : Set (Set E)} {M : E → Set E}

omit [Fintype E] in
theorem varies.proper (v : varies M C e) : ProperPart (C ∩ M e) C := by
  obtain ⟨x,xc,xm⟩ := v.2
  exact ⟨⟨Set.inter_subset_left,fun sub ↦ xm (sub xc).2⟩,v.1⟩

omit [Fintype E] in
theorem all_or_none (no : ¬ varies M C e) (sub : C ⊆ K) :
    (K ∩ M e) ∩ C = ∅ ∨ C ⊆ K ∩ M e := by
  rcases (C ∩ M e).eq_empty_or_nonempty with empty|ne
  · left
    exact Set.eq_empty_of_forall_notMem fun _ h ↦
      empty.subset ⟨h.2,h.1.2⟩
  exact Or.inr fun i hi ↦ ⟨sub hi,by_contra fun miss ↦ no ⟨ne,i,hi,miss⟩⟩

theorem cellMinor_of_slice (slice : SliceCircuits) (remove : RemoveWhole) : CellMinor := by
  intro E _ U P Q A B M I W dir sub desc choice
  let L := W '' (A ∪ B)
  let K := ⋃₀ L
  let J := (⋃₀ P) \ K
  obtain ⟨inj,inside,_,res⟩ := slice U P (A ∪ B) W dir (choice.sub.trans sub) choice.cells
  have sep : Disjoint (W '' A) (W '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨C,c,rfl⟩ ⟨D,d,eq⟩
    exact Set.disjoint_left.mp choice.sep c ((inj (.inr d) (.inl c) eq) ▸ d)
  refine ⟨J,⟨sep,by rwa [← Set.image_union],?_⟩,(inj.mono Set.subset_union_left).ncard_image,
    (inj.mono Set.subset_union_right).ncard_image⟩
  rw [← Set.image_union]
  rintro _ ⟨C,c,rfl⟩ _ ⟨D,d,rfl⟩
  obtain ⟨e,he,first,last,rest⟩ := choice.edges C c D d
  have dep : Dep (center U J) (insert e (K ∩ M e)) := desc.pin_mask K he
  have outside : e ∉ K := fun m ↦ (desc e he).1 (inside m)
  have wc : W C ∈ L := Set.mem_image_of_mem W (show C ∈ A ∪ B from .inl c)
  have wd : W D ∈ L := Set.mem_image_of_mem W (show D ∈ A ∪ B from .inr d)
  have clean : Dep (center U J) (insert e ((K ∩ M e) ∩ (W C ∪ W D))) := by
    refine remove _ L _ _ _ _ res Set.inter_subset_left outside wc wd dep ?_
    rintro _ ⟨T,t,rfl⟩ nc nd
    exact all_or_none (rest T t (fun eq ↦ nc (congrArg W eq)) (fun eq ↦ nd (congrArg W eq)))
      (Set.subset_sUnion_of_mem (Set.mem_image_of_mem W t))
  have keep : W C ∪ W D ⊆ K :=
    Set.union_subset (Set.subset_sUnion_of_mem wc) (Set.subset_sUnion_of_mem wd)
  refine ⟨e,outside,_,_,first.proper,last.proper,?_⟩
  rwa [Set.inter_comm _ (W C ∪ W D),← Set.inter_assoc,
    Set.inter_eq_left.mpr keep,Set.union_inter_distrib_right] at clean

end GroupOptimization.GeneralDeltaIP.Grid
