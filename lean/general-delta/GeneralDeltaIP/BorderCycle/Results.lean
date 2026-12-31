import GeneralDeltaChallenges.BorderCycle
import GeneralDeltaIP.Topological.Results

/-! # Cyclic successor sets and an ordering in their absence -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Function
open scoped Classical

theorem short : Short := by
  intro I _ r A live
  let family := {D | D ⊆ A ∧ successors r D}
  obtain ⟨D,⟨sub,hd⟩,least⟩ :=
    Set.exists_min_image family Set.ncard family.toFinite ⟨A,Set.Subset.rfl,live⟩
  exact ⟨D,sub,hd,fun E he ok ↦
    Set.eq_of_subset_of_ncard_le he (least E ⟨he.trans sub,ok⟩)⟩

variable {I : Type} {r : I → I → Prop} {D : Set I}

/-- A nonempty subset closed under a chosen successor already exhausts
the minimal set. -/
private theorem exhaustive (h : bottom r D) (f : D → D)
    (edge : ∀ i, r i.val (f i).val) (S : Set D) (some : S.Nonempty)
    (step : ∀ i ∈ S, f i ∈ S) : ∀ i : D, i ∈ S := by
  have eq : Subtype.val '' S = D := by
    apply h.2 _ (by rintro _ ⟨i,_,rfl⟩; exact i.property)
    refine ⟨some.image _,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,⟨f i,step i hi,rfl⟩,edge i⟩
  intro i
  obtain ⟨j,hj,same⟩ := eq.symm.subset i.property
  exact (show j = i from Subtype.ext same) ▸ hj

private theorem full [Fintype I] (h : bottom r D) (f : D → D)
    (edge : ∀ i, r i.val (f i).val) : Bijective f := by
  obtain ⟨x,hx⟩ := h.1.1
  have onto : Surjective f := exhaustive h f edge (Set.range f)
    ⟨_,Set.mem_range_self (⟨x,hx⟩ : D)⟩ (fun i _ ↦ Set.mem_range_self i)
  exact ⟨Finite.injective_iff_surjective.mpr onto,onto⟩

theorem uniqueNext : UniqueNext := by
  intro I _ r D h
  have choice (i : D) : ∃ j : D, r i.val j.val := by
    obtain ⟨j,hj,e⟩ := h.1.2 _ i.property
    exact ⟨⟨j,hj⟩,e⟩
  choose f edge using choice
  have perm := full h f edge
  refine ⟨Equiv.ofBijective f perm,fun i j ↦ ?_⟩
  change r i.val j.val ↔ j = f i
  refine ⟨fun e ↦ ?_,by rintro rfl; exact edge i⟩
  let g := fun k ↦ if k = i then j else f k
  have alt (k : D) : r k.val (g k).val := by
    by_cases eq : k = i
    · simpa [g,eq] using e
    simpa [g,eq] using edge k
  obtain ⟨k,rfl⟩ := perm.2 j
  by_cases eq : k = i
  · exact congrArg f eq
  exact (eq ((full h g alt).1 (by simp [g]))).elim

theorem period : Period := by
  intro I _ r D p h next
  obtain ⟨x,hx⟩ := h.1.1
  let orbit (j : Fin (Fintype.card D + 1)) := p^[j.val] ⟨x,hx⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt orbit
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨s,t,lt,same⟩ : ∃ s t, s < t ∧ orbit s = orbit t := by
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · exact ⟨i,j,hlt,eq⟩
    exact ⟨j,i,hgt,eq.symm⟩
  let k := t.val - s.val
  have pos : s.val < t.val := lt
  have bound : k ≤ D.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ t.isLt)
  have fixed : p^[k] (orbit s) = orbit s := by
    conv_rhs => rw [same]
    unfold orbit
    rw [← iterate_add_apply,show k + s.val = t.val from Nat.sub_add_cancel pos.le]
  refine ⟨k,Nat.sub_pos_of_lt pos,bound,?_⟩
  apply exhaustive h p (fun i ↦ (next i _).mpr rfl) {i | p^[k] i = i} ⟨_,fixed⟩
  intro i hi
  change p^[k] i = i at hi
  change p^[k] (p i) = p i
  rw [← iterate_succ_apply,iterate_succ_apply',hi]

theorem height : Height := by
  intro I _ r empty
  obtain ⟨f,inj,order⟩ := Flow.topological (V := I) ⟨r⟩ Finset.univ
    (fun S _ h ↦ empty (↑S) ⟨h.1,h.2⟩)
  exact ⟨f,inj,fun i j ↦ order i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end GroupOptimization.GeneralDeltaIP.Border
