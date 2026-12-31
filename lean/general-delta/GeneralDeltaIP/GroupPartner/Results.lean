import GeneralDeltaChallenges.RelationExchange
import GeneralDeltaIP.GroupShort.Clear
import GeneralDeltaIP.GroupFresh.Basic

/-! # Finding a partner for a proper subset

Use representatives outside the subset, plus one extra mark inside.
With the physical test pinned, the extra mark exactly records the residual.
The enlarged section strictly contains the clean representative section,
so it contains a short word with residual one.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Finset Module Wing Block
open scoped Classical

namespace Partner

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {d : E} {i : I} {F : Set M}
    {f : I → M} {a : M} {y : Bits (E ⊕ M)}

theorem outside (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (prop : proper g i F) : ∃ f, Reps L g f ∧ ∀ j, f j ∉ F := by
  obtain ⟨b,hb,out⟩ := Set.not_subset.mp prop.2.2
  have pick (j : I) : ∃ m, g m = j ∧ m ∉ F := by
    by_cases eq : j = i
    · subst j
      exact ⟨b,hb,out⟩
    obtain ⟨m,_,hm⟩ := grp.cover j
    exact ⟨m,hm,fun h ↦ eq (hm.symm.trans (prop.2.1 h))⟩
  choose f inv avoid using pick
  exact ⟨f,⟨fun j ↦ all.symm ▸ Set.mem_univ _,inv⟩,avoid⟩

omit [Fintype I] in
theorem parity_eq (ha : a ∈ F) (avoid : ∀ j, f j ∉ F) {z : Bits M}
    (sub : support z ⊆ insert a (Set.range f)) : parity F z = z a := by
  change ∑ m ∈ F.toFinset, z m = z a
  apply sum_eq_single_of_mem a (Set.mem_toFinset.mpr ha)
  intro m hm ne
  by_contra nz
  obtain ⟨j,rfl⟩ := (sub nz).resolve_left ne
  exact avoid j (Set.mem_toFinset.mp hm)

omit [Fintype I] in
theorem old_zero (read : Reads L d F) {u} (hu : u ∈ L) : residual d F u = 0 := by
  change u (.inl d) + parity F (marks E M u) = 0
  rw [read _ hu,CharTwo.add_self_eq_zero]

theorem exterior (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (lit : Literal L g d i F) (res : residual d F y = 1)
    (ha : a ∈ F) (rep : Reps L g f) (avoid : ∀ j, f j ∉ F) :
    ∃ x ∈ restricted (pivot L y d) (insert a (Set.range f)), x ∉ L := by
  let D := insert a (Set.range f)
  have pair_sub : support (pair a (f i)) ⊆ D := by
    intro m hm
    rcases mem_pair.mp hm with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl rfl
    exact .inr ⟨i,rfl⟩
  have code : collapse g (pair a (f i)) ∈ C := by
    rw [collapse_pair,show g a = i from lit.1.2.1 ha,rep.2 i,pair]
    have zero : ∀ z : Bits I, z + z = 0 := fun _ ↦ funext fun _ ↦ CharTwo.add_self_eq_zero _
    rw [zero]
    exact C.zero_mem
  obtain ⟨w,hw,mark⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
  have test : w (.inl d) = 1 := by
    have ne : a ≠ f i := fun h ↦ avoid i (h ▸ ha)
    rw [lit.2 w hw,mark,parity_eq ha avoid pair_sub]
    simp [pair,ne]
  obtain ⟨u,hu,sub⟩ := Short.clear grp rep y
  rw [all,Set.compl_univ,Set.union_empty] at sub
  have vanish : marks E M (y-u) a = 0 := by
    by_contra nz
    obtain ⟨j,hj⟩ := sub nz
    exact avoid j (hj ▸ ha)
  have one : residual d F (y-u) = 1 := by rw [map_sub,res,old_zero lit.2 hu,sub_zero]
  have yd : (y-u) (.inl d) = 1 := by
    change (y-u) (.inl d) + parity F (marks E M (y-u)) = 1 at one
    rwa [parity_eq ha avoid (sub.trans (Set.subset_insert _ _)),vanish,add_zero] at one
  refine ⟨y-u-w,mem_restricted.mpr ⟨mem_center_iff.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact (bump L y).sub_mem ((bump L y).sub_mem (bump_mem L y) (mem_bump.mpr (.inl hu)))
      (mem_bump.mpr (.inl hw))
  · rintro _ rfl
    rw [Pi.sub_apply,yd,test,sub_self]
  · rw [map_sub,mark]
    intro m h
    by_contra hn
    have z₁ : marks E M (y-u) m = 0 :=
      not_ne_iff.mp fun nz ↦ hn (.inr (sub nz))
    have z₂ : pair a (f i) m = 0 := not_ne_iff.mp fun nz ↦ hn (pair_sub nz)
    exact h (sub_eq_zero.mpr (z₁.trans z₂.symm))
  intro h
  have bad := old_zero lit.2 h
  rw [map_sub,one,old_zero lit.2 hw,sub_zero] at bad
  exact one_ne_zero bad

end Partner

theorem partner : Partner := by
  intro E M I _ _ _ T L s r g C y d i F even mx grp all more lit res
  obtain ⟨a,ha⟩ := lit.1.1
  obtain ⟨f,rep,avoid⟩ := Partner.outside grp all lit.1
  obtain ⟨_,clean,rank,_⟩ := representatives _ _ _ _ _ _ grp f rep
  let H := restricted L (Set.range f)
  let B := restricted (pivot L y d) (insert a (Set.range f))
  have sec : Section T B := (more.2.2.pin _).pin _
  have incl : H ≤ B := by
    intro x hx
    obtain ⟨old,sub⟩ := mem_restricted.mp hx
    have bound := sub.trans (Set.subset_insert a _)
    refine mem_restricted.mpr ⟨mem_center_iff.mpr ⟨mem_bump.mpr (.inl old),?_⟩,bound⟩
    rintro _ rfl
    rw [lit.2 _ old,Partner.parity_eq ha avoid bound]
    by_contra nz
    obtain ⟨j,hj⟩ := sub nz
    exact avoid j (hj ▸ ha)
  have bad : ¬ Clean B := by
    intro good
    have le := (mx.2 B sec good).1
    have eq : H = B := Submodule.eq_of_le_of_finrank_le incl (le.trans_eq rank.symm)
    obtain ⟨x,hx,out⟩ := Partner.exterior grp all lit res ha rep avoid
    exact out (mem_restricted.mp (eq.symm ▸ (show x ∈ B from hx) : x ∈ H)).1
  unfold Clean at bad
  push Not at bad
  obtain ⟨x,hx,nz,lt⟩ := bad
  obtain ⟨pin,sub⟩ := mem_restricted.mp hx
  obtain ⟨mem,test⟩ := mem_center_iff.mp pin
  have read : residual d F x = marks E M x a := by
    change x (.inl d) + parity F (marks E M x) = _
    rw [test _ rfl,zero_add,Partner.parity_eq ha avoid sub]
  have out : x ∉ L := by
    intro old
    have vanish := read.symm.trans (Partner.old_zero lit.2 old)
    have inside : x ∈ H := by
      refine mem_restricted.mpr ⟨old,fun m hm ↦ ?_⟩
      exact (sub hm).resolve_left (fun eq ↦ hm (eq.symm ▸ vanish))
    exact lt.not_ge (clean _ inside nz)
  have hit : marks E M x a ≠ 0 := by
    obtain ⟨u,hu,eq⟩ := (mem_bump.mp mem).resolve_left out
    rw [← read,eq,map_add,res,Partner.old_zero lit.2 hu,add_zero]
    exact one_ne_zero
  have evenx : ∑ j, marks E M x j = 0 := even x (sec.le hx)
  have small : wt (marks E M x) ≤ 2 := by
    unfold wt at lt ⊢
    rw [← Nat.card_coe_set_eq] at lt ⊢
    exact Pair.support_le_two evenx (by omega)
  obtain ⟨b,ne,eq⟩ := light_pair evenx small hit
  have hb : b ∈ support (marks E M x) := by rw [eq,mem_pair]; exact .inl ⟨rfl,ne⟩
  obtain ⟨j,rfl⟩ := (sub hb).resolve_left ne
  exact ⟨x,pin,out,a,ha,f j,avoid j,eq.trans (add_comm ..)⟩

end GroupOptimization.GeneralDeltaIP.Relations
