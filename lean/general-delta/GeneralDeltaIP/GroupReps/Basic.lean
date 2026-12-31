import GeneralDeltaIP.GroupLaws.Basic

/-! # Restriction to one representative in each group

The collapse map reads the representative bit on every group and
identifies the restricted relation with the entire code.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M}

namespace Representatives

omit [Fintype I] in
theorem at_rep (rep : Reps L g f) {z : Bits M} (hz : support z ⊆ Set.range f) (i : I) :
    collapse g z i = z (f i) := by
  rw [collapse_apply]
  refine sum_eq_single_of_mem (f i) (Set.mem_toFinset.mpr (rep.2 i)) ?_
  intro b hb ne
  by_contra n
  obtain ⟨k,rfl⟩ := hz n
  have eq : g (f k) = i := Set.mem_toFinset.mp hb
  exact ne (congrArg f ((rep.2 k).symm.trans eq))

theorem onto (grp : Grouped T L s r g C) (rep : Reps L g f) :
    (restricted L (Set.range f)).map (codeMap E g) = C := by
  ext c
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact grp.code (mem_restricted.mp hx).1
  intro hc
  let z : Bits M := fun a ↦ if a ∈ Set.range f then c (g a) else 0
  have sub : support z ⊆ Set.range f := by
    intro a ha
    exact by_contra fun h ↦ ha (ite_eq_right h)
  have eq : collapse g z = c := by
    funext i
    rw [at_rep rep sub i]
    simp [z,rep.2 i]
  have act : support z ⊆ active L := by
    intro a ha
    obtain ⟨i,rfl⟩ := sub ha
    exact rep.1 i
  obtain ⟨x,hx,xz⟩ := grp.lift act (eq ▸ hc)
  exact ⟨x,mem_restricted.mpr ⟨hx,by rwa [xz]⟩,(congrArg (collapse g) xz).trans eq⟩

theorem unique (grp : Grouped T L s r g C) (rep : Reps L g f) :
    Injective ((codeMap E g).domRestrict (restricted L (Set.range f))) := by
  intro x y eq
  obtain ⟨hx,sx⟩ := mem_restricted.mp x.property
  obtain ⟨hy,sy⟩ := mem_restricted.mp y.property
  apply Subtype.ext
  refine grp.inj hx hy ?_
  funext a
  by_cases ha : a ∈ Set.range f
  · obtain ⟨i,rfl⟩ := ha
    rw [← at_rep rep sx i,← at_rep rep sy i]
    exact congrFun eq i
  exact (not_not.mp (mt (@sx a) ha)).trans (not_not.mp (mt (@sy a) ha)).symm

end Representatives

theorem representatives : Representatives := by
  intro E M I _ _ _ T L s r g C grp f rep
  let H := restricted L (Set.range f)
  have read : ∀ x ∈ H, ∀ i, x (.inr (f i)) = codeMap E g x i :=
    fun _ hx i ↦ (Representatives.at_rep rep (mem_restricted.mp hx).2 i).symm
  have image := Representatives.onto grp rep
  have inj := Representatives.unique grp rep
  refine ⟨grp.sectioned.pin _,?_,?_,?_,read,image⟩
  · intro x hx nx
    have nz : codeMap E g x ≠ 0 := by
      intro h
      exact nx (congrArg Subtype.val (inj (a₁ := ⟨x,hx⟩) (a₂ := 0)
        (h.trans (map_zero (codeMap E g)).symm)))
    exact (grp.weight _ (grp.code (mem_restricted.mp hx).1) nz).trans (collapse_wt g _)
  · have rank := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict,image,grp.rank,eq_comm] at rank
  · apply Set.Subset.antisymm
    · rintro a ⟨x,hx,ha⟩
      exact (mem_restricted.mp hx).2 ha
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc,ne⟩ := grp.full i
    rw [← image] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    exact ⟨x,hx,(read x hx i).trans_ne ne⟩

end GroupOptimization.GeneralDeltaIP.Relations
