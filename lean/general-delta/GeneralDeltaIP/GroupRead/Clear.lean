import GeneralDeltaIP.GroupLiteral.Basic

/-! # Removing nonrepresentatives while preserving a residual evaluation

For each mark test its swap with the representative of its group.
Subtracting the parity of all detected marks from the physical reading
makes it invariant under every such swap.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Reading

open Function Finset
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M}
    {s r : ℕ} {g : M → I} {C : Space I} {f : I → M} {d : E}

def tests (L : Rel E M) (g : M → I) (f : I → M) (d : E) : Set M :=
  {a | Detects L d a (f (g a))}

theorem off (grp : Grouped T L s r g C) (rep : Reps L g f) (d : E) (i : I) :
    f i ∉ tests L g f d := by
  change ¬ Detects L d (f i) (f (g (f i)))
  rw [rep.2 i]
  exact grp.not_self _ _

theorem vanishes (grp : Grouped T L s r g C) (rep : Reps L g f) (d : E)
    {a : M} {x : Bits (E ⊕ M)} (swap : Swaps L a (f (g a)) x) :
    residual d (tests L g f d) x = 0 := by
  rw [residual_apply,swap.2,parity_pair,ite_eq_right (off grp rep d _),add_zero,sum_zero]
  by_cases h : a ∈ tests L g f d
  · rw [ite_eq_left h]
    exact nz_one ((grp.detects swap).mp h)
  rw [ite_eq_right h]
  exact by_contra fun ne ↦ h ((grp.detects swap).mpr ne)

theorem clear [Fintype E] (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (rep : Reps L g f) (d : E) (x : Bits (E ⊕ M)) (hx : x ∈ L) :
    ∃ y ∈ restricted L (Set.range f), codeMap E g y = codeMap E g x ∧
      y (.inl d) = residual d (tests L g f d) x := by
  let R := residual d (tests L g f d)
  let D (z : Bits (E ⊕ M)) := support (marks E M z) \ Set.range f
  obtain ⟨y,⟨hy,cy,ry⟩,least⟩ := Set.exists_min_image
    {y | y ∈ L ∧ codeMap E g y = codeMap E g x ∧ R y = R x}
    (fun z ↦ (D z).ncard) (Set.toFinite _) ⟨x,hx,rfl,rfl⟩
  have sub : support (marks E M y) ⊆ Set.range f := by
    by_contra miss
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have ne : a ≠ f (g a) := fun h ↦ out ⟨_,h.symm⟩
    obtain ⟨u,swap⟩ := grp.swap all (rep.2 (g a)).symm
    have cu : codeMap E g u = 0 := by
      change collapse g (marks E M u) = 0
      rw [swap.2,collapse_pair,rep.2,self_pair]
    have ru : R u = 0 := vanishes grp rep d swap
    have smaller : D (y+u) ⊂ D y := by
      constructor
      · rintro b ⟨hb,notin⟩
        refine ⟨?_,notin⟩
        by_contra zero
        have eq : marks E M y b = 0 := not_not.mp zero
        have nb : b ≠ a := fun h ↦ ha (h ▸ eq)
        have nr : b ≠ f (g a) := fun h ↦ notin ⟨_,h.symm⟩
        apply hb
        rw [map_add,Pi.add_apply,swap.2,eq]
        simp [pair,nb,nr]
      · intro back
        apply (back ⟨ha,out⟩).1
        rw [map_add,Pi.add_apply,swap.2,nz_one ha]
        simp [pair,ne,double_zero]
    have le := least (y+u) ⟨L.add_mem hy swap.1,by rw [map_add,cu,add_zero,cy],
      by rw [map_add,ru,add_zero,ry]⟩
    exact (Set.ncard_lt_ncard smaller).not_ge le
  refine ⟨y,mem_restricted.mpr ⟨hy,sub⟩,cy,?_⟩
  have zero : parity (tests L g f d) (marks E M y) = 0 := by
    apply sum_eq_zero
    intro a ha
    by_contra nz
    obtain ⟨i,rfl⟩ := sub nz
    exact off grp rep d i (Set.mem_toFinset.mp ha)
  exact (show y (.inl d) = R y by unfold R; rw [residual_apply,zero,add_zero]).trans ry

end GroupOptimization.GeneralDeltaIP.Relations.Reading
