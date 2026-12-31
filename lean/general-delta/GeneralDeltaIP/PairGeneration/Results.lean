import GeneralDeltaIP.PairGeneration.Pin

/-! # Pair generation via elementary words

For an elementary word, pin every physical and marked coordinate outside
its support. Any nonzero output left after pinning has the full marked
support of the word. Conversely, elementary words of each pinned space
are elementary in the original space.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Function Block Wing

theorem span_elementary {I : Type} [Fintype I] (U : Space I) :
    U ≤ Submodule.span (ZMod 2) {x | Pair.Elementary U x} := by
  intro x hx
  induction x using WellFounded.induction (measure (@wt I)).wf with
  | h x ih =>
    by_cases zero : x = 0
    · rw [zero]
      exact Submodule.zero_mem _
    by_cases minimal : ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support x ⊆ support y
    · exact Submodule.subset_span ⟨hx,zero,minimal⟩
    push Not at minimal
    obtain ⟨y,hy,nz,sub,strict⟩ := minimal
    have less : support (x-y) ⊂ support x := by
      constructor
      · intro i hi
        by_contra h
        have h₁ : x i = 0 := not_ne_iff.mp h
        have h₂ : y i = 0 := by_contra fun ne ↦ h (sub ne)
        exact hi (sub_eq_zero.mpr (h₁.trans h₂.symm))
      intro le
      obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
      have hit := sub (show i ∈ support y from hi)
      have eq := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ hit hi
      exact le hit (sub_eq_zero.mpr eq)
    have a := ih y (Set.ncard_lt_ncard (show support y ⊂ support x from ⟨sub,strict⟩)) hy
    have b := ih (x-y) (Set.ncard_lt_ncard less) (U.sub_mem hx hy)
    exact sub_add_cancel x y ▸ Submodule.add_mem _ b a

namespace Generation

variable {I E M : Type}

theorem unpin {U : Space I} {S : Set I} {x : Bits I}
    (h : Pair.Elementary (center U S) x) : Pair.Elementary U x := by
  obtain ⟨hx,zero⟩ := mem_center_iff.mp h.1
  refine ⟨hx,h.2.1,fun y hy nz sub ↦ h.2.2 y (mem_center_iff.mpr ⟨hy,?_⟩) nz sub⟩
  exact fun i hi ↦ by_contra fun ne ↦ sub ne (zero i hi)

theorem small [Fintype M] {T : Rel E M} (gen : PairGen T)
    {x : Bits (E ⊕ M)} (elem : Pair.Elementary T x) : wt (marks E M x) ≤ 2 := by
  let D := {i | x (.inl i) = 0}
  let S := {j | x (.inr j) = 0}
  let U := center (attainable T D) S
  have mem : marks E M x ∈ U := by
    refine mem_center_iff.mpr ⟨⟨x,mem_center_iff.mpr ⟨elem.1,?_⟩,rfl⟩,fun _ h ↦ h⟩
    rintro _ ⟨i,hi,rfl⟩
    exact hi
  by_contra! large
  have zero : Submodule.span (ZMod 2) (light U) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro y ⟨hy,hywt⟩
    change y = 0
    obtain ⟨⟨z,hz,rfl⟩,out⟩ := mem_center_iff.mp hy
    obtain ⟨inT,physZero⟩ := mem_center_iff.mp hz
    by_contra ne
    have nz : z ≠ 0 := fun eq ↦ ne (eq.symm ▸ map_zero (marks E M))
    have sub : support z ⊆ support x := by
      rintro (i|j) hi h
      · exact hi (physZero _ ⟨i,h,rfl⟩)
      exact hi (out j h)
    have rev := elem.2.2 z inT nz sub
    have sub' : support (marks E M x) ⊆ support (marks E M z) :=
      fun j hj ↦ @rev (.inr j) hj
    exact large.not_ge ((Set.ncard_le_ncard sub').trans hywt)
  have eq : marks E M x = 0 := zero (pinOutputs _ _ (gen D) mem)
  simp [wt,eq] at large

end Generation

theorem pairCriterion : PairCriterion := by
  intro E M _ _ T
  refine ⟨fun gen _ elem ↦ Generation.small gen elem,?_⟩
  intro small D
  unfold Generated attainable
  apply Submodule.map_le_iff_le_comap.mpr
  refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
  intro x hx
  exact Submodule.subset_span ⟨⟨x,hx.1,rfl⟩,small x (Generation.unpin hx)⟩

end GroupOptimization.GeneralDeltaIP.Relations
