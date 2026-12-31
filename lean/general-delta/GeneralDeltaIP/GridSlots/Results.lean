import GeneralDeltaChallenges.GridSlots
import GeneralDeltaIP.GridStraddle.Results

/-! # Extracting separated intervals from an ordered bundle -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {f : E → ℕ}

theorem BasisOrder.slots (h : BasisOrder U X Y P t f) (i : ℕ) :
    (straddling P {e | f e < i}).ncard ≤ t+1 := by
  have bound := crossCount U P (prefixSet X Y f i) h.bundle
  rw [(h.tight i).2.2] at bound
  refine (Set.ncard_le_ncard ?_).trans bound
  rintro C ⟨c,⟨e,ec,early⟩,⟨a,ac,late⟩⟩
  have away := h.off.mono_right (Set.subset_sUnion_of_mem c)
  refine ⟨c,⟨e,ec,.inr ⟨Set.disjoint_right.mp away ec,early⟩⟩,a,ac,?_⟩
  rintro (ax|⟨_,al⟩)
  · exact Set.disjoint_left.mp away (.inl ax) ac
  exact late al

namespace Intervals

def remaining (P : Set (Set E)) (f : E → ℕ) (s : ℕ) :=
  {C ∈ P | ∀ e ∈ C, s ≤ f e}

/-- The first strand to finish is the only one that can lie wholly
before the new boundary. All other discarded strands cross it. -/
theorem first (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (s : ℕ) (ne : (remaining P f s).Nonempty) :
    ∃ j > s, (∃ C ∈ P, C ⊆ region f s j) ∧
      (remaining P f s).ncard ≤ (remaining P f j).ncard + (t+2) := by
  have endpoint (C : Set E) : ∃ x : E, C ∈ P → x ∈ C ∧ ∀ y ∈ C, f y ≤ f x := by
    by_cases c : C ∈ P
    · obtain ⟨x,xc,maximal⟩ := Set.exists_max_image C f C.toFinite (p.nonempty C c)
      exact ⟨x,fun _ ↦ ⟨xc,maximal⟩⟩
    obtain ⟨D,d⟩ := ne
    obtain ⟨x,_⟩ := p.nonempty D d.1
    exact ⟨x,fun mem ↦ (c mem).elim⟩
  choose last ok using endpoint
  obtain ⟨C,⟨c,lo⟩,least⟩ := Set.exists_min_image (remaining P f s)
    (fun D ↦ f (last D)) (Set.toFinite _) ne
  obtain ⟨lc,high⟩ := ok C c
  let j := f (last C) + 1
  refine ⟨j,Nat.lt_succ_of_le (lo _ lc),⟨C,c,fun e he ↦
    ⟨lo e he,Nat.lt_succ_of_le (high _ he)⟩⟩,?_⟩
  have cover : remaining P f s ⊆ remaining P f j ∪ insert C (straddling P {e | f e < j}) := by
    intro D d
    by_cases keep : ∀ e ∈ D, j ≤ f e
    · exact .inl ⟨d.1,keep⟩
    push Not at keep
    obtain ⟨e,ed,early⟩ := keep
    by_cases eq : D = C
    · exact .inr (.inl eq)
    have ld := (ok D d.1).1
    have diff : f (last C) ≠ f (last D) := by
      intro same
      have same' := inj (Set.subset_sUnion_of_mem c lc) (Set.subset_sUnion_of_mem d.1 ld) same
      exact Set.disjoint_left.mp (p.apart D d.1 C c eq) ld (same' ▸ lc)
    have late : j ≤ f (last D) := lt_of_le_of_ne (least D d) diff
    exact .inr (.inr ⟨d.1,⟨e,ed,early⟩,last D,ld,not_lt.mpr late⟩)
  refine (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left ((Set.ncard_insert_le _ _).trans ?_) _))
  exact Nat.add_le_add_right (small j) _

theorem choose_slots (p : Pieces P) (inj : Set.InjOn f (⋃₀ P))
    (small : ∀ i, (straddling P {e | f e < i}).ncard ≤ t+1)
    (l s : ℕ) (many : l * (t+2) ≤ (remaining P f s).ncard) :
    ∃ g : ℕ → ℕ, g 0 = s ∧ Slots P f g l := by
  induction l generalizing s with
  | zero =>
    exact ⟨fun i ↦ s+i,rfl,fun _ _ lt ↦ Nat.add_lt_add_left lt _,fun _ lt ↦ by omega⟩
  | succ l ih =>
    rw [Nat.succ_mul] at many
    obtain ⟨j,gt,block,count⟩ := first p inj small s
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
    obtain ⟨g,base,mono,rest⟩ := ih j (by omega)
    let next : ℕ → ℕ
      | 0 => s
      | i+1 => g i
    refine ⟨next,rfl,?_,?_⟩
    · intro a b lt
      cases b with
      | zero => omega
      | succ b =>
        cases a with
        | zero => exact (gt.trans_le (base.ge.trans (mono.monotone (Nat.zero_le b))))
        | succ a => exact mono (Nat.lt_of_succ_lt_succ lt)
    intro i hi
    cases i with
    | zero =>
      change ∃ C ∈ P, C ⊆ region f s (g 0)
      rwa [base]
    | succ i => exact rest i (Nat.lt_of_succ_lt_succ hi)

end Intervals

theorem broadSlots : BroadSlots := by
  intro t l
  refine ⟨l*(t+2),?_⟩
  intro E _ P f p inj small many
  have sub : P ⊆ Intervals.remaining P f 0 := fun _ c ↦ ⟨c,fun _ _ ↦ Nat.zero_le _⟩
  obtain ⟨g,_,slots⟩ := Intervals.choose_slots p inj small l 0
    (many.trans (Set.ncard_le_ncard sub))
  exact ⟨g,slots⟩

end GroupOptimization.GeneralDeltaIP.Grid
