import GeneralDeltaChallenges.GridPass
import GeneralDeltaIP.GridBundle.Basic
import GeneralDeltaIP.GridPrune.Results
import GeneralDeltaIP.GridShrink.Results

/-! # Undoing a subset of the contractions in a linkage test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y A B C D R : Set E}
    {P Q : Set (Set E)} {k : ℕ}

theorem Connects.fewer (h : Connects (center U B) X Y k) (sub : A ⊆ B) :
    Connects (center U A) X Y k := by
  have eq : center (center U A) B = center U B := by
    rw [← center_union,Set.union_eq_self_of_subset_left sub]
  rw [← eq] at h
  exact h.unpin

theorem selectionStep_of_whole (whole : WholeStrands) : SelectionStep := by
  intro n b d hn hb hd
  obtain ⟨t,bt,next⟩ := whole n b hn hb
  obtain ⟨r,dr,use⟩ := next d hd
  refine ⟨t,r,bt,dr,?_⟩
  intro E _ U C A P exc dis _ link bundle off many
  obtain ⟨Q,sub,count,after⟩ := use U C A P exc dis link bundle off many
  obtain ⟨B,inside,size,good⟩ := shrink _ _ _ b dis.symm after.symm
  exact ⟨Q,sub,B,inside,count,size,by rw [size]; exact good.symm⟩

theorem pairSelection : PairSelection := by
  intro E _ U A P h dir link size C c D d ne
  let Q := P \ {C,D}
  have off : Disjoint (C ∪ D) A := link.1.mono_left
    (Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d))
  refine sharedTerminal _ C D A h (dir.apart C c D d ne) off (by omega) ?_ ?_
  · exact (link.2 C c).fewer (Set.sUnion_mono (show Q ⊆ P \ {C} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inl eq)⟩))
  · exact (link.2 D d).fewer (Set.sUnion_mono (show Q ⊆ P \ {D} from
      fun _ hx ↦ ⟨hx.1,fun eq ↦ hx.2 (.inr eq)⟩))

theorem SerialLinks.append (h : SerialLinks U P A) (new : C ∉ P) (dis : Disjoint C A)
    (ready : Connects (center U (⋃₀ P)) C A A.ncard) :
    SerialLinks U (insert C P) A := by
  obtain ⟨off,f,inj,links⟩ := h
  let k := Finset.univ.sup f + 1
  let g (D : Set E) := if D = C then k else f D
  have lt (D : Set E) : f D < k :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ D))
  have old (D : Set E) (d : D ∈ P) : g D = f D :=
    by simp [g,show D ≠ C from fun eq ↦ new (eq ▸ d)]
  have top : g C = k := by simp [g]
  refine ⟨by rw [Set.sUnion_insert]; exact Set.disjoint_union_left.mpr ⟨dis,off⟩,g,?_,?_⟩
  · rintro D (rfl|d) F (rfl|a) eq
    · rfl
    · rw [top,old F a] at eq
      exact ((lt F).ne eq.symm).elim
    · rw [top,old D d] at eq
      exact ((lt D).ne eq).elim
    · rw [old D d,old F a] at eq
      exact inj d a eq
  rintro D (rfl|d)
  · refine ready.fewer (Set.sUnion_mono ?_)
    rintro F ⟨(rfl|a),small⟩
    · exact (lt_irrefl _ small).elim
    exact a
  refine (links D d).fewer (Set.sUnion_mono ?_)
  rintro F ⟨(rfl|a),small⟩
  · rw [top,old D d] at small
    exact (lt_asymm small (lt D)).elim
  rw [old D d,old F a] at small
  exact ⟨a,small⟩

end GroupOptimization.GeneralDeltaIP.Grid
