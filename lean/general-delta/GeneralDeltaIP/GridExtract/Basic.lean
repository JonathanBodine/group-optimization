import GeneralDeltaChallenges.GridBlocks
import GeneralDeltaIP.GridOrdered.Basic
import GeneralDeltaIP.GridSelect.Dual

/-! # Extracting circuits from a sequence with additive ranks -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Extract

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {m : ℕ} {X Y Z : Set E}

def later (D : Fin m → Set E) (i : Fin m) : Set E :=
  {x | ∃ j, i < j ∧ x ∈ D j}

theorem prepend (h : overlap U X (Y ∪ Z) = 0) (s : overlap U Y Z = 0) :
    overlap U Y (X ∪ Z) = 0 := by
  rw [overlap_zero_iff] at h s ⊢
  rw [Set.union_left_comm,h,s]
  have := Capacity.subadd U X Z
  have big := Capacity.subadd U Y (X ∪ Z)
  rw [Set.union_left_comm,h,s] at big
  omega

/-- If each block is skew to those that follow it, insert the earlier blocks
one by one, retaining trivial overlap with the chosen block. -/
theorem others (D : Fin m → Set E) (sep : ∀ i, overlap U (D i) (later D i) = 0)
    (i : Fin m) (S : Set E) (sub : ∀ x ∈ S, ∃ j, j ≠ i ∧ x ∈ D j) :
    overlap U (D i) S = 0 := by
  let rest := fun k : ℕ ↦ {x | ∃ j : Fin m, k ≤ j.val ∧ j ≠ i ∧ x ∈ D j}
  have walk (d : ℕ) (hd : d ≤ i.val) : overlap U (D i) (rest (i.val-d)) = 0 := by
    induction d with
    | zero =>
      refine Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl ?_).trans_eq (sep i))
      rintro x ⟨j,hj,ne,hx⟩
      exact ⟨j,by omega,hx⟩
    | succ d ih =>
      let j : Fin m := ⟨i.val-(d+1),by omega⟩
      have je : j.val = i.val-(d+1) := rfl
      have ji : j < i := by omega
      have tail : D i ∪ rest (i.val-d) ⊆ later D j := by
        rintro x (hx|⟨l,hl,_,hx⟩)
        · exact ⟨i,ji,hx⟩
        exact ⟨l,by omega,hx⟩
      have start := Nat.eq_zero_of_le_zero
        ((overlap_mono U Set.Subset.rfl tail).trans_eq (sep j))
      have less : rest (i.val-(d+1)) ⊆ D j ∪ rest (i.val-d) := by
        rintro x ⟨l,hl,ne,hx⟩
        by_cases eq : l = j
        · exact .inl (eq ▸ hx)
        exact .inr ⟨l,by omega,ne,hx⟩
      exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl less).trans_eq
        (prepend start (ih (by omega))))
  have inc : S ⊆ rest (i.val-i.val) := by
    intro x hx
    obtain ⟨j,ne,mem⟩ := sub x hx
    exact ⟨j,by omega,ne,mem⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inc).trans_eq (walk _ le_rfl))

theorem inside (A : Set E) (c : Circuit U X) :
    ∃ S ⊆ X, Circuit (center U A) S := by
  let F := {S | S ⊆ X ∧ rk (center U A) S < S.ncard}
  have dep : X ∈ F := by
    have := Outside.pin_rank U A X
    have := Capacity.subadd U X A
    have := c.dep
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨S,⟨sub,lt⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,dep⟩
  refine ⟨S,sub,lt,fun T strict ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt (fun h ↦ (Set.ncard_lt_ncard strict).not_ge
    (least T ⟨strict.1.trans sub,h⟩))

theorem collect (A : Set E) (D : Fin m → Set E) (circ : ∀ i, Circuit U (D i))
    (apart : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (off : ∀ i, Disjoint A (D i))
    (sep : ∀ i, overlap (center U A) (D i) (later D i) = 0)
    (price : overlap U A (⋃₀ Set.range D) ≤ 1) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P := by
  choose S sub cyc using fun i ↦ inside A (circ i)
  have pair (i j : Fin m) (ne : i ≠ j) : Disjoint (S i) (S j) :=
    (apart i j ne).mono (sub i) (sub j)
  have inj : Function.Injective S := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (cyc i).nonempty
    exact Set.disjoint_left.mp (pair i j ne) hx (eq ▸ hx)
  refine ⟨Set.range S,by rw [Set.ncard_range_of_injective inj,Nat.card_fin],
    ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (cyc i).nonempty
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact pair i j (fun eq ↦ ne (congrArg S eq))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨_,⟨i,rfl⟩,hi⟩
    exact Set.disjoint_left.mp (off i) hx (sub i hi)
  · rintro _ ⟨i,rfl⟩
    exact cyc i
  · rintro _ ⟨i,rfl⟩
    refine Nat.eq_zero_of_le_zero ((Capacity.mono_left _ _ (sub i)).trans_eq
      (others D sep i _ ?_))
    rintro x ⟨_,⟨⟨j,rfl⟩,ne⟩,hx⟩
    exact ⟨j,fun eq ↦ ne (congrArg S eq),sub j hx⟩
  · refine (overlap_mono U Set.Subset.rfl ?_).trans price
    rintro x ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨D i,⟨i,rfl⟩,sub i hi⟩

end GroupOptimization.GeneralDeltaIP.Grid.Extract
