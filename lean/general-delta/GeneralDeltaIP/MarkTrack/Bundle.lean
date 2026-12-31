import GeneralDeltaIP.MarkTrack.Line

/-! # Joining a single slot of a group, on or off the path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Layout

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}

def bundle (l : Fin m → V) (d : ℕ) (A : Fin 3 → Fin 3 → Set V) (j : Fin 3) (I : Set ℕ) :=
  (A 0 j ∪ A 1 j ∪ A 2 j) ∪ (if j.val < d then track l I else ∅)

variable {j k : Fin 3} {I J : Set ℕ}

theorem part (l : Fin m → V) (d : ℕ) (A : Fin 3 → Fin 3 → Set V) (i j : Fin 3)
    (I : Set ℕ) : A i j ⊆ bundle l d A j I := by
  intro v hv
  left
  fin_cases i
  · exact .inl (.inl hv)
  · exact .inl (.inr hv)
  exact .inr hv

theorem covers {v : V} (hit : v ∈ bundle l d A j I) :
    (∃ i, v ∈ A i j) ∨ v ∈ track l I := by
  rcases hit with ((h|h)|h)|h
  · exact .inl ⟨0,h⟩
  · exact .inl ⟨1,h⟩
  · exact .inl ⟨2,h⟩
  split at h
  · exact .inr h
  exact False.elim h

theorem space (st : Stage G E d m l W R A g Z) (j k : Fin 3) : bundle l d A j (Z k) ⊆ R := by
  intro v hv
  rcases covers hv with ⟨i,hi⟩|h
  · exact st.arms i j hi
  exact st.room k h

theorem bundle_sep (st : Stage G E d m l W R A g Z) (ne : j ≠ k) (sep : Disjoint I J) :
    Disjoint (bundle l d A j I) (bundle l d A k J) := by
  refine Set.disjoint_left.mpr fun v x y ↦ ?_
  rcases covers x with ⟨i,hi⟩|h <;> rcases covers y with ⟨i',hi'⟩|h'
  · exact Set.disjoint_left.mp (st.diff ne) hi hi'
  · exact Set.disjoint_left.mp (st.offTrack ..) hi h'
  · exact Set.disjoint_left.mp (st.offTrack ..) hi' h
  exact Set.disjoint_left.mp (st.line.disjoint sep) h h'

theorem bundle_connected (st : Stage G E d m l W R A g Z) (it : Interval m I)
    (inside : j.val < d → ∀ i, g i j ∈ I) : Joined G E (bundle l d A j I) := by
  have x := st.joined 0 j
  have y := st.joined 1 j
  have z := st.joined 2 j
  unfold bundle
  split
  next hj =>
    have edge (i) := st.link (i := i) hj (inside hj i)
    have rest := st.line.joined it
    rw [Set.union_assoc,Set.union_assoc]
    exact x.link (y.link (z.link rest (edge 2)) ((edge 1).mono Set.Subset.rfl
      Set.subset_union_right)) ((edge 0).mono Set.Subset.rfl
        (Set.subset_union_right.trans Set.subset_union_right))
  next hj =>
    rw [Set.union_empty]
    obtain ⟨u,hu⟩ := (st.common 0 j (le_of_not_gt hj)).1
    have mem (i) := (st.common i j (le_of_not_gt hj)).2 hu
    exact (x.union y ⟨_,mem 0,mem 1⟩).union z ⟨u,.inl (mem 0),mem 2⟩

end GroupOptimization.GeneralDeltaIP.Mark.Layout
