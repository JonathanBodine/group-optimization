import GeneralDeltaIP.GridOrdered.Basic

/-! # Appending one circuit across the compressed interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {U V : Space E} {A B X D : Set E} {e f : E} {C : ℕ → Set E} {d j : ℕ}

theorem Compresses.lift (h : Compresses U V A B f) (c : Circuit V X) (avoid : f ∉ X) :
    Circuit U X := by
  have sub := h.off X c avoid
  refine ⟨by rw [← h.keep X sub]; exact c.dep,fun Y hy ↦ ?_⟩
  rw [← h.keep Y (hy.1.trans sub)]
  exact c.minimal Y hy

def appendAt (C : ℕ → Set E) (d : ℕ) (D : Set E) : ℕ → Set E :=
  fun i ↦ if i < d then C i else D

theorem early_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) 0 j = band C 0 j := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩

theorem late_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) j (d+1) = D ∪ band C j d := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    by_cases lt : i < d
    · exact Or.inr ⟨i,lo,lt,by simpa [appendAt,lt] using hx⟩
    · exact Or.inl (by simpa [appendAt,lt] using hx)
  · rintro (hx|⟨i,lo,hi,hx⟩)
    · exact ⟨d,h,Nat.lt_succ_self d,by simpa [appendAt] using hx⟩
    · exact ⟨i,lo,Nat.lt_succ_of_lt hi,by simpa [appendAt,hi] using hx⟩

theorem appendMarked : AppendMarked := by
  intro E _ U V C D B e f d old circ avoid dis h
  have sub (i) (hi : i < d) := h.off _ (old.circuit i hi) (old.avoid i hi)
  have sep (i) (hi : i < d) : Disjoint D (C i) :=
    dis.mono (Set.subset_insert _ _) (sub i hi)
  have inside {a b : ℕ} (hb : b ≤ d) : band C a b ⊆ B := by
    rintro x ⟨i,_,hi,hx⟩
    exact sub i (hi.trans_le hb) hx
  refine ⟨appendAt C d D,?_,?_,?_,?_⟩
  · intro i hi
    unfold appendAt
    split
    · exact h.lift (old.circuit i ‹_›) (old.avoid i ‹_›)
    · exact circ
  · intro i hi j hj neq
    unfold appendAt
    split <;> split
    · exact old.apart i ‹_› j ‹_› neq
    · exact (sep i ‹_›).symm
    · exact sep j ‹_›
    · omega
  · intro i _
    unfold appendAt
    split
    · exact fun he ↦ Set.disjoint_left.mp dis (Set.mem_insert _ _) (sub i ‹_› he)
    · exact avoid
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · have le : j ≤ d := Nat.le_of_lt_succ lt
      rw [early_band C D le,late_band C D le,← Set.insert_union,
        ← h.read _ (inside le) _ (inside le_rfl)]
      exact old.split j le
    · rw [band_nil _ le_rfl,show insert e (∅ : Set E) = {e} by ext; simp]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans_eq (Set.ncard_singleton _))

end GroupOptimization.GeneralDeltaIP.Grid
