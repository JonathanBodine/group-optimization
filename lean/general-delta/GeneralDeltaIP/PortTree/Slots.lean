import GeneralDeltaIP.PortTree.Wings

/-! # The slots and their coordinate tags at a node -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

open Signed

def slot : Fin N ⊕ Fin k → Slot (S.cols H.u)
  | .inl i => match S.pos H.u i with
    | some j => .single j
    | none => .empty
  | .inr j => S.slot H.u j

theorem left_mem {i : Fin N} {a : Fin (S.cols H.u)} :
    a ∈ (H.slot (.inl i)).uses ↔ S.name H.u a = some i := by
  rw [H.valid.inverse]
  cases h : S.pos H.u i <;> simp [slot, h, Slot.uses, eq_comm]

theorem distinct (r : Fin N ⊕ Fin k) : (H.slot r).distinct := by
  rcases r with i|j
  · cases h : S.pos H.u i <;> simp [slot, h, Slot.distinct]
  · exact H.valid.distinct _ _

theorem apart (r s : Fin N ⊕ Fin k) (ne : r ≠ s) :
    Disjoint (H.slot r).uses (H.slot s).uses := by
  rw [Set.disjoint_left]
  intro a ha hb
  rcases r with i|j <;> rcases s with l|m
  · exact ne (congrArg Sum.inl (Option.some.inj ((H.left_mem.mp ha).symm.trans (H.left_mem.mp hb))))
  · exact (H.valid.partition _ _).mp (by rw [H.left_mem.mp ha]; rfl) m hb
  · exact (H.valid.partition _ _).mp (by rw [H.left_mem.mp hb]; rfl) j ha
  · exact H.valid.apart _ j m (fun e ↦ ne (congrArg Sum.inr e)) a ha hb

theorem cover (a : Fin (S.cols H.u)) : ∃ r, a ∈ (H.slot r).uses := by
  cases h : S.name H.u a with
  | some i => exact ⟨.inl i, H.left_mem.mpr h⟩
  | none =>
    by_contra! hn
    have hh := (H.valid.partition H.u a).mpr (fun j ↦ hn (.inr j))
    simp [h] at hh

theorem slot_short (i : Fin N) : (H.slot (.inl i)).short := by
  cases h : S.pos H.u i <;> simp [slot, h, Slot.short]

theorem shape {n : ℕ} (D : Ports (Fin N ⊕ Fin k) (S.cols H.u) n) (e : D.slot = H.slot) :
    D.Shape (S.display H.u) := by
  have h := H.valid.shape H.u
  generalize S.display H.u = d at *
  cases d with
  | graphic _ G =>
    refine ⟨h.1, ?_⟩
    rw [e]
    rintro (i|j) f he
    · have := H.slot_short i
      rw [he] at this
      exact False.elim this
    · exact h.2 j f he
  | cographic _ G =>
    refine ⟨?_, h.2.1, ?_⟩
    · intro x y
      obtain ⟨w⟩ := h.1.preconnected x y
      induction w with
      | nil => exact .refl _
      | cons he _ ih =>
        refine .trans _ _ _ ?_ ih
        rw [SimpleGraph.fromRel_adj] at he
        rcases he.2 with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
        · exact .rel _ _ ⟨j, Set.mem_univ _, rfl, rfl⟩
        · exact .symm _ _ (.rel _ _ ⟨j, Set.mem_univ _, rfl, rfl⟩)
    rw [e]
    rintro (i|j) f he
    · have := H.slot_short i
      rw [he] at this
      exact False.elim this
    · exact h.2.2 j f he
  | matrix _ A =>
    refine ⟨h.1, h.2.1, ?_⟩
    rw [e]
    rintro (i|j)
    · exact H.slot_short i
    · exact h.2.2 j

theorem slot_zero {a : ℕ} (s : Slot a) : s.trace (0 : Fin a → ℤ) = 0 := by
  funext j
  cases s <;> fin_cases j <;> simp [Slot.trace]

theorem slot_add {a : ℕ} (s : Slot a) (x y : Fin a → ℤ) :
    s.trace (x + y) = s.trace x + s.trace y := by
  funext j
  cases s <;> fin_cases j <;> simp [Slot.trace] <;> abel

theorem slot_neg {a : ℕ} (s : Slot a) (x : Fin a → ℤ) : s.trace (-x) = -s.trace x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← slot_add, neg_add_cancel, slot_zero]

end GroupOptimization.GeneralDeltaIP.Packing.Hub
