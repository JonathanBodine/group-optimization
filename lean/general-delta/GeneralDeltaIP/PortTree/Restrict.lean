import GeneralDeltaIP.PortTree.Offers

/-! # Restricting a joint solution to each side of the node -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

def select (r : Fin N ⊕ Fin k) (w : Coordinates N k → ℤ) : Coordinates N k → ℤ
  | .inl a => if H.owner a = r then w (.inl a) else 0
  | .inr j => w (.inr j)

structure Source (w : Coordinates N k → ℤ) (z : Fin (S.cols H.u) → ℤ) : Prop where
  joint : Joint S univ w
  pins : ∀ d ∈ H.J, w d = 0
  on : On H.F (w ∘ Sum.inl)
  pos : ∀ a, 0 ≤ w (.inl a)
  kernel : Kernel (S.display H.u) z
  lab : ∀ a i, S.pos H.u a = some i → z i = w (.inl a)
  trace : ∀ j, S.incident H.u j → ∀ i, (S.slot H.u j).trace z i = w (.inr (j,i))

variable {H} {w : Coordinates N k → ℤ} {z : Fin (S.cols H.u) → ℤ}

theorem Source.restrict (h : H.Source w z) (r) : H.Plus r (H.select r w) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    rcases r with a|j
    · simp [nodes] at hv
    by_cases hj : S.incident H.u j
    · have mem : v ∈ wing S H.u j := by simpa [nodes, hj] using hv
      obtain ⟨y, ker, lab, trace⟩ := h.joint v (mem_univ _)
      refine ⟨y, ker, ?_, trace⟩
      intro a i he
      have ha := (H.owns a _).mp (by simp [he] : (S.pos v a).isSome)
      have eq := (H.own_right (i := a)).mpr ⟨hj, ha.symm ▸ mem⟩
      simp [lab a i he, select, eq]
    · simp [nodes, hj] at hv
  · rintro (a|d) hd
    · exact (H.aux a hd).elim
    · exact h.pins _ hd
  · intro a nz
    by_cases he : H.owner a = r
    · exact ⟨by
        by_contra ha
        have zero : w (.inl a) = 0 := h.on a ha
        simp [select, zero] at nz, he⟩
    · simp [select, he] at nz
  · intro a
    by_cases he : H.owner a = r <;> simp [select, he, h.pos]

theorem Source.reports (h : H.Source w z) (r) :
    H.report r (H.select r w) = (H.slot r).trace z := by
  rcases r with a|j
  · cases he : S.pos H.u a with
    | none =>
      have hn : H.owner a ≠ .inl a := fun eq ↦ by
        have hp := (H.owns a _).mpr (H.own_left.mp eq).2
        simp [he] at hp
      funext i
      fin_cases i <;> simp [report, slot, he, select, hn, Slot.trace]
    | some i =>
      have eq := (H.own_left (i := a) (a := a)).mpr ⟨rfl, (H.owns a _).mp (by simp [he])⟩
      simp [report, slot, he, select, eq, Slot.trace, h.lab a i he]
  · by_cases hj : S.incident H.u j
    · funext i
      simpa [report, slot, hj, Traces.port, select] using (h.trace j hj i).symm
    · simp [report, hj, slot, H.valid.off _ _ hj, Slot.trace]

theorem Source.bound {n : ℕ} (h : H.Source w z) (ρ : Coordinates N k ≃ Fin n)
    {y : Fin n → ℝ} (hy : ∀ d, y (ρ d) = (w d : ℝ)) (r) (i : Fin 3) :
    |(((H.slot r).trace z i : ℤ) : ℝ)| ≤ |y (tag ρ r i)| := by
  rw [← h.reports]
  rcases r with a|j
  · by_cases he : H.owner a = .inl a <;> fin_cases i <;>
      simp [tag, report, select, he, hy]
  · by_cases hj : S.incident H.u j <;>
      simp [tag, report, select, hj, hy, Traces.port]

end GroupOptimization.GeneralDeltaIP.Packing.Hub
