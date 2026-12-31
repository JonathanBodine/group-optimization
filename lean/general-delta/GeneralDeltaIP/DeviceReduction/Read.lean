import GeneralDeltaIP.DeviceReduction.Node

/-! # Reading the central slots of a solution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l)

def decode (x : Fin n → ℤ) : Coordinates N l → ℤ := (P.L.sign * x) ∘ P.L.ρ

@[simp] theorem decode_orig (x : Fin n → ℤ) (i : Fin N) :
    P.decode x (.inl i) = P.L.sign (D.π i) * x (D.π i) := by rw [P.L.orig]; rfl

@[simp] theorem decode_link (x : Fin n → ℤ) (j i) :
    P.decode x (.inr (j,i)) = x (P.L.trace j i) := by
  simp [decode, Layout.trace, P.L.fixed]

theorem view {x : Fin n → ℤ} (ker : D.E *ᵥ x = 0) :
    ∃ z, Assembly.Kernel (P.L.S.display P.u) z ∧
      ∀ r, P.slots.read z r = P.signal r x := by
  obtain ⟨z,hz,real,link⟩ := ((P.L.read x).mp ker).1 P.u (mem_univ _)
  refine ⟨z,hz,?_⟩
  rintro (a|j)
  · change (P.hub.slot (.inl a)).trace z = _
    cases h : P.L.S.pos P.u a with
    | some i =>
      have own := (P.L.own a _).mp (by simp [h] : (P.L.S.pos P.u a).isSome)
      have he : P.hub.owner a = .inl a := P.hub.own_left.mpr ⟨rfl,own⟩
      have val : z i = P.decode x (.inl a) := real a i h
      rw [P.decode_orig] at val
      have sl : P.hub.slot (.inl a) = .single i := by simp [Hub.slot, hub, h]
      simp [sl, signal, Assembly.Slot.trace, clip, he, val]
    | none =>
      have he : P.hub.owner a ≠ .inl a := by
        intro own
        have := (P.L.own a _).mpr (P.hub.own_left.mp own).2
        change (P.L.S.pos P.u a).isSome at this
        simp [h] at this
      have sl : P.hub.slot (.inl a) = .empty := by simp [Hub.slot, hub, h]
      funext i
      fin_cases i <;> simp [sl, signal, Assembly.Slot.trace, clip, he]
  · change (P.L.S.slot P.u j).trace z = _
    by_cases hj : P.L.S.incident P.u j
    · funext i
      have he : (P.L.S.slot P.u j).trace z i = P.decode x (.inr (j,i)) := link j hj i
      simpa [signal, hj] using he
    · simp [signal, hj, P.L.valid.off _ _ hj, Assembly.Slot.trace]

theorem small {x : Fin n → ℤ} (atom : Atom D.E x) (r) : Tiny (P.signal r x) := by
  rcases r with a|j
  · intro i
    have le := atom.unit (D.π a)
    by_cases h : P.hub.owner a = .inl a <;> fin_cases i <;>
      simp [signal, clip, h, abs_mul, P.L.unit, le]
  · by_cases h : P.L.S.incident P.u j
    · simpa [Tiny, signal, h] using fun i ↦ atom.unit (P.L.trace j i)
    · simp [Tiny, signal, h]

theorem legal {x : Fin n → ℤ} (work : D.Work P.R x) (atom : Atom D.E x) (r) :
    P.Legal r x := by
  refine ⟨work.ker, ?_, fun a ha ↦ work.on a (mem_filter.mp ha).2.2⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  have := work.pos i
  have := abs_le.mp (atom.unit (D.π i))
  omega

theorem clip_sum (x : Fin n → ℤ) : ∑ r, P.clip r x = x ∘ D.π := by
  ext a
  simp [Finset.sum_apply, clip]

end GroupOptimization.GeneralDeltaIP.Packing.Node
