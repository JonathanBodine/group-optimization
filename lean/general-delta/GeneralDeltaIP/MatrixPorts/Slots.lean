import GeneralDeltaIP.MatrixPorts.Words

/-!
# Scalar coordinates of a matrix bag

Shortness makes every nonempty slot a singleton. Disjointness and
coverage then associate one slot to each column. Transport the
allowed transfers through the padded singleton trace.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

def pad : ℤ →+ Transfer where
  toFun x := ![x, -x, 0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]

theorem tiny_pad {x : ℤ} (hx : |x| ≤ 1) : Tiny (pad x) := by
  change Tiny ![x, -x, 0]
  intro i
  fin_cases i <;> simp [hx]

structure Slots (D : Ports I a n) where
  owner : Fin a → I
  read : ∀ z j, D.read z (owner j) = pad (z j)
  all : ∀ i, (∀ z, D.read z i = 0) ∨ ∃ j, owner j = i
  rules : Rules a
  ok : ∀ j x, rules.ok j x ↔ D.allow (owner j) (pad x)

theorem slots (v : D.Valid (.matrix r A) K P) : Nonempty (Slots D) := by
  have short : ∀ i, (D.slot i).short := v.shape.2.2
  have split (i) : D.slot i = .empty ∨ ∃ j, D.slot i = .single j := by
    have h := short i
    cases hi : D.slot i with
    | empty => exact Or.inl rfl
    | single j => exact Or.inr ⟨j, rfl⟩
    | triple f => simp [hi, Slot.short] at h
  choose owner mem using v.cover
  have single (j) : D.slot (owner j) = .single j := by
    have hj := mem j
    rcases split (owner j) with h | ⟨l, h⟩
    · simp [h, Slot.uses] at hj
    · have : j = l := by simpa [h, Slot.uses] using hj
      rw [h, this]
  let U : Rules a :=
    { ok := fun j x ↦ D.allow (owner j) (pad x)
      zero := fun j ↦ by rw [map_zero]; exact v.zero _
      add := fun j x y hx hy ↦ by rw [map_add]; exact v.add _ _ _ hx hy }
  refine ⟨⟨owner, ?_, ?_, U, fun _ _ ↦ Iff.rfl⟩⟩
  · intro z j
    rw [Ports.read, single]
    rfl
  intro i
  rcases split i with h | ⟨j, h⟩
  · exact Or.inl fun z ↦ by rw [Ports.read, h]; rfl
  refine Or.inr ⟨j, ?_⟩
  by_contra ne
  exact Set.disjoint_left.mp (v.apart _ _ ne) (mem j) (by simp [h, Slot.uses])

theorem matrix_kernel (x : Fin a → ℤ) : Kernel (.matrix r A) x ↔ A *ᵥ x = 0 := by
  have eq : A.map (Int.castRingHom ℤ) = A := by ext; simp
  rw [Kernel, eq]

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts
