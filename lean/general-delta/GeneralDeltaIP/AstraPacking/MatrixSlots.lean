import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaIP.MatrixTables.Slots

/-! # Theorem 17.3. Reading matrix slots with group labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
open Finset Matrix Packing Assembly Gain
open scoped Classical

variable {I G : Type} [AddCommGroup G] {a r m q : ℕ}
    {P : Book I a G} {A : Matrix (Fin r) (Fin a) ℤ}

open Packing.MatrixPorts (pad)

/- Specialize the short-slot arguments of MatrixTables.Slots to the
one-sided set of high transfers. Only zero needs to be high. -/
theorem split (short : ∀ i, (P.slot i).short) (i : I) :
    (∀ z, P.read z i = 0) ∨ ∃ j, j ∈ (P.slot i).uses ∧ ∀ z, P.read z i = pad (z j) := by
  have h := short i
  cases hi : P.slot i with
  | empty => exact Or.inl fun z ↦ by rw [Slots.read, hi]; rfl
  | single j => exact Or.inr ⟨j, by simp [Slot.uses], fun z ↦ by rw [Slots.read, hi]; rfl⟩
  | triple f => simp [hi, Slot.short] at h

theorem read_sum (short : ∀ i, (P.slot i).short) {m : ℕ} (x : Fin m → Fin a → ℤ) (i : I) :
    P.read (∑ j, x j) i = ∑ j, P.read (x j) i := by
  rcases split short i with zero | ⟨j, _, eq⟩
  · simp [zero]
  simp_rw [eq]
  rw [Finset.sum_apply, map_sum]

def low [Fintype I] (P : Book I a G) (x : Fin a → ℤ) :=
  univ.filter (fun i ↦ P.read x i ∉ (P.entry i).high)

theorem low_card [Fintype I] (short : ∀ i, (P.slot i).short) (x : Fin a → ℤ) :
    (low P x).card ≤ (univ.filter (fun j ↦ x j ≠ 0)).card := by
  choose owner mem using P.cover
  refine (card_le_card (t := (univ.filter (fun j ↦ x j ≠ 0)).image owner) ?_).trans card_image_le
  intro i hi
  have nz : P.read x i ≠ 0 := fun eq ↦ (mem_filter.mp hi).2 (eq.symm ▸ (P.entry i).free)
  rcases split short i with zero | ⟨j, hj, read⟩
  · exact (nz (zero x)).elim
  refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, fun e ↦ nz ?_⟩, ?_⟩
  · rw [read, e, map_zero]
  by_contra ne
  exact Set.disjoint_left.mp (P.apart _ _ ne) (mem j) hj

/-- The zero transfer contributes nothing. On a nonzero singleton,
multiply the label by the signed fraction of the coordinate retained. -/
theorem charge (short : ∀ i, (P.slot i).short) {i : I} {z : Fin a → ℤ} {b : G}
    (ok : (P.entry i).allow (P.read z i) b) :
    ∃ e : (Fin a → ℤ) →+ G, e z = b ∧ ∀ x : Fin a → ℤ,
      (∀ j, min 0 (z j) ≤ x j ∧ x j ≤ max 0 (z j)) →
      (P.read x i = 0 ∧ e x = 0) ∨ (P.read x i = P.read z i ∧ e x = b) := by
  rcases split short i with zero | ⟨j, _, read⟩
  · rw [zero] at ok
    exact ⟨0, ((P.entry i).trivial _ ok).symm, fun x _ ↦ .inl ⟨zero x, rfl⟩⟩
  let e : (Fin a → ℤ) →+ G :=
    { toFun := fun x ↦ (x j * z j) • b
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, add_smul] }
  have bound : |z j| ≤ 1 := by
    have h := (P.entry i).small _ _ ok
    rw [read] at h
    exact h 0
  have ez : e z = b := by
    change (z j * z j) • b = b
    have := abs_le.mp bound
    rcases (show z j = 0 ∨ z j = 1 ∨ z j = -1 by omega) with he | he | he
    · rw [read, he, map_zero] at ok
      simp [(P.entry i).trivial _ ok]
    · simp [he]
    simp [he]
  refine ⟨e, ez, fun x box ↦ ?_⟩
  have := abs_le.mp bound
  have := box j
  rcases (show x j = 0 ∨ x j = z j by omega) with h | h
  · exact .inl ⟨by rw [read, h, map_zero], by simp [e, h]⟩
  exact .inr ⟨by rw [read, read, h], by simpa [e, h] using ez⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.MatrixCase
