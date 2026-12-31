import GeneralDeltaIP.MatrixTables.Size
import GeneralDeltaIP.MatrixTables.Slots

/-! # Selecting a marked atom

The extended slot charges add over the conformal atoms. At least one
atom therefore carries nonzero value. Its low transfers form a subset
of the original low transfers and use at most six positions.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixTables

open Finset Matrix Assembly Gain

variable {I G : Type} [Fintype I] [AddCommGroup G] {a r : ℕ}
    {P : Tables I a G} {A : Matrix (Fin r) (Fin a) ℤ}

theorem select (shape : P.Shape (.matrix r A)) {z : Fin a → ℤ} {τ : I → Tag G}
    (ker : Kernel (.matrix r A) z) (ok : ∀ i, (P.entry i).allow (P.read z i) (τ i))
    (nz : ∑ i, (τ i).2 ≠ 0) :
    ∃ (x : Fin a → ℤ) (b : I → Tag G), A *ᵥ x = 0 ∧ (∀ i, (P.entry i).allow (P.read x i) (b i)) ∧
      (∑ i, (b i).2) ≠ 0 ∧ low P x ⊆ low P z ∧ (low P x).card ≤ 6 := by
  classical
  have short : ∀ i, (P.slot i).short := shape.2.2
  choose e full part using fun i ↦ charge short (ok i)
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization A shape.1 z ((MatrixPorts.matrix_kernel z).mp ker)
  have eq : ∑ j, f j = z := by
    funext l
    rw [Finset.sum_apply, total]
  have sum : ∑ j, ∑ i, (e i (f j)).2 = ∑ i, (τ i).2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← Prod.snd_sum, ← map_sum, eq, full]
  obtain ⟨j, _, ne⟩ := exists_ne_zero_of_sum_ne_zero (sum.trans_ne nz)
  refine ⟨f j, fun i ↦ e i (f j), (atoms j).ker, ?_, ne, ?_,
    (low_card short _).trans (size shape.1 shape.2.1 (atoms j))⟩
  · intro i
    dsimp only
    rcases part i (f j) (box j) with ⟨zero, tag⟩ | ⟨read, tag⟩
    · rw [zero, tag]
      exact (P.entry i).zero
    rw [read, tag]
    exact ok i
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, fun h ↦ (mem_filter.mp hi).2 ?_⟩
  rcases part i (f j) (box j) with ⟨zero, _⟩ | ⟨read, _⟩
  · rw [zero]
    exact (P.entry i).high.zero_mem
  rwa [read]

end GroupOptimization.GeneralDeltaIP.Packing.MatrixTables
