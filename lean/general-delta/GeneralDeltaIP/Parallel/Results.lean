import GeneralDeltaIP.Parallel.Basis
import GeneralDeltaIP.Parallel.Kernel
import GeneralDeltaIP.NestedFits.Results
import GeneralDeltaIP.WireRestriction.Core

/-! # Parallel families under signed copies and restrictions

The partition pulls back along the column map. On each block a
surjection induces a surjection, while an increasing embedding
selects a subset in exactly its original order.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Gain

variable {N n h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)} {P : Family}

private theorem preimage_compl (π : Fin n → Fin N) (B : Finset (Fin N)) :
    univ \ (univ.filter fun i ↦ π i ∈ B) = univ.filter fun i ↦ π i ∈ univ \ B := by
  ext i
  simp

private theorem copy_block (closed : CopyClosed P) (fit : Fits P (restrictCols B T))
    (s : Fin N → ℤ) (hs : ∀ i, |s i| = 1) (π : Fin n → Fin N) (onto : Function.Surjective π) :
    Fits P (restrictCols (univ.filter fun i ↦ π i ∈ B) ((signedCols T s).submatrix id π)) := by
  let C := univ.filter fun i ↦ π i ∈ B
  let b := B.orderEmbOfFin rfl
  let c := C.orderEmbOfFin rfl
  have mem (i) : π (c i) ∈ Set.range b := by
    rw [show Set.range b = (B : Set (Fin N)) from range_orderEmbOfFin _ _]
    exact (mem_filter.mp (C.orderEmbOfFin_mem rfl i)).2
  choose f eq using mem
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨x, hx⟩ := onto (b j)
    have inC : x ∈ Set.range c := by
      rw [show Set.range c = (C : Set (Fin n)) from range_orderEmbOfFin _ _]
      exact mem_filter.mpr ⟨mem_univ _, hx.symm ▸ B.orderEmbOfFin_mem rfl j⟩
    obtain ⟨i, rfl⟩ := inC
    exact ⟨i, b.injective ((eq i).trans hx)⟩
  have same : restrictCols C ((signedCols T s).submatrix id π) =
      (signedCols (restrictCols B T) (s ∘ b)).submatrix id f := by
    ext i j
    exact congrArg (signedCols T s i) (eq j).symm
  rw [same]
  exact closed _ fit (s ∘ b) (fun i ↦ hs _) f surj

theorem parallelCopies : ParallelCopies := by
  intro P Q cp cq N h n T fit s hs π onto
  obtain ⟨B, sep, left, right⟩ := parallel_of_fit fit
  refine ⟨_, _, rfl, _, (sep.sign s).read π, copy_block cp left s hs π onto, ?_⟩
  rw [preimage_compl]
  exact copy_block cq right s hs π onto

private theorem restrict_block (closed : RestrictClosed P) (fit : Fits P (restrictCols B T))
    (F : Finset (Fin N)) : Fits P (restrictCols (Wiring.keep F B) (restrictCols F T)) := by
  rw [fits_nested, Wiring.image_keep, inter_comm, ← Wiring.image_keep B F, ← fits_nested]
  exact closed _ fit _

theorem parallelRestriction : ParallelRestriction := by
  intro P Q cp cq N h T fit F
  obtain ⟨B, sep, left, right⟩ := parallel_of_fit fit
  refine ⟨_, _, rfl, _, sep.read (F.orderEmbOfFin rfl), restrict_block cp left F, ?_⟩
  rw [preimage_compl]
  exact restrict_block cq right F

end GroupOptimization.GeneralDeltaIP.Flow
