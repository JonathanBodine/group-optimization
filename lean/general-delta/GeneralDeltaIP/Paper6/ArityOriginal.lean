import GeneralDeltaIP.Paper6.ArityCost

/-! # Private and public row combinations on the original columns -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

variable [Fintype I] [DecidableEq I]

def permits (A : Panel Y t h m n) (x : Fin t → ℚ) (w : Physical n Y → ℚ) :=
  x ᵥ* native A.fixed = w ∘ Sum.inr ∧
    ∀ i, (A.block i).permits (price x ∘ A.labels i) (fun j ↦ w (.inl ⟨i,j⟩))

theorem prices (x : Fin t → ℚ) (w : Physical n Y → ℚ) :
    permits A x w ↔ ∃ z, z ∘ Sum.inl = x ∧ z ᵥ* A.matrix = w := by
  let L := Matrix.of fun (j : Fin t) (e : Bundle n) ↦ A.readings e.1 j e.2
  have cost (i : I) (j : Fin (n i)) :
      (x ᵥ* L) ⟨i,j⟩ = (pin (price x ∘ A.labels i) ᵥ* rat (A.block i).P) j :=
    congrFun (price_rows x i) j
  constructor
  · rintro ⟨out,localRows⟩
    choose y he using fun i ↦ (mem_rows _ _).mp (localRows i)
    let z : Fin t ⊕ PortMinor.Rows h → ℚ := Sum.elim x fun ij ↦ y ij.1 ij.2
    refine ⟨z,rfl,?_⟩
    rw [Panel.matrix,vecMul_fromBlocks,vecMul_zero,add_zero]
    ext (⟨i,j⟩|j)
    · change (x ᵥ* L) ⟨i,j⟩ + (z ∘ Sum.inr ᵥ* privateRows A.privatePart) ⟨i,j⟩ = _
      rw [cost,readPrivate]
      change _ + (y i ᵥ* rat (A.block i).M) j = _
      rw [he i,Pi.sub_apply]
      exact add_sub_cancel _ _
    exact congrFun out j
  rintro ⟨z,hz,rfl⟩
  rw [Panel.matrix,vecMul_fromBlocks,vecMul_zero,add_zero,hz]
  refine ⟨rfl,fun i ↦ (mem_rows _ _).mpr ⟨fun j ↦ z (.inr ⟨i,j⟩),?_⟩⟩
  ext j
  rw [Pi.sub_apply]
  change _ = ((x ᵥ* L) ⟨i,j⟩ + (z ∘ Sum.inr ᵥ* privateRows A.privatePart) ⟨i,j⟩) - _
  rw [cost,readPrivate]
  exact (add_sub_cancel_left _ _).symm

theorem original (w : Physical n Y → ℚ) :
    w ∈ Display.space A.matrix ↔ ∃ x, permits A x w := by
  have mem : w ∈ Display.space A.matrix ↔ ∃ z, z ᵥ* A.matrix = w := by
    simp only [Display.space,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
    rfl
  rw [mem]
  exact ⟨fun ⟨z,h⟩ ↦ ⟨_,(prices _ _).mpr ⟨z,rfl,h⟩⟩,
    fun ⟨x,h⟩ ↦ (prices x _).mp h |>.imp fun _ a ↦ a.2⟩

theorem zero_price (ready : A.Ready) {x : Fin t → ℚ} (h : permits A x 0) : x = 0 := by
  obtain ⟨z,rfl,hz⟩ := (prices x _).mp h
  rw [vecMul_eq_sum] at hz
  ext j
  exact Fintype.linearIndependent_iff.mp ready.full z hz (.inl j)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
