import GeneralDeltaIP.Paper6.ArityPowers
import GeneralDeltaChallenges.PortMultiple
import GeneralDeltaChallenges.Display

/-! # Simultaneous reading of the expanded and compact signed charts -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

open PortMinor

variable {I Y : Type} [Fintype I] [DecidableEq I] {E : I → Type} [∀ i, Fintype (E i)]
  {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ)

theorem readPrivate (y : PortMinor.Rows p → ℚ) (i : I) (j : E i) :
    (y ᵥ* privateRows P) ⟨i,j⟩ = ((fun a ↦ y ⟨i,a⟩) ᵥ* rat (P i).T) j := by
  rw [vecMul,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [privateRows,vecMul,dotProduct,rat]
  · intro a _ ne
    simp [privateRows,ne]
  simp

theorem renders (w : (Σ i, E i) ⊕ Y → ℚ) :
    w ∈ Display.space (PortMinor.expanded P C) ↔
    ∃ x : Fin t → ℚ, x ᵥ* C = w ∘ Sum.inr ∧ ∀ i,
      (fun j ↦ w (.inl ⟨i,j⟩)) - x ᵥ* PortMinor.inject (P i).a (P i).b (P i).u (P i).v ∈
        Cap.rowSpace (P i).T := by
  have mem : w ∈ Display.space (PortMinor.expanded P C) ↔
      ∃ z, z ᵥ* PortMinor.expanded P C = w := by
    simp only [Display.space,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
    rfl
  rw [mem]
  constructor
  · rintro ⟨z,rfl⟩
    rw [expanded,vecMul_fromBlocks,vecMul_zero,add_zero]
    refine ⟨z ∘ Sum.inl,rfl,fun i ↦ (mem_rows _ _).mpr ⟨fun a ↦ z (.inr ⟨i,a⟩),?_⟩⟩
    ext j
    rw [Pi.sub_apply]
    change _ = (_ + (z ∘ Sum.inr ᵥ* privateRows P) ⟨i,j⟩) - _
    rw [readPrivate]
    exact (add_sub_cancel_left _ _).symm
  rintro ⟨x,extC,privateMem⟩
  choose y eq using fun i ↦ (mem_rows _ _).mp (privateMem i)
  let z : Fin t ⊕ PortMinor.Rows p → ℚ := Sum.elim x fun ij ↦ y ij.1 ij.2
  refine ⟨z,?_⟩
  rw [expanded,vecMul_fromBlocks,vecMul_zero,add_zero]
  ext (⟨i,j⟩ | j)
  · change (x ᵥ* readings P) ⟨i,j⟩ + (z ∘ Sum.inr ᵥ* privateRows P) ⟨i,j⟩ = _
    rw [readPrivate]
    change (x ᵥ* readings P) ⟨i,j⟩ + (y i ᵥ* rat (P i).T) j = _
    rw [eq i,Pi.sub_apply]
    exact add_sub_cancel _ _
  exact congrFun extC j

theorem compact_full
    (h : ∀ x : Fin t → ℚ, x ᵥ* C = 0 →
      (∀ i, x ⬝ᵥ (P i).u = 0 ∧ x ⬝ᵥ (P i).v = 0) → x = 0) :
    LinearIndependent ℚ (compact P C).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro x eq i
  have all : x ᵥ* compact P C = 0 := by rw [vecMul_eq_sum]; exact eq
  rw [compact,vecMul_fromCols] at all
  have out : x ᵥ* C = 0 := funext fun j ↦ congrFun all (.inr j)
  exact congrFun (h x out fun j ↦
    ⟨congrFun all (.inl (j,0)),congrFun all (.inl (j,1))⟩) i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
