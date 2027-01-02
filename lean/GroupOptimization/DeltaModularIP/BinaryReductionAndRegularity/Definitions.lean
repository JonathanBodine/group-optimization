import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReduction
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

/-!
# Arithmetic of the binary reduction and distance to regularity (Sections 5 and 6)

In Definition 5.1 (Layers), the layer number is the maximum number of nonregular
layers over ordered partitions, allowing empty parts. `BinaryStructure` also defines
the spread, signed rank drop, branch-width and the objects of Definition 6.9.
The shared modules give the binary reductions, displays, matroids and sum trees.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine

namespace SignedSumTree

variable {n b l : ℕ} (S : SignedSumTree n b l)

/-- Paper II, Theorem 5.1. Intermediate display with register-valued endpoints. -/
def modelCode {c : ℕ} (M : BagModel c) : Value :=
  displayCode (fun G ↦ .signedGraph G) M

/-- Intermediate packing of the Paper II display, before constructing the
index arrays required by `indexedEncode`. -/
def encode : Value := S.pack modelCode

end SignedSumTree
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

theorem spread_attained (L : RationalSpace E) :
    ∃ x ∈ Cap.spectrum L, padicValNat 2 x = spread L :=
  Nat.sSup_mem ((Cap.spectrum_nonempty L).image (padicValNat 2))
    ((Cap.spectrum_finite L).image _).bddAbove

theorem drop_at_cut (L : RationalSpace E) (S : Set E) :
    0 ≤ rankDrop L S ∧
      (spread (proj L S) : ℤ) + spread (sect L Sᶜ) + rankDrop L S ≤ spread L := by
  obtain ⟨m, hm, hd, mul⟩ := Saturation.spectrum_cut_with_rank_loss L Sᶜ
  rw [compl_compl] at hd
  obtain ⟨x, hx, ex⟩ := spread_attained (proj L Sᶜᶜ)
  have eq (T : Set E) (inst : Fintype T) (hT : T = S) :
      @spread T inst (proj L T) = spread (proj L S) := by
    subst T
    exact congrArg (fun F ↦ @spread S F (proj L S)) (Subsingleton.elim _ _)
  rw [eq _ _ (compl_compl S)] at ex
  obtain ⟨y, hy, ey⟩ := spread_attained (sect L Sᶜ)
  have nx := (Cap.pos_of_mem_spectrum hx).ne'
  have ny := (Cap.pos_of_mem_spectrum hy).ne'
  have bound : multiplicity 2 (m * x * y) ≤ spread L :=
    le_csSup ((Cap.spectrum_finite L).image (padicValNat 2)).bddAbove
      ⟨_, mul x hx y hy, Nat.padicValNat_def⟩
  rw [Nat.multiplicity_mul (mul_ne_zero hm.ne' nx) ny, Nat.multiplicity_mul hm.ne' nx] at bound
  rw [Nat.padicValNat_def] at ex ey
  have hr : finrank (ZMod 2) (proj (bin L) S) ≤ finrank ℚ (proj L S) :=
    ((projectionsSectionsAndReduction.1 L S).2.2.2 2).2.2.2.2.1
  have hd' : finrank ℚ (proj L S) - finrank (ZMod 2) (proj (bin L) S) ≤ multiplicity 2 m :=
    (multiplicity_dvd_iff_le hm.ne').mp hd
  unfold rankDrop
  omega

theorem fano_not_regular : ¬ Binary.Regular fano := by
  apply Clique.fano fano 0 1 2 3 4 5 6
  · exact fun u v w ↦ ⟨_, ⟨![u, v, w], rfl⟩, rfl, rfl, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem fano_sum_nonregular {X : Type} {W : BinarySpace X} {m : ℕ}
    {kind : BinarySpace (Fin 7) → Prop} (h : FanoSum kind W m)
    (bad : ∀ U, kind U → ¬ Binary.Regular U) : NonregularSum W m := by
  induction h with
  | zero => exact .zero _
  | cons block _ ih => exact .cons (bad _ block) ih

theorem list_iff {r k : ℕ} (M : Matrix (Fin r) E ℤ)
    (x : Fin k → E → ZMod 2) (t : Fin k → Fin r → ZMod 2) :
    TriangularList Mᵀ x t ↔ Triangular.IsList M x t :=
  ⟨fun h ↦ ⟨h.cycle, h.apart, h.diagonal, h.upper⟩,
    fun h ↦ ⟨h.cycle, h.apart, h.diagonal, h.upper⟩⟩

theorem cross_list_iff {r k : ℕ} (M : Matrix (Fin r) E ℤ)
    (x : Fin k → E → ZMod 2) (t : Fin k → Fin r → ZMod 2) :
    CrossDisjointList Mᵀ x t ↔ Triangular.FullList M x t :=
  ⟨fun h ↦ ⟨(list_iff M x t).mp h.toTriangularList, h.cross⟩,
    fun h ↦ ⟨(list_iff M x t).mpr h.toIsList, h.cross⟩⟩

theorem packing_inequalities (V : BinarySpace E) :
    pack V ≤ triCross V ∧ triCross V ≤ tri V := by
  simp only [triCross, tri, cross_list_iff, list_iff]
  change pack V ≤ Triangular.sigma V ∧ Triangular.sigma V ≤ Triangular.tau V
  refine ⟨csSup_le' ?_, Triangular.sigma_le_tau V⟩
  rintro m ⟨X, _, W, ⟨Y, f, rfl⟩, blocks⟩
  have h := fano_sum_nonregular blocks (by
    rintro _ (rfl | rfl)
    · exact fano_not_regular
    · exact fun reg ↦ fano_not_regular (Binary.regular_dual_iff.mp reg))
  exact h.le_sigma.trans ((Triangular.sigma_copies_le _ f).trans
    (Triangular.sigma_sectionSpace_le V Yᶜ))

end GroupOptimization.DeltaModularIP
end
