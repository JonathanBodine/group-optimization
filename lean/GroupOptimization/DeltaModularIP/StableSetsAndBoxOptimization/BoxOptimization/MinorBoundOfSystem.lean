import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.ThreeTerminalsAndTheMinorSetHelpers
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.BoxOptimization.Definitions
import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeAuto

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open Shared.splittingFromLongestPartitions_aux_Proof
open private largeWidthForcesMarkedPacking_aux_Proof.largeWidthForcesMarkedPacking_aux_max
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

namespace minorBoundOfSystem_aux_Proof

open Shared Shared.Gain Finset

variable {S : TUBlocks n} {r : ℕ}

private theorem minorBoundOfSystem_aux_shape_full (hS : SignedCycles.System S) {z : Fin n → ℤ}
    (cz : Circuits.Circuit (Circuits.null S.M) z) :
    threeTerminalsAndTheMinorSet_aux_signed.shape S id (S.P *ᵥ z) := by
  obtain ⟨l, y, cy, eq, _⟩ := minorBoundOfSystem_aux_local hS cz
  rw [eq]
  rcases hS.2.2 l y cy with h|⟨x, hx, v, hv, h⟩
  · exact Or.inl h
  rw [h]
  rcases hx with ⟨_, rfl⟩ | ⟨u, a, hu, rfl⟩ <;>
    rcases hv with ⟨_, rfl⟩ | ⟨w, b, hw, rfl⟩
  · exact Or.inl (sub_self _)
  · refine Or.inr (Or.inl ⟨w, -b, ?_⟩)
    ext; simp [signedUnit]; split <;> simp
  · exact Or.inr (Or.inl ⟨u, a, sub_zero _⟩)
  · by_cases ne : u = w
    · subst w
      obtain rfl := Option.some.inj (hu.symm.trans hw)
      exact Or.inl (sub_self _)
    refine Or.inr (Or.inr ⟨u, w, a, -b, ne, ?_, minorBoundOfSystem_aux_pair hu hw ne⟩)
    ext; simp [signedUnit, sub_eq_add_neg]; split <;> simp

private theorem minorBoundOfSystem_aux_signed {f : Fin r → Fin S.v} (inj : Function.Injective f)
    {q : ℕ} (pack : S.linkGraph.PackingAtMost q) (A : Matrix (Fin r) (Fin r) ℤ)
    (shape : ∀ e, threeTerminalsAndTheMinorSet_aux_signed.shape S f (A e)) : A.det.natAbs ≤ 2 ^ q := by
  by_cases nz : A.det = 0
  · simp [nz]
  rw [ThreeRead.signedDet A (fun i ↦ threeTerminalsAndTheMinorSet_aux_signed.simple (shape i)) nz]
  apply Nat.pow_le_pow_right (by decide)
  apply (threeTerminalsAndTheMinorSet_aux_signed.upper (C := Finset.univ) inj
    (fun _ ↦ Finset.mem_univ _) A shape nz).trans
  by_contra! lt
  obtain ⟨Z,neg,dis⟩ := threeTerminalsAndTheMinorSet_aux_signed.pick (S := S) (C := Finset.univ)
    (show q + 1 ≤ SignedCycles.packing S Finset.univ from lt)
  exact pack ⟨Z,fun i ↦ (neg i).1,dis⟩

open private pivot from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

private theorem minorBoundOfSystem_aux_minors {h q : ℕ} {M : Matrix (Fin h) (Fin n) ℤ}
    {P : Matrix (Fin r) (Fin n) ℤ} {g : Fin r → Fin S.v} (emb : Function.Injective g)
    (pack : S.linkGraph.PackingAtMost q)
    (tu : TU M) (exports : ∀ z, Circuits.Circuit (Circuits.null M) z →
      threeTerminalsAndTheMinorSet_aux_signed.shape S g (P *ᵥ z))
    (f : Fin h ⊕ Fin r → Fin n) :
    ((fromRows M P).submatrix id f).det.natAbs ≤ 2 ^ q := by
  by_cases hf : ((fromRows M P).submatrix id f).det = 0
  · simp [hf]
  obtain ⟨I, J, hI, he⟩ := pivot f hf
  have inj : Function.Injective (Sum.elim I J) := by
    intro i j eq
    by_contra hn
    have hz : ((fromRows M P).submatrix id (Sum.elim I J)).det = 0 :=
      det_zero_of_column_eq hn (by simp [eq])
    rw [hz, abs_zero, abs_eq_zero] at he
    exact hf he
  have hi : Function.Injective I := fun _ _ e ↦ Sum.inl.inj (inj e)
  have hj (j) : J j ∉ Set.range I := by
    rintro ⟨i, e⟩
    exact Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) e)
  have unit : IsUnit (M.submatrix id I).det := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    refine le_antisymm ?_ (Int.natAbs_pos.mpr hI)
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin h) id I
    rw [← hs]
    cases s <;> decide
  let _ : Invertible (M.submatrix id I) := invertibleOfIsUnitDet _ unit
  choose z circ exp using fun j ↦ Flow.Export.fundamental tu hi (hj j) P
  let D := Matrix.of fun i j ↦ (P *ᵥ z j) i
  have hd : D.det.natAbs ≤ 2^q := by
    rw [← det_transpose]
    exact minorBoundOfSystem_aux_signed emb pack Dᵀ (fun i ↦ exports _ (circ i))
  have block : (fromRows M P).submatrix id (Sum.elim I J) =
      fromBlocks (M.submatrix id I) (M.submatrix id J)
        (P.submatrix id I) (P.submatrix id J) := by
    ext (i | i) (j | j) <;> rfl
  have res : P.submatrix id J - P.submatrix id I * ⅟(M.submatrix id I) *
      M.submatrix id J = D := by
    ext i j
    exact (congrFun (exp j) i).symm
  rw [block, det_fromBlocks₁₁, res] at he
  have eq := congrArg Int.natAbs he
  rw [Int.natAbs_abs, Int.natAbs_abs, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp unit,
    one_mul] at eq
  exact eq.trans_le hd

private theorem minorBoundOfSystem_aux_bound {q : ℕ} (hS : SignedCycles.System S)
    (hH : S.linkGraph.PackingAtMost q) : μ (row (S.M.fromRows S.P)) ≤ 2^q := by
  obtain ⟨t, g, basis⟩ := Cap.exists_presentation_submatrix S.M
  let U := S.M.submatrix g id
  let Q := Complement.extra U S.P
  have add := Complement.correct U S.P basis.1
  have orig : row (S.M.fromRows S.P) = Cap.rowSpace (stack S.M S.P) :=
    StackedBound.span_of_stack _ _
  have pres : Cap.Presents (stack U Q) (row (S.M.fromRows S.P)) := by
    rw [orig, Complement.stack_space]
    exact ⟨add.full, add.span.trans (congrArg (· ⊔ Cap.rowSpace S.P) basis.2)⟩
  apply Cap.rho_le_iff.mpr
  refine ⟨_, _, pres, fun I ↦ (Nat.div_le_self _ _).trans ?_⟩
  rw [Cap.magnitude, ← StackedBound.pivot_det]
  let f := (Complement.added (Complement.retained U S.P)).orderEmbOfFin rfl
  have eq : Circuits.null U = Circuits.null S.M := by
    ext x
    exact ⟨fun h ↦ real_kernel_mono basis.2.ge h, fun h ↦ real_kernel_mono basis.2.le h⟩
  refine minorBoundOfSystem_aux_minors f.injective hH
    ((minorBoundOfSystem_aux_private hS).submatrix g id) ?_ _
  intro z hz
  rw [eq] at hz
  exact threeTerminalsAndTheMinorSet_aux_signed.subshape f.injective (minorBoundOfSystem_aux_shape_full hS hz)

end minorBoundOfSystem_aux_Proof

/-- Lemma 18.1 (Minor bound of a system). The maximal-minor ratios of the row
space and kernel agree and are at most 2^q. The rows may be dependent. -/
theorem minorBoundOfSystem {n : ℕ} (q : ℕ) (S : TUBlocks n) (hS : S.System)
    (hH : S.linkGraph.PackingAtMost q) :
    μ (row (S.M.fromRows S.P)) = μ (kernel (S.M.fromRows S.P)) ∧
      μ (kernel (S.M.fromRows S.P)) ≤ 2^q := by
  have duality := minorBoundOfSystem_aux_dual S
  rw [← duality, (latticeBasesAndDuality _).2.2.1]
  exact ⟨rfl, minorBoundOfSystem_aux_Proof.minorBoundOfSystem_aux_bound
    (S := S) ⟨hS.1, hS.2.1, hS.2.2.2⟩ hH⟩

end GroupOptimization.DeltaModularIP.StableBox
end
