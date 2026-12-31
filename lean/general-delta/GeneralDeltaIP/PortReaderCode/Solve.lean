import GeneralDeltaChallenges.PortEncode
import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.Cap.Duality
import GeneralDeltaIP.Pivot.Program

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart.ReadersProof

open Matrix IP GroupSFM GroupSFM.Machine Binary
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

variable {p n : ℕ}

private def selector (J : Fin p → Fin n) : Matrix (Fin n) (Fin p) ℤ :=
  (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id J

private theorem right {H : Matrix (Fin p) (Fin n) ℤ}
    (full : LinearIndependent ℚ (overQ H).row) (tu : H.IsTotallyUnimodular) :
    H * (selector (Normal.cols full) * IP.Lattice.numerator (Normal.block full)) = 1 := by
  have eq : H * selector (Normal.cols full) = Normal.block full := by
    ext i j
    simp [Normal.block,selector,Matrix.mul_apply,Matrix.one_apply]
  have unit : (Normal.block full).det.natAbs = 1 := by
    refine le_antisymm ?_ (Int.natAbs_pos.mpr (Normal.nonsingular full))
    obtain ⟨s,hs⟩ := (isTotallyUnimodular_iff_fintype _).mp tu (Fin p) id (Normal.cols full)
    rw [Normal.block,← hs]
    cases s <;> decide
  rw [← Matrix.mul_assoc,eq,← mul_eq_one_comm,IP.Lattice.numerator_mul,unit]
  simp

private theorem transfer {r : ℕ} {H : Matrix (Fin r) (Fin n) ℤ}
    {x y : Fin n → ℤ} (eq : independent H *ᵥ x = independent H *ᵥ y) :
    H *ᵥ x = H *ᵥ y := by
  have ker {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : A *ᵥ (x-y) = 0 ↔
      (fun i ↦ ((x-y) i : ℚ)) ∈ dual (Cap.rowSpace A) := by
    rw [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply,funext_iff,funext_iff]
    exact forall_congr' fun i ↦ by
      rw [Pi.zero_apply,Pi.zero_apply,← Int.cast_eq_zero (α := ℚ)]
      exact iff_of_eq (congrArg (· = (0 : ℚ)) ((Int.castRingHom ℚ).map_mulVec A (x-y) i))
  rw [← sub_eq_zero,← mulVec_sub,ker H,← (sameRows H).2,← ker,mulVec_sub,eq,sub_self]

variable {Ω : Type} {E : Env Ω} {r N : Ω → ℕ}

private theorem rightCode {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (tu : ∀ i, (H i).IsTotallyUnimodular) :
    ∃ X : ∀ i, Matrix (Fin (N i)) (Fin (r i)) ℤ,
      SP E (fun i ↦ .integerMatrix (X i)) ∧ ∀ i, H i * X i = 1 := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  have tr := mat.transposed size
  have ids := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have sel : SP E (fun i ↦ .mat (overQ (selector (Normal.cols (full i))))) := by
    refine (size.identityMatrix.pickColumns ids).congr fun i ↦ congrArg Value.mat ?_
    ext a b
    simp [selector,Normal.cols,overQ,Matrix.one_apply]
  have block : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := mat.pickColumns ids
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Normal.nonsingular (full i)))
  refine ⟨_,?_,fun i ↦ right (full i) (tu i)⟩
  exact (sel.matrixMul inv.snd block.len).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

theorem solve {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {b : ∀ i, Fin (r i) → ℤ}
    (size : SP E (fun i ↦ .idx (N i))) (data : SP E (fun i ↦ .integerMatrix (H i)))
    (rhs : SP E (fun i ↦ .integerVector (b i)))
    (tu : ∀ i, (H i).IsTotallyUnimodular)
    (consistent : ∀ i, ∃ x, H i *ᵥ x = b i) :
    ∃ x : ∀ i, Fin (N i) → ℤ, SP E (fun i ↦ .integerVector (x i)) ∧
      ∀ i, H i *ᵥ x i = b i ∧ (b i = 0 → x i = 0) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data
  let J i := Greedy.order (overQ (H i)) ∅ rfl
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  obtain ⟨X,Xcode,inv⟩ := rightCode (H := fun i ↦ independent (H i)) size (mat.pickRows ids)
    (fun i ↦ (sameRows _).1) (fun i ↦ (tu i).submatrix _ _)
  let u := fun i ↦ b i ∘ J i
  have ucode : SP E (fun i ↦ .integerVector (u i)) := by
    refine ids.len.vector fun F l j ↦ ?_
    exact (rhs.pull l).get (i := fun i ↦ J i.1 i.2) ((ids.pull l).get (i := fun i ↦ i.2) j)
  refine ⟨fun i ↦ X i *ᵥ u i, ?_, ?_⟩
  · have xm : SP E (fun i ↦ .mat (overQ (X i))) := Xcode
    refine size.vector fun F l j ↦ ?_
    exact (((xm.pull l).line j).dot (ucode.pull l)).congr fun i ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_mulVec (X i.1) (u i.1) i.2).symm
  intro i
  constructor
  · obtain ⟨y,hy⟩ := consistent i
    refine Eq.trans (transfer (H := H i) ?_) hy
    rw [mulVec_mulVec,inv,one_mulVec]
    change b i ∘ J i = _
    rw [← hy]
    rfl
  intro h
  simp [u,h]

end GroupOptimization.GeneralDeltaIP.PortChart.ReadersProof
