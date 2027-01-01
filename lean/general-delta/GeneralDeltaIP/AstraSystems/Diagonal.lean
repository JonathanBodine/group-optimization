import GeneralDeltaChallenges.AstraInterface
import GeneralDeltaIP.Binary.Duality

/-! # Lemma 3.3. Independence and membership in block-diagonal systems. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx


variable {n : ℕ}


namespace Factor

theorem row (P : Factor n) (x : Fin P.m → ℚ) :
    x ∈ P.F.space ↔ ∃ z, z ᵥ* P.mat = x := by
  have h {r : ℕ} (B : Matrix (Fin r) (Fin P.m) ℤ) (y : Fin P.m → ℚ) :
      y ∈ Cap.rowSpace B ↔ ∃ a, a ᵥ* overQ B = y := by
    simp only [Cap.rowSpace,Submodule.mem_span_range_iff_exists_fun,Matrix.vecMul_eq_sum]
    rfl
  simp only [Frame.space,Submodule.mem_sup,h,mat,vecMul_fromRows]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨Sum.elim v u,add_comm _ _⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,⟨z ∘ Sum.inr,rfl⟩,_,⟨z ∘ Sum.inl,rfl⟩,add_comm _ _⟩

theorem kernel (P : Factor n) (x : Fin P.m → ℚ) :
    x ∈ dual P.F.space ↔ P.mat *ᵥ x = 0 := by
  rw [mem_dual]
  constructor
  · intro h
    ext i
    exact h _ ((P.row _).mpr ⟨Pi.single i 1,by simp; rfl⟩)
  intro h y hy
  obtain ⟨z,rfl⟩ := (P.row y).mp hy
  rw [← dotProduct_mulVec, h, dotProduct_zero]

end Factor

namespace Bundle

variable (S : Bundle n)

theorem times (x : S.Col → ℚ) (P : ↥S) (i : P.val.Rows) :
    (S.system *ᵥ x) ⟨P,i⟩ = (P.val.mat *ᵥ (fun j ↦ x ⟨P,j⟩)) i := by
  simp only [mulVec,dotProduct,Fintype.sum_sigma,system]
  rw [sum_eq_single P]
  · simp [blockDiagonal'_apply_eq]
  · intro Q _ h
    simp [blockDiagonal'_apply, Ne.symm h]
  · simp

theorem combo (z : S.Row → ℚ) (P : ↥S) (i : Fin P.val.m) :
    (z ᵥ* S.system) ⟨P,i⟩ = ((fun j ↦ z ⟨P,j⟩) ᵥ* P.val.mat) i := by
  simp only [vecMul,dotProduct,Fintype.sum_sigma,system]
  rw [sum_eq_single P]
  · simp [blockDiagonal'_apply_eq]
  · intro Q _ h
    simp [blockDiagonal'_apply, h]
  · simp

theorem independent (ok : ∀ P ∈ S, P.legal) : LinearIndependent ℚ S.system.row := by
  rw [Fintype.linearIndependent_iff]
  rintro z hz ⟨P,i⟩
  have h : z ᵥ* S.system = 0 := by rw [vecMul_eq_sum]; exact hz
  have a : LinearIndependent ℚ P.val.mat.row := (ok _ P.property).2.2.2.1
  refine Fintype.linearIndependent_iff.mp a (fun j ↦ z ⟨P,j⟩) ?_ i
  have b : (fun j ↦ z ⟨P,j⟩) ᵥ* P.val.mat = 0 := funext fun j ↦ by
    rw [← S.combo,h];rfl
  rw [vecMul_eq_sum] at b
  exact b

theorem read_iff (x : Fin n → ℚ) (b : Bool) :
    S.reads x b ↔ ∀ P ∈ S, x ∘ P.labels ∈ polar b P.F.space := by
  cases b
  · simp only [reads,Bool.false_eq_true,ite_false,polar,Factor.row]
    constructor
    · rintro ⟨z,hz⟩ P h
      exact ⟨fun j ↦ z ⟨⟨P,h⟩,j⟩, funext fun j ↦ (S.combo z ⟨P,h⟩ j).symm.trans (congrFun hz _)⟩
    intro h
    choose z hz using fun P : ↥S ↦ h P.val P.property
    refine ⟨fun i ↦ z i.1 i.2,?_⟩
    ext ⟨P,i⟩
    rw [S.combo]
    exact congrFun (hz P) i
  simp only [reads,ite_true,polar,Factor.kernel]
  constructor
  · intro h P hP
    exact funext fun i ↦ (S.times _ ⟨P,hP⟩ i).symm.trans (congrFun h _)
  intro h
  ext ⟨P,i⟩
  rw [S.times]
  exact congrFun (h _ P.property) i

end Bundle

end GroupOptimization.GeneralDeltaIP.Astra.Systems
