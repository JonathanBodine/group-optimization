import GeneralDeltaIP.AstraEndpoints.Chain
import GeneralDeltaIP.AstraHost.Standard

/-! # Lemma 11.1. Read individual columns on the fundamental circuits. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Endpoints

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Circuits PortSign PortMinor

variable {p n m r k : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {I : Fin p → Fin n}
  {P : Matrix (Fin m) (Fin n) ℚ} {a : Fin k → Fin m → ℚ}

theorem columns (tu : T.IsTotallyUnimodular) (piv : T.submatrix id I = 1)
    (zero : ∀ i, P.col (I i) = 0) (hp : Permitted T P a) (f) (nz : P.col f ≠ 0) :
    ∃ i ∈ used T P a, ∃ j ∈ used T P a, P.col f = a i - a j := by
  have out : f ∉ Set.range I := by rintro ⟨i,rfl⟩; exact nz (zero i)
  obtain ⟨z,c,one,supp,_⟩ := ((Host.fundamental T tu).1 I (by simp [piv])).2.2 f out
  have h : P *ᵥ intVec ℚ z = P.col f := by
    ext s
    change ∑ j, P s j * (z j : ℚ) = P s f
    rw [sum_eq_single f]
    · simp [one]
    · intro j _ hj
      by_cases hz : z j = 0
      · simp [hz]
      obtain ⟨i,eq⟩ := (Set.mem_insert_iff.mp (supp hz)).resolve_left hj
      rw [← eq,show P s (I i) = 0 from congrFun (zero i) s,zero_mul]
    simp
  have read : Reads T P (P.col f) := ⟨z,c,h⟩
  obtain ⟨i,j,e⟩ := (hp _ read).resolve_left nz
  have ne : i ≠ j := fun hij ↦ nz (by rw [e,hij,sub_self])
  rw [e] at read
  exact ⟨i,⟨j,ne,read⟩,j,⟨i,ne.symm,read.reverse⟩,e⟩

def Composed (P : Matrix (Fin m) (Fin n) ℚ) (v : Fin (r+1) → Fin m → ℚ) :=
  ∃ A : Matrix (Fin r) (Fin n) ℤ, P = chain v * overQ A

theorem factor (tu : T.IsTotallyUnimodular) (piv : T.submatrix id I = 1)
    (zero : ∀ i, P.col (I i) = 0) (hp : Permitted T P a)
    (u : Fin (r+1) → Fin k) (hu : Set.range u = used T P a) : Composed P (a ∘ u) := by
  have h (j : Fin n) : ∃ z : Fin r → ℤ, chain (a ∘ u) *ᵥ intVec ℚ z = P.col j := by
    by_cases nz : P.col j = 0
    · exact ⟨0,by rw [nz,show intVec ℚ (0 : Fin r → ℤ) = 0 by ext; simp [intVec],mulVec_zero]⟩
    obtain ⟨l,hl,t,ht,e⟩ := columns tu piv zero hp j nz
    rw [← hu] at hl ht
    obtain ⟨s,rfl⟩ := hl
    obtain ⟨w,rfl⟩ := ht
    rw [e]
    exact integral (a ∘ u) s w
  choose z hz using h
  refine ⟨Matrix.of fun i j ↦ z j i,?_⟩
  ext i j
  exact (congrFun (hz j) i).symm

end GroupOptimization.GeneralDeltaIP.Astra.Endpoints
