import GeneralDeltaIP.AstraEndpoints.Pair

/-! # Lemma 11.1. The consecutive differences and integral interval coordinates. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Endpoints

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Circuits PortSign PortMinor

variable {p n m r k : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {I : Fin p → Fin n}
  {P : Matrix (Fin m) (Fin n) ℚ} {a : Fin k → Fin m → ℚ}

variable {v : Fin (r+1) → Fin m → ℚ}

def mark (i : Fin (r+1)) (j : Fin r) : ℚ := if j.val < i.val then -1 else 0

theorem step (i : Fin r) :
    mark i.castSucc - mark i.succ = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mark]
  by_cases g : j.val < i.val
  · simp [mark,h,g,Nat.lt_succ_of_lt g]
  have l : ¬ j.val < i.val + 1 := by omega
  simp [mark,h,g,l]

theorem displacement (v : Fin (r+1) → Fin m → ℚ) (i) :
    chain v *ᵥ mark i = v i - v 0 := by
  induction i using Fin.induction with
  | zero =>
    have eq : mark (0 : Fin (r+1)) = 0 := by ext; simp [mark]
    rw [eq,mulVec_zero,sub_self]
  | succ i ih =>
    have h : mark i.succ = mark i.castSucc - Pi.single i 1 := by
      rw [← step]; abel
    rw [h,mulVec_sub,mulVec_single_one,ih]
    change (v i.castSucc - v 0) - (v i.castSucc - v i.succ) = _
    abel

theorem integral (v : Fin (r+1) → Fin m → ℚ) (i j) :
    ∃ z : Fin r → ℤ, chain v *ᵥ intVec ℚ z = v i - v j := by
  let u := fun (i : Fin (r+1)) (l : Fin r) ↦ if l.val < i.val then (-1:ℤ) else 0
  have h : intVec ℚ (u i - u j) = mark i - mark j := by
    ext l
    by_cases hi : l.val < i.val <;> by_cases hj : l.val < j.val <;> simp [intVec,mark,u,hi,hj]
  exact ⟨u i - u j,by rw [h,mulVec_sub,displacement,displacement,sub_sub_sub_cancel_right]⟩

theorem independent (ha : AffineIndependent ℚ v) : Injective (chain v).mulVec := by
  obtain ⟨L,e⟩ := prescribe ha mark
  have eq (x : Fin r → ℚ) : L (chain v *ᵥ x) = x := by
    have d : chain v *ᵥ x = ∑ i, x i • (v i.castSucc - v i.succ) := by
      ext j
      simp [mulVec,chain,dotProduct,mul_comm]
    rw [d,map_sum]
    simp_rw [map_smul,e,step]
    ext j
    simp [Pi.single_apply]
  exact LeftInverse.injective (f := (chain v).mulVec) (g := L) eq

theorem rank_lower (ha : AffineIndependent ℚ v)
    (all : ∀ i j, i ≠ j → Reads T P (v i - v j)) : r ≤ P.rank := by
  have h (i : Fin r) : ∃ z, P *ᵥ z = (chain v).col i := by
    obtain ⟨z,_,e⟩ := all i.castSucc i.succ (by simp [Fin.ext_iff])
    exact ⟨_,e⟩
  choose z hz using h
  let W : Matrix (Fin n) (Fin r) ℚ := Matrix.of fun i j ↦ z j i
  have e : P * W = chain v := by ext i j; exact congrFun (hz j) i
  have hy := rank_mul_le_left P W
  rw [e] at hy
  have hq := mulVec_injective_iff.mp (independent ha)
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_cols,
    Fintype.card_fin] at hq
  exact hq.le.trans hy

end GroupOptimization.GeneralDeltaIP.Astra.Endpoints
