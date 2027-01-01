import GeneralDeltaChallenges.AstraLevels
import GeneralDeltaIP.CutEquivalence.Primitive

/-! # Claim 18.A. Matching the primitive direction, including the zero-row case. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

theorem useBound {b₀ : ℕ} (le : b₀ ≤ B) (split : Gain.Splits T W b₀) : Splitting T W B := by
  rintro u p n hu ⟨q,hp⟩ hn hg
  have ne : W *ᵥ u ≠ 0 := by
    intro he
    have e := congrArg (fun y ↦ q ⬝ᵥ y) (hg.symm.trans he)
    simp only [dotProduct_smul,hp,smul_eq_mul,mul_one,dotProduct_zero] at e
    omega
  obtain ⟨a,b,k,v,w,ha,hs,ok⟩ := split u hu ne
  have total : (n : ℤ) • p = ((∑ i, w i : ℕ) : ℤ) • a := by
    rw [← hg,← hs,mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ ↦ (ok i).2.1
  obtain ⟨hw,rfl⟩ := primitive_gain_unique hn hp ha total
  refine ⟨k,v,w,hs,fun i ↦ ?_⟩
  obtain ⟨t,g,⟨pos,size⟩,sign⟩ := ok i
  exact ⟨t,g,⟨pos,size.trans le⟩,sign⟩

theorem vacuous (T : Mat ℤ k n) (W : Mat ℤ 0 n) : Gain.Splits T W 1 := by
  intro u _ nz
  exact (nz (Subsingleton.elim _ _)).elim

end GroupOptimization.GeneralDeltaIP.Astra.Levels
