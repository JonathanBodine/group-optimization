import GeneralDeltaChallenges.Paper6Displacement
import GeneralDeltaIP.Paper6.TableProjection

/-! # A native variable as a two-end exchange table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

def nativeKey : ℤ →+ Triple where
  toFun x := ![x,-x,0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; abel

theorem nativeExchange : NativeExchange := by
  intro G _ lo hi c g
  have valid : ∀ x ∈ (native lo hi c g).states, (native lo hi c g).q x ∈ W := by
    simp [native,W]
  obtain ⟨T,hT⟩ := family_minimum _ valid
  refine ⟨T,hT,?_⟩
  intro i j
  obtain ⟨x,hx,qi,gi,ci⟩ := hT.row i
  obtain ⟨y,hy,qj,gj,cj⟩ := hT.row j
  change T.q i = nativeKey x at qi
  change T.q j = nativeKey y at qj
  simp only [native,mem_Icc] at hx hy gi ci gj cj
  rw [qi,qj,gi,gj,ci,cj]
  let d := (y-x).natAbs
  let s : ℤ := if x ≤ y then 1 else -1
  have dist : (d : ℤ) * s = y-x := by
    unfold d s
    rw [Int.natCast_natAbs]
    split <;> simp [abs_eq_max_neg] <;> omega
  have small : nativeKey s ∈ UnitTransferOrZero := by
    refine ⟨by simp [W,nativeKey],?_⟩
    intro k
    fin_cases k <;> simp [nativeKey,s] <;> split <;> norm_num
  have sign : s * (y-x) ≥ 0 := by
    unfold s
    split <;> simp <;> omega
  refine ⟨d,fun _ ↦ nativeKey s,fun _ ↦ s • g,fun _ ↦ c*s,?_,?_,?_,?_,?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,← map_nsmul,nsmul_eq_mul,dist,map_sub]
  · rw [sum_const,card_univ,Fintype.card_fin,← natCast_zsmul,smul_smul,dist,sub_smul]
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,dist,mul_sub]
  · intro l
    refine ⟨small,?_⟩
    rw [← map_sub]
    have ne : y-x ≠ 0 := fun e ↦ by have := l.isLt; unfold d at this; simp [e] at this
    intro k
    have ne' : x-y ≠ 0 := by omega
    have sign' : s*(x-y) ≤ 0 := by linarith
    fin_cases k <;> simp [nativeKey,ne,sign,ne',sign']
  intro S
  have le : (S.card : ℤ) ≤ d := by exact_mod_cast (card_le_univ _).trans (Fintype.card_fin d).le
  let r := x + S.card * s
  have mem : r ∈ (native lo hi c g).states := by
    apply mem_Icc.mpr
    unfold r s
    unfold s at dist
    split <;> split at dist <;> simp at * <;> omega
  obtain ⟨k,qk,gk,ck⟩ := hT.best _ mem
  change T.q k = nativeKey r at qk
  change T.h k = r • g at gk
  change T.c k ≤ c*r at ck
  refine ⟨_,⟨k,?_,?_,rfl⟩,?_⟩
  · rw [sum_const,← map_nsmul,nsmul_eq_mul,← map_add]; exact qk
  · rw [sum_const,← natCast_zsmul,smul_smul,← add_smul]; exact gk
  rw [sum_const,nsmul_eq_mul,mul_left_comm,← mul_add]
  exact ck

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
