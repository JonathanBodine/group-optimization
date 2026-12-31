import GeneralDeltaChallenges.Wings
import GeneralDeltaIP.CircuitStep.Results

/-!
# Partitioning a private word into support-minimal pieces

A positive total coordinate sum gives a conformal primitive circuit.
Total unimodularity makes it binary. Subtract and repeat.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

theorem Piece.word (h : Piece M x) : Word M x := ⟨h.1,mem_null.mp h.2.elementary.mem⟩

theorem Piece.ne (h : Piece M x) : x ≠ 0 := realVec_eq_zero.not.mp h.2.elementary.ne

theorem Word.nn (h : Word M x) (i : Fin N) : 0 ≤ x i := by
  have := h.1 i
  omega

theorem Word.portion (h : Word M x) (D : Wings I M P) (b : I) :
    Word M (Flow.portion D.owner b x) := by
  refine ⟨fun i ↦ ?_,D.privateRows _ h.2 b⟩
  unfold Flow.portion
  split
  · exact h.1 _
  exact Or.inl rfl

theorem Word.complement (h : Word M x) (one : M *ᵥ (1 : Fin N → ℤ) = 0) :
    Word M (1 - x) := by
  refine ⟨fun i ↦ ?_,by rw [mulVec_sub,one,h.2,sub_zero]⟩
  have := h.1 i
  simp only [Pi.sub_apply,Pi.one_apply]
  omega

theorem piecePartition : PiecePartition := by
  intro N h M tu x word
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases zero : x = 0
    · exact ⟨0,Fin.elim0,fun j ↦ j.elim0,by simp [zero]⟩
    obtain ⟨j,nz⟩ := Function.ne_iff.mp zero
    have pos : 0 < ∑ i, x i := sum_pos' (fun i _ ↦ word.nn i)
      ⟨j,mem_univ _,lt_of_le_of_ne (word.nn j) (Ne.symm nz)⟩
    obtain ⟨z,hz,co,hpos⟩ := positive_conformal_circuit (w := 1) tu word.2
      (by simpa [dotProduct] using pos)
    simp only [dotProduct,Pi.one_apply,one_mul] at hpos
    have le (i) : 0 ≤ z i ∧ z i ≤ x i := by
      have := conformal_circuit_bounds tu hz co i
      have := word.nn i
      omega
    have piece : Piece M z := ⟨fun i ↦ by have := word.1 i; have := le i; omega,hz⟩
    have rest : Word M (x-z) := by
      refine ⟨fun i ↦ ?_,by rw [mulVec_sub,word.2,piece.word.2,sub_self]⟩
      have := word.1 i
      have := le i
      rw [Pi.sub_apply]
      omega
    have smaller : (∑ i, (x-z) i).toNat < n := by
      simp only [Pi.sub_apply,sum_sub_distrib]
      omega
    obtain ⟨m,f,hf,eq⟩ := ih _ smaller _ rest rfl
    refine ⟨m+1,Fin.cons z f,?_,by simp [Fin.sum_univ_succ,eq]⟩
    intro i
    cases i using Fin.cases with
    | zero => exact piece
    | succ i => simpa using hf i

end GroupOptimization.GeneralDeltaIP.Flow
