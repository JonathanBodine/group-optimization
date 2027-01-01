import GeneralDeltaIP.Paper5.Weight
import GeneralDeltaIP.Paper5.Slice

/-! # Lemma 5.6(1) for two primes with the printed bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

variable {p q D : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem tensorTwo (ne : p ≠ q) (d : ℕ) (pos : 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (many : (16*(D+1))^d ≤ Fintype.card V)
    (A : (Fin d → V) → ZMod p) (g : Finset (Fin d × V) → ZMod q)
    (diag : ∀ v, A (fun _ ↦ v) ≠ 0) (deg : Degree D g) (first : g ∅ ≠ 0) :
    ∃ z, tensor A z ≠ 0 ∧ g z ≠ 0 := by
  induction d generalizing V with
  | zero => omega
  | succ d ih =>
    have low := substitution deg (frontUnary (V := V) (d := d))
    have start : g (prepend (d := d) ∅ ∅) ≠ 0 := by rwa [emptyMask]
    let M : Matrix V V (ZMod p) :=
      Matrix.of fun i j ↦ A (Fin.cons j (fun _ ↦ i))
    have nz (i : V) : M i i ≠ 0 := by
      have e : Fin.cons i (fun _ : Fin d ↦ i) = (fun _ : Fin (d+1) ↦ i) := by
        funext j
        cases j using Fin.cases <;> simp
      exact (congrArg A e).trans_ne (diag _)
    rw [pow_succ'] at many
    by_cases h : d = 0
    · subst d
      obtain ⟨X,fx,ax⟩ := linearTest ne low start (fun i ↦ M i i) (U := univ)
        (fun i _ ↦ nz i) (by rw [card_univ]; simp only [pow_zero,mul_one] at many; omega)
      refine ⟨_,?_,fx⟩
      rw [tensorHead,tensor,Fintype.sum_unique]
      simp only [IsEmpty.forall_iff,↓reduceIte,headSum]
      convert ax using 1
      apply sum_congr rfl
      intro i _
      change A (Fin.cons i default) = A (Fin.cons i (fun _ ↦ i))
      rw [show (default : Fin 0 → V) = (fun _ ↦ i) from Subsingleton.elim _ _]
    have big : 16*(D+1) ≤ (16*(D+1))^d := Nat.le_self_pow h _
    obtain ⟨X,fx,weight⟩ := highWeight ne low start M nz (by omega) (by omega) many
    let S := univ.filter fun i ↦ active (M i) X
    let a := Function.Embedding.subtype (fun i ↦ i ∈ S)
    let B (u : Fin d → S) := headSum A X (a ∘ u)
    let f (w : Finset (Fin d × S)) := g (prepend X (w.map (coordMap d a)))
    have nonzero (v : S) : B (fun _ ↦ v) ≠ 0 := (mem_filter.mp v.property).2
    have deg' : Degree D f :=
      substitution (u := fun w ↦ w.map (coordMap d a)) (f := fun z ↦ g (prepend X z))
        (substitution deg (firstUnary X)) (embedUnary (coordMap d a))
    obtain ⟨w,hw,ok⟩ := ih (by omega) (V := S)
      (by rw [Fintype.card_coe]; exact weight) B f nonzero deg' (by simpa [f] using fx)
    refine ⟨prepend X (w.map (coordMap d a)),?_,ok⟩
    rw [tensorHead,tensorEmbed]
    exact hw

end GroupOptimization.GeneralDeltaIP.Paper.S5
