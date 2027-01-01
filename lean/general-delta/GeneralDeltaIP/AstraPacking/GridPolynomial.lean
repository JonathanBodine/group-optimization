import GeneralDeltaIP.AstraPacking.WholeGrid
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz

/-! # Linear changes of variables and the test on a grid -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Grid

variable {d k L Q : ℕ} {ε : ℝ}
  {A : Matrix (Fin r) (Fin r) ℤ}

open MvPolynomial
abbrev R (r : ℕ) := MvPolynomial (Fin r) ℝ

def form (a : Fin r → ℝ) : R r := ∑ i, C (a i) * X i

theorem form_degree (a : Fin r → ℝ) : (form a).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)

theorem form_eval (a x : Fin r → ℝ) : eval x (form a) = a ⬝ᵥ x := by
  simp [form,dotProduct]

def change (M : Matrix (Fin r) (Fin r) ℝ) (P : R r) :=
  bind₁ (fun i ↦ form (M i)) P

theorem change_degree (M : Matrix (Fin r) (Fin r) ℝ) (P : R r) :
    (change M P).totalDegree ≤ P.totalDegree := by
  unfold change
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  refine le_trans ?_ (le_totalDegree hd)
  exact sum_le_sum fun i _ ↦ (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left _ (form_degree _)).trans (Nat.mul_one _).le)

theorem change_eval (M : Matrix (Fin r) (Fin r) ℝ) (P : R r) (x : Fin r → ℝ) :
    eval x (change M P) = eval (M *ᵥ x) P := by
  simpa only [aeval_eq_eval,form_eval,change,mulVec] using!
    (aeval_bind₁ x (fun i ↦ form (M i)) P)

theorem test {P : R r} (deg : P.totalDegree ≤ m) (ne : P ≠ 0) :
    ∃ a : Fin r → ℕ, (∀ i, a i ≤ m) ∧ eval (fun i ↦ (a i : ℝ)) P ≠ 0 := by
  obtain ⟨t,ht,eq⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr ne)
    (fun s ↦ s.sum fun _ n ↦ n)
  let S : Finset ℝ := (range (m+1)).image Nat.cast
  have c : S.card = m+1 := by unfold S;rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have h (i) : t i < S.card := by
    rw [c]
    exact Nat.lt_succ_of_le (degreeOf_le_iff.mp ((degreeOf_le_totalDegree P i).trans deg) _ ht)
  obtain ⟨x,hx,e⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t
    (mem_support_iff.mp ht) eq (fun _ ↦ S) h
  choose a ha he using fun i ↦ mem_image.mp (hx i)
  exact ⟨a,fun i ↦ Nat.le_of_lt_succ (mem_range.mp (ha i)),by rw [show (fun i ↦ (a i : ℝ)) = x from funext he];exact e⟩

theorem gridPoly {P : R r} {S : Set (Fin r → ℝ)} (g : Contains S m)
    (deg : P.totalDegree ≤ m) (nz : P ≠ 0) (h : ∀ x ∈ S, eval x P = 0) : False := by
  obtain ⟨A,u,a⟩ := g
  have ne : change (realMatrix A) P ≠ 0 := by
    intro e
    apply nz
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr u y
    rw [← change_eval,e,map_zero,map_zero]
  obtain ⟨z,b,c⟩ := test ((change_degree _ _).trans deg) ne
  rw [change_eval] at c
  exact c (h _ (a _ b))

end Grid
end GroupOptimization.GeneralDeltaIP.AstraPacking