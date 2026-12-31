import GeneralDeltaChallenges.FlowEqualityLow
import GeneralDeltaIP.FlowEquality.WickRatio
import GeneralDeltaIP.FlowEquality.Restricted

/-! # Bounding the rank of the normalized difference -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Wick
open scoped Classical

variable {K J : Type} [Field K] {w : ℕ}

private def tests (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K)) (d : Bool) :
    Matrix (J × Fin P.length) (Fin w) K :=
  of fun i ↦ (P.get i.2).2 ᵥ* (A i.1).submatrix (Prod.mk (P.get i.2).1) (Prod.mk d)

private theorem free (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K))
    (d : Bool) (x : Fin w → K) (h : tests A P d *ᵥ x = 0) :
    Free (fun j ↦ block (A j)) P (d,x) := by
  intro j y hy
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  simp only [block]
  rw [dotProduct_mulVec]
  exact congrFun h (j,i)

private def bothTests (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K)) :
    Matrix (Bool × J × Fin P.length) (Port w) K :=
  of fun i j ↦ if j.1 = i.1 then tests A P i.1 i.2 j.2 else 0

private theorem bothFree (A : J → Matrix (Port w) (Port w) K) (P : List (Probe w K))
    (x : Port w → K) (h : bothTests A P *ᵥ x = 0) (d : Bool) :
    Free (fun j ↦ block (A j)) P (d,fun i ↦ x (d,i)) := by
  apply free
  ext i
  have z := congrFun h (d,i)
  simpa [bothTests,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul] using z

theorem residual_apply (A B : Matrix (Port w) (Port w) K) (s : K) (i j : Port w) :
    residual A B s i j = s * A i j - scale s i.1 * B i j * scale s j.1 := by
  simp [residual,scales]

private theorem residual_block (A B : Matrix (Port w) (Port w) K) (s : K)
    (x y : Probe w K) :
    block (residual A B s) x y =
      s * block A x y - scale s x.1 * block B x y * scale s y.1 := by
  simp only [block,dotProduct,mulVec,submatrix_apply,residual_apply,
    Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

private theorem whole (A : Matrix (Port w) (Port w) K) (x y : Port w → K)
    (van : ∀ d e, block A (d,fun i ↦ x (d,i)) (e,fun j ↦ y (e,j)) = 0) :
    x ⬝ᵥ A *ᵥ y = 0 := by
  simp only [dotProduct,mulVec,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_eq_zero
  intro d _
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  simpa only [block,dotProduct,mulVec,submatrix_apply,Finset.mul_sum] using van d e

theorem responseRank : ResponseRank := by
  intro K J _ _ w h A e i P size len eq big
  have card : Fintype.card (J × Fin P.length) ≤ 4*h*h := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
    exact Nat.mul_le_mul len size
  have visible (d) : ∃ x y, Free (fun j ↦ block (A j)) P x ∧
      Free (fun j ↦ block (A j)) P y ∧ x.1 = d ∧ y.1 = d ∧ block (A e) x y ≠ 0 := by
    by_contra failed
    push Not at failed
    have bound := rank_restrict (principal (A e) d) (tests A P d) (tests A P d)
      (fun x y hx hy ↦ failed _ _ (free _ _ _ _ hx) (free _ _ _ _ hy) rfl rfl)
    have : 8*h*h = 4*h*h + 4*h*h := by ring
    exact (big d).not_ge (bound.trans ((Nat.add_le_add card card).trans this.ge))
  obtain ⟨s,ne,ratio⟩ := wickRatio Prod.fst (block (A e)) (block (A i)) _ eq visible
  refine ⟨s,ne,(rank_restrict _ (bothTests A P) (bothTests A P) ?_).trans ?_⟩
  · intro x y hx hy
    apply whole
    intro d b
    rw [residual_block,ratio _ _ (bothFree A P x hx d) (bothFree A P y hy b)]
    cases d <;> cases b <;> simp [scale] <;> field_simp <;> ring
  · rw [Fintype.card_prod,Fintype.card_bool]
    have : 16*h*h = 2*(4*h*h) + 2*(4*h*h) := by ring
    rw [this]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ card) (Nat.mul_le_mul_left _ card)

end GroupOptimization.GeneralDeltaIP.Flow.Equality
