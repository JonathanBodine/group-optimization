import GeneralDeltaIP.HighLabels.Moves
import GeneralDeltaIP.RootCount.Positions

/-!
# Counting pure steps in a diagonal motion

At the positive position of a basis root a step contributes at most
one. If it contributes one, balance and nonnegativity at the second
basis position force the trace to be precisely the first root.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.HighMotion

open Finset Matrix Gain

variable {G : Type} [AddCommGroup G] {A : Arm G} {u v : Fin A.n → ℤ}
variable {t s : Transfer} {m n : ℕ} {f : Fin n → Fin A.n → ℤ}

theorem root_of_hit (root : Root t) {a b : Fin 3} (ta : t a = 1) (tb : t b = 0)
    (tiny : Tiny s) (bal : s 0 + s 1 + s 2 = 0) (hit : s a = 1) (pos : 0 ≤ s b) :
    s = t := by
  have zero : s b = 0 := by
    have := (abs_le.mp (tiny 0)).1
    have := (abs_le.mp (tiny 1)).1
    have := (abs_le.mp (tiny 2)).1
    fin_cases a <;> fin_cases b <;> simp at ta tb hit pos ⊢ <;> omega
  apply neg_injective
  apply root.opposite_of_entries ta tb
  · simp only [Pi.neg_apply]
    omega
  · simp [hit]
  · simp [zero]

def hits (A : Arm G) (f : Fin n → Fin A.n → ℤ) (t : Transfer) :=
  univ.filter fun i ↦ f i ∘ A.σ = t

private theorem many (root : Root t) {a b : Fin 3} (ta : t a = 1) (tb : t b = 0)
    (atom : ∀ i, Atom A.E (f i)) (sum : ∑ i, f i (A.σ a) = (m : ℤ))
    (pos : ∀ i, 0 ≤ f i (A.σ b)) : m ≤ (hits A f t).card := by
  have le (i) : f i (A.σ a) ≤ if f i ∘ A.σ = t then 1 else 0 := by
    have hi := (abs_le.mp ((atom i).unit (A.σ a))).2
    split
    · exact hi
    rename_i miss
    have ne : f i (A.σ a) ≠ 1 := fun h ↦ miss
      (root_of_hit (s := f i ∘ A.σ) root ta tb (fun j ↦ (atom i).unit (A.σ j))
        (A.balance _ (atom i).ker) h (pos i))
    omega
  have count := sum_le_sum (s := univ) fun i _ ↦ le i
  rw [sum] at count
  simpa [← sum_filter, hits] using count

theorem counts (basis : RootBasis t s) (atom : ∀ i, Atom A.E (f i))
    (total : ∀ a, ∑ i, f i a = v a - u a)
    (box : ∀ i a, min 0 (v a - u a) ≤ f i a ∧ f i a ≤ max 0 (v a - u a))
    (trace : v ∘ A.σ - u ∘ A.σ = (m : ℤ) • (t + s)) :
    m ≤ (hits A f t).card ∧ (s = 0 ∨ m ≤ (hits A f s).card) := by
  obtain ⟨rt, rs, a, b, _, ta, tb, sa, sb⟩ := basis
  have da : v (A.σ a) - u (A.σ a) = (m : ℤ) := by
    simpa [ta, sa] using congrFun trace a
  have db : v (A.σ b) - u (A.σ b) = (m : ℤ) * s b := by
    simpa [tb] using congrFun trace b
  have nonneg (i j) (h : 0 ≤ v (A.σ j) - u (A.σ j)) : 0 ≤ f i (A.σ j) :=
    (le_min le_rfl h).trans (box i _).1
  constructor
  · refine many rt ta tb atom ((total _).trans da) (fun i ↦ nonneg i b ?_)
    rw [db]
    rcases sb with rfl | one
    · simp
    rw [one, mul_one]
    exact Nat.cast_nonneg _
  by_cases z : s = 0
  · exact Or.inl z
  rw [sb.resolve_left z, mul_one] at db
  exact Or.inr (many (rs.resolve_left z) (sb.resolve_left z) sa atom ((total _).trans db)
    (fun i ↦ nonneg i a (da.symm ▸ Nat.cast_nonneg m)))

end GroupOptimization.GeneralDeltaIP.Packing.HighMotion
