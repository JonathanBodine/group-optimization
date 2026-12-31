import GeneralDeltaIP.LocalTransversal.Data

/-! # Signed maximum rewards

At a fixed sign, maximize each table separately. Uncrossing a pair of
maximizers proves supermodularity in each term. Consequently the total
slack bounds every individual slack.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

def score (r : ℝ) (a : G × ℤ) := r * (a.2 : ℝ)

theorem score_eq (r : ℝ) {a b c d : G × ℤ} (eq : c + d = a + b) :
    score r c + score r d = score r a + score r b := by
  have he : c.2 + d.2 = a.2 + b.2 := congrArg Prod.snd eq
  unfold score
  rw [← mul_add, ← mul_add, ← Int.cast_add, ← Int.cast_add, he]

namespace Data

variable (D : Data G I V) (r : ℝ)

/-- Select by the set of choices, breaking ties at the empty pattern
in favor of the specified reference. -/
def best (i : I) (X : Finset V) : G × ℤ :=
  if D.A i X = D.A i ∅ then D.ref i
  else if h : (D.A i X).Nonempty then ((D.A i X).exists_max_image (score r) h).choose
  else D.ref i

def reward (i : I) (X : Finset V) : ℝ := score r (D.best r i X)

def total (X : Finset V) : ℝ := ∑ i, D.reward r i X

theorem best_spec (i : I) {X} (hx : X ∈ D.L) :
    D.best r i X ∈ D.A i X ∧ ∀ a ∈ D.A i X, score r a ≤ D.reward r i X := by
  unfold reward best
  by_cases eq : D.A i X = D.A i ∅
  · rw [ite_eq_left eq, eq]
    exact ⟨D.mem i, fun a ha ↦ by simp [score, D.fixed i a ha]⟩
  rw [ite_eq_right eq, dite_eq_left (D.ne i X hx)]
  exact ((D.A i X).exists_max_image (score r) (D.ne i X hx)).choose_spec

theorem best_empty (i : I) : D.best r i ∅ = D.ref i := by simp [best]

theorem total_empty : D.total r ∅ = 0 := by
  have zero := D.zero ∅ D.empty D.ref D.mem rfl
  simp only [total, reward, best_empty, score, ← mul_sum, ← Int.cast_sum, zero, Int.cast_zero,
    mul_zero]

theorem super (i : I) : RewardSupermodular D.L (D.reward r i) := by
  intro X Y hx hy
  obtain ⟨c, hc, d, hd, eq⟩ := D.uncross i X hx Y hy _ (D.best_spec r i hx).1
    _ (D.best_spec r i hy).1
  exact (score_eq r eq).symm.trans_le (add_le_add
    ((D.best_spec r i (D.ring.closed.inter hx hy)).2 c hc)
    ((D.best_spec r i (D.ring.closed.union hx hy)).2 d hd))

theorem total_super : RewardSupermodular D.L (D.total r) := by
  intro X Y hx hy
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ D.super r i hx hy

theorem slack_le (i : I) {X Y} (hx : X ∈ D.L) (hy : Y ∈ D.L) :
    Local.slack (D.reward r i) X Y ≤ Local.slack (D.total r) X Y := by
  have pos (j) (_ : j ∈ univ) : 0 ≤ Local.slack (D.reward r j) X Y := by
    unfold Local.slack
    linarith [D.super r j hx hy]
  have le := single_le_sum pos (mem_univ i)
  simpa only [total, Local.slack, sum_sub_distrib, sum_add_distrib] using le

end Data

end GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal
