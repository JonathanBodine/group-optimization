import GeneralDeltaIP.GridTall.Start
import GeneralDeltaIP.GridLoop.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Iterating the heavy hyperplane step

The recursive pins lie inside the hyperplane, so they preserve the
spanning layer connecting that hyperplane to the original flat.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block

private theorem append_top {E : Type} {U : Space E} {G : ℕ → Set E} {t b : ℕ}
    {F : Set E} (lad : Ladder U G t) (low : b ≤ rk U (G 0)) (top : Layer U (G t) F) :
    ∃ G' : ℕ → Set E, Ladder U G' (t+1) ∧ b ≤ rk U (G' 0) ∧ G' (t+1) = F := by
  let G' (i : ℕ) := if i ≤ t then G i else F
  have eq (i : ℕ) (hi : i ≤ t) : G' i = G i := ite_eq_left hi
  have last : G' (t+1) = F := ite_eq_right (by omega)
  refine ⟨G',⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact top
  · rw [eq 0 (Nat.zero_le _)]
    exact low

theorem tall_of_layer (h : CoLayer) : Tall := by
  intro n k a t hn hk sparse
  induction t with
  | zero =>
    refine ⟨(n+1)^2,?_⟩
    intro E _ U F _ flat _ rank
    refine ⟨∅,Set.empty_subset _,fun _ ↦ F,?_⟩
    have eq : center U ∅ = U := by ext; simp [Wing.mem_center_iff]
    rw [eq]
    exact ⟨⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,rank,rfl⟩
  | succ t ih =>
    obtain ⟨r,ih⟩ := ih
    refine ⟨k * (1 + 2 ^ (2*a*k) * r) + 1,?_⟩
    intro E _ U F omitBoth flat heavy rank
    obtain ⟨J,H,sub,step,next,estimate⟩ := h n a k hn hk U F omitBoth flat
      (sparse U omitBoth F) (by omega) heavy
    have large : r ≤ rk (center U J) H := by
      by_contra! small
      have le := Nat.mul_le_mul_left k
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (2*a*k)) small.le) 1)
      exact (Nat.not_succ_le_self _) (rank.trans (estimate.trans le))
    obtain ⟨I,inside,G,lad,low,top⟩ := ih (center U J) H
      (paddedExclusion n U J omitBoth).1 step.low next large
    have eq : center U (J ∪ I) = center (center U J) I := by
      ext x
      simp only [Wing.mem_center_iff, Set.mem_union]
      grind
    refine ⟨J ∪ I,(Set.union_subset sub inside).trans step.sub,?_⟩
    rw [eq]
    exact append_top lad low (by rw [top]; exact Height.pinned_layer step inside)

end GroupOptimization.GeneralDeltaIP.Grid
