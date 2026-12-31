import GeneralDeltaIP.Mirror.Basic

/-! # Truncated depth in a sheet

Depth is the largest number up to the truncation radius such that
every shorter walk stays in the sheet at its endpoint. Prepending an
edge to such a walk costs just one unit of depth.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.PatchScores

open Finset

variable {V : Type} [Fintype V]

theorem depth (G : Mirror V) (R : ℕ) (X : Finset V) :
    ∃ f : V → ℕ, (∀ v, G.ball univ R v ⊆ X → R ≤ f v) ∧
      (∀ v, 0 < f v → v ∈ X) ∧ ∀ v w, G.adj v w → f v ≤ f w + 1 := by
  classical
  let fits (v : V) (k : ℕ) := ∀ j < k, ∀ w, G.Walk univ j v w → w ∈ X
  have best (v : V) : ∃ k : ℕ, k ≤ R ∧ fits v k ∧ ∀ n ≤ R, fits v n → n ≤ k := by
    let A := (range (R+1)).filter (fits v)
    have ne : A.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩⟩
    obtain ⟨k, hk, top⟩ := A.exists_max_image id ne
    obtain ⟨hk, fit⟩ := mem_filter.mp hk
    exact ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), fit,
      fun n hn h ↦ top n (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn), h⟩)⟩
  choose f bound inside top using best
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v sub
    exact top v R le_rfl fun j hj w walk ↦ sub (Mirror.mem_ball.mpr ⟨j, hj.le, walk⟩)
  · intro v pos
    exact inside v 0 pos v (.here (mem_univ _))
  intro v w edge
  have le : f v - 1 ≤ f w := by
    refine top w _ ((Nat.sub_le _ _).trans (bound v)) ?_
    intro j hj z walk
    exact inside v (j+1) (by omega) z (.step (mem_univ _) edge walk)
  omega

/-- Use empty sheets for unused indices, including the case of an empty cover. -/
theorem index {G : Mirror V} {R l : ℕ} (pad : G.Padded univ R l) :
    ∃ X : Fin (l+1) → Finset V, (∀ i, G.Coherent (X i)) ∧
      ∀ v, ∃ i, G.ball univ R v ⊆ X i := by
  classical
  obtain ⟨A, size, good, cover⟩ := pad
  let e := A.equivFin
  let X (i : Fin (l+1)) := if h : i.val < A.card then (e.symm ⟨i.val, h⟩).val else ∅
  refine ⟨X, ?_, ?_⟩
  · intro i
    unfold X
    split
    · exact (good _ (e.symm _).property).2
    simp [Mirror.Coherent]
  intro v
  obtain ⟨Y, hy, sub⟩ := cover v (mem_univ v)
  let j := e ⟨Y, hy⟩
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  simpa [X, j.isLt, j] using sub

end GroupOptimization.GeneralDeltaIP.Gain.PatchScores
