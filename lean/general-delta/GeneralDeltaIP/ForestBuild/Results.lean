import GeneralDeltaChallenges.ForestGrowth

/-! # Constructing edge paths from a decreasing parent map -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

private noncomputable def edges {V : Type} (up : V → V) (ht : V → ℕ)
    (down : ∀ v, up v ≠ v → ht (up v) < ht v) (v : V) : Set V :=
  if _h : up v = v then ∅ else insert v (edges up ht down (up v))
termination_by ht v
decreasing_by exact down v _h

theorem paths : Paths := by
  intro V up ht down
  let P := edges up ht down
  have root (v) (h : up v = v) : P v = ∅ := by
    rw [show P v = _ from edges.eq_1 up ht down v,dite_eq_left h]
  have step (v) (h : up v ≠ v) : P v = insert v (P (up v)) := by
    rw [show P v = _ from edges.eq_1 up ht down v,dite_eq_right h]
  have self (v) : v ∈ P v ↔ up v ≠ v := by
    by_cases h : up v = v
    · simp [root v h,h]
    simp [step v h,h]
  have props (v : V) :
      (∀ t ∈ P v, t ∈ P t ∧ P t ⊆ P v ∧ (t ≠ v → ht t < ht v)) ∧
      (∀ t ∈ P v, ∀ s ∈ P v, ht t ≤ ht s → t ∈ P s) := by
    induction v using WellFounded.induction (measure ht).wf with
    | h v ih =>
      by_cases eq : up v = v
      · simp [root v eq]
      obtain ⟨prev,chain⟩ := ih (up v) (down v eq)
      have lt (t) (h : t ∈ P (up v)) : ht t < ht v := by
        by_cases same : t = up v
        · exact same.symm ▸ down v eq
        exact ((prev t h).2.2 same).trans (down v eq)
      have sub : P (up v) ⊆ P v := (step v eq).symm ▸ Set.subset_insert _ _
      constructor
      · intro t tv
        rw [step v eq] at tv
        rcases tv with rfl|tp
        · exact ⟨(self _).mpr eq,Set.Subset.rfl,fun ne ↦ (ne rfl).elim⟩
        exact ⟨(prev t tp).1,(prev t tp).2.1.trans sub,fun _ ↦ lt t tp⟩
      intro t tv s sv le
      by_cases same : s = v
      · exact same.symm ▸ tv
      rw [step v eq] at tv sv
      have sp := sv.resolve_left same
      rcases tv with rfl|tp
      · exact ((lt _ sp).not_ge le).elim
      exact chain t tp s sp le
  have prev (v) : P (up v) = P v \ {v} := by
    by_cases eq : up v = v
    · simp [eq,root v eq]
    have off : v ∉ P (up v) :=
      fun h ↦ (down v eq).not_ge ((props _).1 _ h |>.2.2 (Ne.symm eq)).le
    rw [step v eq]
    ext t
    by_cases h : t = v <;> simp [h,off]
  let T : Tree V := ⟨P,up,ht,
    fun {u t} h ↦ ((props u).1 t h).1,
    fun {u t} h ↦ ((props u).1 t h).2.1,
    fun {u t} h ↦ ((props u).1 t h).2.2,
    fun {u t s} h k ↦ (props u).2 t h s k,prev⟩
  exact ⟨T,rfl,rfl,self,root⟩

end GroupOptimization.GeneralDeltaIP.ForestLift
