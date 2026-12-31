import GeneralDeltaChallenges.WallGraphThin
import GeneralDeltaIP.WallGraphSimple.Results
import GeneralDeltaIP.WallGraphTravel.Results

/-! # Degree bounds on the edge supports of paths and subdivisions -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Interior Subdivision Function
open scoped Classical

/-- Every neighbor comes from an incident step of the abstract graph. -/
private theorem degree_of_steps {M V E H : Type} [Fintype E] [Fintype V] {d : ℕ}
    {a b : M → V} {l r : E → H} {p : H → V} {f : E → M} (inj : Injective p)
    (reads : ∀ e, join a b (f e) (p (l e)) (p (r e)))
    (thin : ∀ u, {e | l e = u ∨ r e = u}.ncard ≤ d) : degree a b (Set.range f) d := by
  intro v
  let I : Set E := {e | p (l e) = v ∨ p (r e) = v}
  have small : I.ncard ≤ d := by
    by_cases h : v ∈ Set.range p
    · obtain ⟨u, rfl⟩ := h
      apply (Set.ncard_le_ncard (t := {e | l e = u ∨ r e = u}) ?_).trans (thin u)
      exact fun _ he ↦ Or.imp (fun h ↦ inj h) (fun h ↦ inj h) he
    have empty : I = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro e (h₁|h₂)
      · exact h ⟨_, h₁⟩
      exact h ⟨_, h₂⟩
    simp [empty]
  let next := fun e ↦ if a (f e) = v then b (f e) else a (f e)
  have cover : {w | Adj a b (Set.range f) v w} ⊆ next '' I := by
    rintro w ⟨_, ⟨e, rfl⟩, edge⟩
    refine ⟨e, ?_, ?_⟩
    · rcases reads e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases edge with ⟨s, t⟩ | ⟨s, t⟩
      · exact Or.inl (h₁.symm.trans s)
      · exact Or.inr (h₂.symm.trans t)
      · exact Or.inr (h₁.symm.trans s)
      exact Or.inl (h₂.symm.trans t)
    rcases edge with ⟨s, t⟩ | ⟨s, t⟩
    · simp [next, s, t]
    simp [next, s, t]
    grind
  exact (Set.ncard_le_ncard cover).trans (le_trans Set.ncard_image_le small)

/-- Follow a simple walk and retain one witnessing edge for each step. -/
theorem thinPath : ThinPath := by
  intro M V _ a b X S tied u hu v hv
  obtain ⟨n, p, ⟨inj, edges⟩, first, last, sub⟩ := travel a b X S tied u hu v hv
  choose f hf reads using edges
  refine ⟨Set.range f, Set.range p, Set.range_subset_iff.mpr hf, sub, ⟨_, first⟩, ⟨_, last⟩, ?_, ?_⟩
  · intro w eq
    have same (i : Fin (n+1)) : w (p 0) = w (p i) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j prev =>
        exact prev.trans (eq _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ ⟨_, ⟨j, rfl⟩, reads j⟩)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (same i).symm.trans (same j)
  apply degree_of_steps (l := Fin.castSucc) (r := Fin.succ) inj reads
  intro i
  have left : {j : Fin n | j.castSucc = i}.Subsingleton :=
    fun _ h _ h' ↦ Fin.castSucc_injective n (Eq.trans h (Eq.symm h'))
  have right : {j : Fin n | j.succ = i}.Subsingleton :=
    fun _ h _ h' ↦ Fin.succ_injective n (Eq.trans h (Eq.symm h'))
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    (Set.ncard_le_one_iff_subsingleton.mpr left) (Set.ncard_le_one_iff_subsingleton.mpr right))

/-- Subdivision preserves the old incidence bounds and introduces only
vertices with two incident steps. -/
private theorem subdivided {E H : Type} [Fintype E] {l r : E → H}
    (thin : ThinGraph l r) (d : E → ℕ) (u : Nodes H d) :
    {e | source l d e = u ∨ target r d e = u}.ncard ≤ 3 := by
  cases u with
  | inl v =>
    let pick : E → Steps d := fun i ↦ ⟨i, if l i = v then 0 else Fin.last (d i)⟩
    have cover : {e | source l d e = Sum.inl v ∨ target r d e = Sum.inl v} ⊆
        pick '' {i | l i = v ∨ r i = v} := by
      rintro ⟨i, j⟩ (src|dst)
      · cases j using Fin.cases with
        | zero =>
          have h : l i = v := by simpa [source] using src
          exact ⟨i, Or.inl h, by simp [pick, h]⟩
        | succ j => simp [source] at src
      cases j using Fin.lastCases with
      | last =>
        have h : r i = v := by simpa [target] using dst
        have ne : l i ≠ v := fun eq ↦ thin.1 i (eq.trans h.symm)
        exact ⟨i, Or.inr h, by simp [pick, ne]⟩
      | cast j => simp [target] at dst
    exact (Set.ncard_le_ncard cover).trans (le_trans Set.ncard_image_le (thin.2 v))
  | inr z =>
    obtain ⟨i, j⟩ := z
    have cover : {e | source l d e = Sum.inr ⟨i, j⟩ ∨ target r d e = Sum.inr ⟨i, j⟩} ⊆
        ({⟨i, j.succ⟩} : Set (Steps d)) ∪ {⟨i, j.castSucc⟩} := by
      rintro ⟨k, m⟩ (src|dst)
      · cases m using Fin.cases with
        | zero => simp [source] at src
        | succ m =>
          have eq : (⟨k, m⟩ : Σ i, Fin (d i)) = ⟨i, j⟩ := by simpa [source] using src
          exact Or.inl (congrArg (fun x : Σ i, Fin (d i) ↦ (⟨x.1, x.2.succ⟩ : Steps d)) eq)
      cases m using Fin.lastCases with
      | last => simp [target] at dst
      | cast m =>
        have eq : (⟨k, m⟩ : Σ i, Fin (d i)) = ⟨i, j⟩ := by simpa [target] using dst
        exact Or.inr (congrArg (fun x : Σ i, Fin (d i) ↦ (⟨x.1, x.2.castSucc⟩ : Steps d)) eq)
    exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans (by simp))

theorem thinDrawing : ThinDrawing := by
  intro M V _ a b X h W
  exact degree_of_steps W.vertices W.reads (subdivided (simpleWall h).2 W.d)

end GroupOptimization.GeneralDeltaIP.WallGraph
