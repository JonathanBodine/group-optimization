import GeneralDeltaIP.GroupSingle.Pin

/-! # Retaining just the detected pairs and one mark per other group -/

namespace GroupOptimization.GeneralDeltaIP.Relations.Single

open Function
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {d : E} {a b u v : M}

theorem both (det : Detects L d a b) {i j : M} (hi : i ∈ ({a,b} : Set M))
    (hj : j ∈ ({a,b} : Set M)) (ne : i ≠ j) : Detects L d i j := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst i <;> subst j
  · exact (ne rfl).elim
  · exact det
  · obtain ⟨x,⟨hx,eq⟩,nz⟩ := det
    exact ⟨x,⟨hx,eq.trans (add_comm ..)⟩,nz⟩
  exact (ne rfl).elim

variable [Fintype M] [Fintype I]

theorem select (grp : Grouped T L s r g C) (ab : g a = g b) (uv : g u = g v)
    (different : g a ≠ g u) (da : Detects L d a b) (du : Detects L d u v)
    (ha : a ∈ active L) (hu : u ∈ active L) :
    ∃ (D : Set M) (f : I → M), Reps L g f ∧ Set.range f ⊆ D ∧
      ({a,b} : Set M) ⊆ D ∧ ({u,v} : Set M) ⊆ D ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → g i = g j → Detects L d i j := by
  choose h act inv using grp.cover
  let F : I → Set M := fun i ↦
    if i = g a then {a,b} else if i = g u then {u,v} else {h i}
  let D := {m : M | m ∈ F (g m)}
  have wa : F (g a) = {a,b} := by simp [F]
  have wu : F (g u) = {u,v} := by simp [F,different.symm]
  have aw : ({a,b} : Set M) ⊆ D := by
    intro m hm
    change m ∈ F (g m)
    have eq : g m = g a := by rcases hm with rfl | (rfl : m = b); exact rfl; exact ab.symm
    rwa [eq,wa]
  have uw : ({u,v} : Set M) ⊆ D := by
    intro m hm
    change m ∈ F (g m)
    have eq : g m = g u := by rcases hm with rfl | (rfl : m = v); exact rfl; exact uv.symm
    rwa [eq,wu]
  have exists_rep (i : I) : ∃ m ∈ active L, g m = i ∧ m ∈ D := by
    by_cases ia : i = g a
    · exact ⟨a,ha,ia.symm,aw (.inl rfl)⟩
    by_cases iu : i = g u
    · exact ⟨u,hu,iu.symm,uw (.inl rfl)⟩
    exact ⟨h i,act i,inv i,by change h i ∈ F (g (h i)); simp [F,inv i,ia,iu]⟩
  choose f live right mem using exists_rep
  refine ⟨D,f,⟨live,right⟩,?_,aw,uw,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem i
  intro i hi j hj ne eq
  change i ∈ F (g i) at hi
  change j ∈ F (g j) at hj
  rw [eq] at hi
  by_cases ja : g j = g a
  · rw [ja,wa] at hi hj
    exact both da hi hj ne
  by_cases ju : g j = g u
  · rw [ju,wu] at hi hj
    exact both du hi hj ne
  simp [F,ja,ju] at hi hj
  exact (ne (hi.trans hj.symm)).elim

end GroupOptimization.GeneralDeltaIP.Relations.Single
