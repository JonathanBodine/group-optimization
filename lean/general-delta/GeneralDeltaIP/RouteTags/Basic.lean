import GeneralDeltaChallenges.RouteRare
import GeneralDeltaIP.RouteLargest.Results

/-! # Extending a free set while avoiding the earlier footprints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing.ChooseTags

open Function Signed
open scoped Classical

variable {K I V J : Type} {S : Set K} {k : K}

/-- Add a new choice at one index of the partial assignment. -/
def add (k : K) (f : S → J) (j : J) (u : ↥(insert k S)) : J :=
  if h : u.val ∈ S then f ⟨u.val,h⟩ else j

theorem range_add (fresh : k ∉ S) (f : S → J) (j : J) :
    Set.range (add k f j) = insert j (Set.range f) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    unfold add
    split
    · exact .inr ⟨_,rfl⟩
    exact .inl rfl
  · rintro (rfl | ⟨u,rfl⟩)
    · exact ⟨⟨k,Set.mem_insert _ _⟩,dite_eq_right fresh⟩
    exact ⟨⟨u,Set.mem_insert_of_mem _ u.property⟩,dite_eq_left u.property⟩

theorem inj_add {f : S → J} {j : J} (inj : Injective f) (out : j ∉ Set.range f) :
    Injective (add k f j) := by
  intro x y eq
  apply Subtype.ext
  unfold add at eq
  split at eq <;> split at eq
  · exact congrArg (fun u : S ↦ u.val) (inj eq)
  · exact (out ⟨_,eq⟩).elim
  · exact (out ⟨_,eq.symm⟩).elim
  · next hx hy => exact (x.property.resolve_right hx).trans (y.property.resolve_right hy).symm

variable [Fintype I] [Fintype V] {G : Net V} {C : I → Set V}
    {Z H T : Set V} {a d : ℕ}

/-- A low enclosure after discarding the earlier footprints would combine
with a self-enclosure of those footprints, enclosing the whole offer. -/
theorem next_vertex (full : Full G C) (free : Free G C Z) (small : Z.ncard ≤ a + d)
    (few : H.ncard ≤ 3*d) (size : 2*a+5*d+1 < Fintype.card I)
    (high : ¬ Low G C T (a+4*d)) :
    ∃ x ∈ T \ H, x ∉ Z ∧ Free G C (insert x Z) := by
  apply extendFree G C Z (T \ H) full free (by omega)
  intro low
  obtain ⟨A,B,enc,bound⟩ := lowUnion G C (T \ H) H _ _ full low
    (selfLow full (by omega)) (by omega)
  apply high
  refine ⟨A,B,⟨enc.1,?_,enc.2.2⟩,by omega⟩
  intro x hx
  apply enc.2.1
  by_cases h : x ∈ H
  · exact .inr h
  exact .inl ⟨hx,h⟩

end GroupOptimization.GeneralDeltaIP.Routing.ChooseTags
