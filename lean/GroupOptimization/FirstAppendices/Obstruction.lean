module

public import GroupOptimization.FirstAppendices.Lifts

/-!
# Two obstruction patterns

Paper I, Appendix E. Only the coordinates in the table and their
singletons matter. Pulling back all four test points by a coloring
also handles repeated colors, as in the four-pair special case of Corollary E.3.
-/

@[expose] public section

namespace GroupOptimization.Monomial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Finset V)}

private def test (c : V → ℕ) (X : Finset ℕ) := Φ E (univ.filter fun i ↦ c i ∈ X)

private theorem mem_test {c : V → ℕ} {X : Finset ℕ} {S : Finset V} (h : S ∈ E) :
    S ∈ test (E := E) c X ↔ S.image c ⊆ X := by
  simp [test,Φ,h,Finset.subset_iff]

private abbrev low (X Y Z W S : Finset ℕ) := S ⊆ X ∧ S ⊆ Y ∧ (S ⊆ Z ∨ S ⊆ W)
private abbrev high (X Y Z W S : Finset ℕ) := (S ⊆ X ∧ S ⊆ Y) ∨ S ⊆ Z ∨ S ⊆ W
private abbrev gap (P : Finset ℕ → Prop) (W : Finset ℕ) :=
  ¬ P W ∧ ∀ i ∈ W, P {i}

private theorem obstruction (c : V → ℕ) (single : ∀ i, {i} ∈ E)
    (X Y Z W : Finset ℕ)
    (g₁ : ∃ S ∈ E, gap (low X Y Z W) (S.image c))
    (g₂ : ∃ S ∈ E, gap (high X Y Z W) (S.image c))
    (g₃ : ∃ S ∈ E, gap (low Z W X Y) (S.image c))
    (g₄ : ∃ S ∈ E, gap (high Z W X Y) (S.image c)) : ¬ Realizable E := by
  have bad {P : Finset ℕ → Prop} {A}
      (g : ∃ S ∈ E, gap P (S.image c)) (hp : ∀ S ∈ E, S ∈ A ↔ P (S.image c)) :
      ¬ InMonomialFamily E A := by
    rintro ⟨R,rfl⟩
    obtain ⟨S,hS,h,g⟩ := g
    apply h
    apply (hp _ hS).mp
    refine mem_filter.mpr ⟨hS,fun i hi ↦ ?_⟩
    have h := (hp _ (single i)).mpr (by simpa using g _ (mem_image_of_mem c hi))
    exact (mem_filter.mp h).2 (mem_singleton_self i)
  have good (X) : InMonomialFamily E (test (E := E) c X) := ⟨_,rfl⟩
  intro h
  rcases four h (good X) (good Y) (good Z) (good W) with h|h|h|h
  · apply bad g₁ _ h
    intro S hS
    simp only [mem_inter,mem_union,mem_test hS,low,and_assoc]
  · apply bad g₂ _ h
    intro S hS
    simp only [mem_inter,mem_union,mem_test hS,high]
  · apply bad g₃ _ h
    intro S hS
    simp only [mem_inter,mem_union,mem_test hS,low,and_assoc]
  · apply bad g₄ _ h
    intro S hS
    simp only [mem_inter,mem_union,mem_test hS,high]

def HasColor (E : Finset (Finset V)) (c : V → ℕ) (T : Finset ℕ) : Prop :=
  ∃ S ∈ E, S.image c = T

theorem pair_pattern (c : V → ℕ) (single : ∀ i, {i} ∈ E)
    (a : HasColor E c {1,2}) (b : HasColor E c {1,5})
    (e : HasColor E c {3,4}) (f : HasColor E c {3,5}) : ¬ Realizable E := by
  apply obstruction c single {1,2,3} {1,2,4,5} {1,3,4} {2,3,4,5}
  · obtain ⟨S,h,h'⟩ := a
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := b
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := e
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := f
    exact ⟨S,h,by rw [h']; decide +kernel⟩

theorem triple_pattern (c : V → ℕ) (single : ∀ i, {i} ∈ E)
    (a : HasColor E c {1,2}) (b : HasColor E c {1,2,3})
    (e : HasColor E c {3,4}) (f : HasColor E c {1,3,4}) : ¬ Realizable E := by
  apply obstruction c single {1,2,3} {1,2,4} {1,3,4} {2,3,4}
  · obtain ⟨S,h,h'⟩ := a
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := b
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := e
    exact ⟨S,h,by rw [h']; decide +kernel⟩
  · obtain ⟨S,h,h'⟩ := f
    exact ⟨S,h,by rw [h']; decide +kernel⟩

end GroupOptimization.Monomial
