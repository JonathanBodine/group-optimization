import GeneralDeltaIP.Paper5.Walks

/-! # Coloring all surviving readings of passages from one side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X Y : Finset V} {d a : Bool} {g : G}

theorem portApart (sep : Separated τ) (z u : Bool × Fin w) : mate (τ z) ≠ τ u := by
  intro h
  have eq : z = u := sep (by have hh := congrArg Prod.fst h; exact hh)
  subst u
  exact mate_distinct _ h

theorem paint (sep : Separated τ) (leaves : Leaves f τ)
    (no : ∀ g, ¬ Passage f γ τ X d d g) :
    ∃ b : State V → Bool, (∀ x, b (mate x) = !b x) ∧ (∀ z, b (τ z) = z.1) ∧
      ∀ x, PortReach f γ τ X d x → b x = d := by
  let seed (x : State V) := ∃ z, (x = τ z ∧ z.1 = d) ∨ (x = mate (τ z) ∧ z.1 ≠ d)
  let marked (x : State V) := PortReach f γ τ X d x ∨ seed x
  have exclude (x : State V) (r : PortReach f γ τ X d x) (s : seed (mate x)) : False := by
    obtain ⟨⟨a,i⟩,h⟩ := s
    rcases h with ⟨eq,ha⟩ | ⟨eq,ha⟩
    · change a = d at ha
      subst a
      obtain ⟨j,W,u,v,l⟩ := r
      exact no _ ⟨j,i,W,u,by rw [v,← eq,mate_twice],l,rfl⟩
    have h := congrArg mate eq
    rw [mate_twice,mate_twice] at h
    subst x
    exact ha (reachLeaf sep leaves r)
  have apart (x : State V) (r : marked x) (s : marked (mate x)) : False := by
    rcases r with r|r <;> rcases s with s|s
    · exact reachDisjoint no r s
    · exact exclude x r s
    · exact exclude _ s (by rwa [mate_twice])
    obtain ⟨z,hz⟩ := r
    obtain ⟨u,hu⟩ := s
    rcases hz with ⟨rfl,hd⟩|⟨rfl,hd⟩ <;> rcases hu with ⟨eq,he⟩|⟨eq,he⟩
    · exact portApart sep _ _ eq
    · exact he ((congrArg Prod.fst (show u = z from sep (by have hh := congrArg Prod.fst eq.symm; exact hh))).trans hd)
    · exact hd ((congrArg Prod.fst (show z = u from sep (by have hh := congrArg Prod.fst eq; exact hh))).trans he)
    · rw [mate_twice] at eq
      exact portApart sep _ _ eq.symm
  let b (x : State V) := if marked x then d else if marked (mate x) then !d else x.2
  have rev (x : State V) : b (mate x) = !b x := by
    by_cases h : marked x
    · have n : ¬ marked (mate x) := apart x h
      simp [b,h,n,mate_twice]
    by_cases s : marked (mate x)
    · simp [b,h,s]
    simp only [b,ite_eq_right h,ite_eq_right s,mate_twice]
    rfl
  refine ⟨b,rev,?_,fun x r ↦ ite_eq_left (Or.inl r)⟩
  intro z
  by_cases h : z.1 = d
  · exact (show b (τ z) = d from ite_eq_left (Or.inr ⟨z,Or.inl ⟨rfl,h⟩⟩)).trans h.symm
  have e : b (mate (τ z)) = d := ite_eq_left (Or.inr ⟨z,Or.inr ⟨rfl,h⟩⟩)
  rw [rev] at e
  revert h e
  generalize b (τ z) = c
  generalize z.1 = y
  cases c <;> cases y <;> cases d <;> decide

end GroupOptimization.GeneralDeltaIP.Paper.S5
