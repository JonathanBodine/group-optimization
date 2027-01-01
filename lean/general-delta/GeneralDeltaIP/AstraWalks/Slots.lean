import GeneralDeltaChallenges.AstraWalksContacts
import GeneralDeltaIP.TimeChoice.Results

/-! # Symmetric assignment with exactly n available terminal slots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

open LinkCover
abbrev Aug (V : Type) (n : ℕ) := State V ⊕ Fin n

def Move (P : Linkage D n) : Aug V n → Aug V n → Prop
  | .inl x,.inl y => Next P x (mate y)
  | .inl x,.inr j => x = (P.paths j).finish
  | .inr j,.inl y => mate y = (P.paths j).start
  | .inr _,.inr _ => False

def Permit (D : Digraph (State V)) (S : Finset (State V)) : Aug V n → Aug V n → Prop
  | .inl x,.inl y => Edge D x y
  | .inl x,.inr _ => x ∈ S.image mate
  | .inr _,.inl x => x ∈ S.image mate
  | .inr _,.inr _ => False

def price (H : Digraph (State V)) : Aug V n → Aug V n → ℤ
  | .inl x,.inl y => Prices.fare H x y
  | _,_ => 0

theorem price_nn (H : Digraph (State V)) (a b : Aug V n) : 0 ≤ price H a b := by
  cases a <;> cases b
  · exact Prices.nonneg _ _ _
  all_goals exact le_rfl

theorem price_symm (h : Displays f H) (a b : Aug V n) : price H a b = price H b a := by
  cases a <;> cases b
  · exact Prices.symmetric h _ _
  all_goals rfl

theorem permit_symm (d : Displays f D) {a b : Aug V n} (p : Permit D S a b) : Permit D S b a := by
  cases a <;> cases b
  · exact d.symmetric p
  all_goals exact p

theorem mate_inj : Function.Injective (mate (V := V)) :=
  Function.LeftInverse.injective (g := mate) mate_twice

theorem moved (P : Linkage D n) (a : Aug V n) : ∃ b, Move P a b := by
  cases a with
  | inr j => exact ⟨.inl (mate (P.paths j).start),mate_twice _⟩
  | inl x =>
    by_cases m : x ∈ P.ends
    · obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact ⟨.inr i,rfl⟩
    obtain ⟨y,k⟩ := successor P x m
    exact ⟨.inl (mate y),by rwa [Move,mate_twice]⟩

theorem Move.inj {a b c : Aug V n} (u : Move P a c) (v : Move P b c) : a = b := by
  cases c with
  | inr j =>
    cases a <;> cases b <;> simp only [Move] at u v
    exact congrArg Sum.inl (u.trans v.symm)
  | inl x =>
    cases a <;> cases b <;> simp only [Move] at u v
    · exact congrArg Sum.inl (u.injective v)
    · exact (u.not_start (mem_image.mpr ⟨_,mem_univ _,v.symm⟩)).elim
    · exact (v.not_start (mem_image.mpr ⟨_,mem_univ _,u.symm⟩)).elim
    rename_i i j
    congr 1
    by_contra ne
    exact P.disjoint ne (a := mate x) (u.symm ▸ List.head_mem (P.paths i).nonempty)
      (v.symm ▸ List.head_mem (P.paths j).nonempty)

theorem Move.permitted (l : P.starts ⊆ S) (r : P.ends ⊆ S.image mate)
    {a b : Aug V n} (u : Move P a b) : Permit D S a b := by
  cases a <;> cases b <;> simp only [Move,Permit] at u ⊢
  · rcases u.adj with h|h
    · exact Or.inl (by rw [h,mate_twice])
    exact Or.inr h
  · exact r (mem_image.mpr ⟨_,mem_univ _,u.symm⟩)
  · exact mem_image.mpr ⟨_,l (mem_image.mpr ⟨_,mem_univ _,rfl⟩),by rw [← u,mate_twice]⟩

variable [Fintype V]
theorem complete (P : Linkage D n) :
    ∃ σ : Aug V n → Aug V n, Function.Bijective σ ∧ ∀ a b, Move P a b ↔ σ a = b := by
  choose σ h using moved P
  have inj : Function.Injective σ := fun a b e ↦ (h a).inj (e.symm ▸ h b)
  have bij : Function.Bijective σ := ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨σ,bij,?_⟩
  intro a b
  obtain ⟨c,rfl⟩ := bij.2 b
  exact ⟨fun k ↦ congrArg σ (k.inj (h c)),fun e ↦ e ▸ h a⟩

theorem price_sum (H : Digraph (State V)) (σ : Aug V n → Aug V n) :
    ∑ a, price H a (σ a) = ∑ x : State V, price H (.inl x) (σ (.inl x)) := by
  rw [Fintype.sum_sum_type]
  simp [price]

theorem complete_cost {σ : Aug V n → Aug V n} (h : ∀ a b, Move P a b ↔ σ a = b)
    (H : Digraph (State V)) : ∑ a, price H a (σ a) = weight H P := by
  rw [price_sum,weight]
  apply sum_congr rfl
  intro x _
  have u := (h _ _).mpr (rfl : σ (.inl x) = _)
  split
  · next hit =>
    obtain ⟨y,g,no⟩ := hit
    obtain ⟨s,ne⟩ := next_of_arc g
    rw [(h _ (.inl (mate y))).mp (by rwa [Move,mate_twice]),price]
    exact Prices.charged ne no
  next miss =>
    cases e : σ (.inl x) with
    | inr => rfl
    | inl y =>
      rw [e,Move] at u
      rw [price]
      rcases u.arc with a|a
      · rw [a]
        simpa only [mate_twice] using Prices.base H (mate y)
      have good : H.Adj x (mate y) := by_contra fun k ↦ miss ⟨_,a,k⟩
      simpa only [mate_twice] using Prices.free good

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
