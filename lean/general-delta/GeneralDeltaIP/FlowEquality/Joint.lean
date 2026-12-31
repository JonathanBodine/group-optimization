import GeneralDeltaChallenges.FlowEqualityStock
import GeneralDeltaIP.FlowEquality.Lost

/-! # Independence modulo two nested subspaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset Module
open scoped Classical

variable {V U K : Type} [Field K] {W Q : Submodule K (U → K)}
  {P : Matrix U (State V) K} {A B : Finset (State V)} {x : State V}

@[simp] theorem hull_empty (W : Submodule K (U → K)) (P : Matrix U (State V) K) :
    hull W P ∅ = W := by simp [hull]

theorem hull_insert (W : Submodule K (U → K)) (P : Matrix U (State V) K)
    (A : Finset (State V)) (x : State V) :
    hull W P (insert x A) = hull W P A ⊔ plane K (P.col x) (P.col (mate x)) := by
  rw [hull,hull,plane,sup_assoc,← Submodule.span_union]
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq,Set.mem_union,mem_insert,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,rfl|hy,h⟩
    · exact Or.inr h
    exact Or.inl ⟨y,hy,h⟩
  rintro (⟨y,hy,h⟩|h)
  · exact ⟨y,Or.inr hy,h⟩
  exact ⟨x,Or.inl rfl,h⟩

theorem hull_mono (W : Submodule K (U → K)) (P : Matrix U (State V) K)
    (h : B ⊆ A) : hull W P B ≤ hull W P A :=
  by
    unfold hull
    refine sup_le_sup le_rfl (Submodule.span_mono ?_)
    rintro _ ⟨y,m,eq⟩
    exact ⟨y,h m,eq⟩

theorem Joint.mono (h : Joint W P A) (sub : B ⊆ A) : Joint W P B :=
  fun _ s _ m ↦ h _ (s.trans sub) _ (sub m)

theorem Joint.extend (h : Joint W P A)
    (new : Independent (hull W P A) (P.col x) (P.col (mate x))) : Joint W P (insert x A) := by
  intro B sub y m out
  by_cases hx : x ∈ B
  · have rest : B.erase x ⊆ A := fun z hz ↦
      (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    have inside : y ∈ A := (mem_insert.mp m).resolve_left (fun eq ↦ out (eq ▸ hx))
    have s : insert y (B.erase x) ⊆ A := insert_subset inside rest
    have ok := new.mono (hull_mono W P s)
    rw [hull_insert] at ok
    rw [← insert_erase hx,hull_insert]
    exact (h _ rest y inside (fun m ↦ out (mem_erase.mp m).2)).extend ok
  have rest : B ⊆ A := fun z hz ↦
    (mem_insert.mp (sub hz)).resolve_left (fun eq ↦ hx (eq ▸ hz))
  rcases mem_insert.mp m with rfl|mem
  · exact new.mono (hull_mono W P rest)
  exact h B rest y mem out

variable [Fintype U]

theorem Joint.dim (h : Joint W P A) :
    finrank K (hull W P A) = finrank K W + 2*A.card := by
  induction A using Finset.induction_on with
  | empty => rw [hull_empty]; simp
  | @insert x A fresh ih =>
    have inside : A ⊆ insert x A := subset_insert ..
    have ok := h _ inside x (mem_insert_self ..) fresh
    rw [hull_insert,ok.dim,ih (h.mono inside),card_insert_of_notMem fresh]
    omega

theorem Joint.loss (h : Joint W P A) (Q : Submodule K (U → K))
    (bad : ∀ x ∈ A, ¬Independent (W ⊔ Q) (P.col x) (P.col (mate x))) :
    A.card ≤ finrank K Q := by
  have spread : finrank K (hull (W ⊔ Q) P A) ≤
      finrank K W + finrank K Q + A.card := by
    clear h
    induction A using Finset.induction_on with
    | empty => rw [hull_empty]; simpa using dim_sum W Q
    | @insert x A fresh ih =>
      let R := hull (W ⊔ Q) P A
      have lim := ih (fun _ m ↦ bad _ (mem_insert_of_mem m))
      have dep : ¬ Independent R (P.col x) (P.col (mate x)) := fun a ↦
        bad x (mem_insert_self ..) (a.mono le_sup_left)
      obtain ⟨T,le,left,right,u,eq⟩ := dependent dep
      rw [hull_insert,card_insert_of_notMem fresh,← add_assoc]
      have more : R ⊔ plane K (P.col x) (P.col (mate x)) ≤ T := sup_le le (plane_le left right)
      refine (Submodule.finrank_mono more).trans ?_
      rw [eq]
      exact (dim_sum _ _).trans (Nat.add_le_add lim (finrank_span_singleton_le u))
  have le : hull W P A ≤ hull (W ⊔ Q) P A := sup_le_sup le_sup_left le_rfl
  have bound := (Submodule.finrank_mono le).trans spread
  rw [h.dim] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Equality
