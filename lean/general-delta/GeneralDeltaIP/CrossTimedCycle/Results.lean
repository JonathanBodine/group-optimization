import GeneralDeltaChallenges.CrossWalk

/-! # Ordered samples exclude directed cycles of timed arcs -/

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Relation
open scoped Classical

private theorem finite_walk {V : Type} {r : V → V → Prop} {x y : V}
    (h : TransGen r x y) :
    ∃ A : Finset V, ∀ f : V → ℤ,
      (∀ i ∈ A, ∀ j ∈ A, r i j → f i < f j) → f x < f y := by
  induction h with
  | @single y e =>
    exact ⟨{x, y}, fun _ hf ↦ hf x (by simp) y (by simp) e⟩
  | @tail y z _ e ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨insert y (insert z A), fun f hf ↦ lt_trans (hA f ?_) (hf y
      (by simp) z (by simp) e)⟩
    exact fun i hi j hj ↦ hf i (by simp [hi]) j (by simp [hj])

theorem noTimedCycle : NoTimedCycle := by
  intro R C S T P ord v h
  obtain ⟨A, hA⟩ := finite_walk h
  let I := {z : R × ℤ // (Sum.inl z.1, z.2) ∈ A}
  let J := {z : C × ℤ // (Sum.inr z.1, z.2) ∈ A}
  let : Fintype I := Fintype.ofInjective
    (fun z : I ↦ (⟨(Sum.inl z.val.1, z.val.2), z.property⟩ : ↥A))
    (fun _ _ eq ↦ Subtype.ext (Prod.ext
      (Sum.inl.inj (congrArg Prod.fst (congrArg Subtype.val eq)))
      (congrArg (fun z : ↥A ↦ z.val.2) eq)))
  let : Fintype J := Fintype.ofInjective
    (fun z : J ↦ (⟨(Sum.inr z.val.1, z.val.2), z.property⟩ : ↥A))
    (fun _ _ eq ↦ Subtype.ext (Prod.ext
      (Sum.inr.inj (congrArg Prod.fst (congrArg Subtype.val eq)))
      (congrArg (fun z : ↥A ↦ z.val.2) eq)))
  obtain ⟨u, w, order⟩ := ord (fun i : I ↦ i.val.1) (fun j : J ↦ j.val.1)
    (fun i ↦ i.val.2) (fun j ↦ j.val.2)
  let f : Vertex R C × ℤ → ℤ
    | (.inl i, a) => if hi : (Sum.inl i, a) ∈ A then u ⟨(i,a), hi⟩ else 0
    | (.inr j, b) => if hj : (Sum.inr j, b) ∈ A then w ⟨(j,b), hj⟩ else 0
  refine (lt_irrefl (f v)) (hA f ?_)
  rintro ⟨i, a⟩ hi ⟨j, b⟩ hj e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact False.elim e
    | inr j =>
      simp only [f, dite_eq_left hi, dite_eq_left hj]
      exact (order ⟨(i,a), hi⟩ ⟨(j,b), hj⟩).2 e
  | inr i =>
    cases j with
    | inr j => exact False.elim e
    | inl j =>
      simp only [f, dite_eq_left hi, dite_eq_left hj]
      exact (order ⟨(j,b), hj⟩ ⟨(i,a), hi⟩).1 e

end GroupOptimization.GeneralDeltaIP.Cross
