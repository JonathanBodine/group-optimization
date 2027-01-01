import GeneralDeltaIP.Paper6.ArityMerge

/-! # At most two linear passes through the pivot searches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {r n : ℕ} {U : Rows E} {K D : Set E} {p q : E → E}
  {C : Chart F r n} {e : E ≃ Fin n} {b : Bool}

def pass (C : Chart F r n) (e : E ≃ Fin n) (K : Set E) (b : Bool)
    (q : E → E) : ℕ → (E → E) → (E → E)
  | 0,p => p
  | k+1,p =>
    match search C e K b q p with
    | none => p
    | some j => pass C e K b q k (merge p (j.result e) j.1.1)

def lower (C : Chart F r n) (e : E ≃ Fin n) (K : Set E) :=
  pass C e K false id n id

def upper (C : Chart F r n) (e : E ≃ Fin n) (K : Set E) :=
  let q := lower C e K
  pass C e K true q n q

variable [Fintype E]

theorem pass_ok (std : Standard C) (e : E ≃ Fin n) (K : Set E) (b : Bool)
    (q : E → E) (P : (E → E) → Prop)
    (step : ∀ {p D x}, Move (host C e) K b q p D x → P p → P (merge p D x))
    (p : E → E) (start : P p) :
    let out := pass C e K b q n p
    P out ∧ search C e K b q out = none := by
  have size : Move.size p ≤ n := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_congr e,Fintype.card_fin]
  have prove (k : ℕ) (p : E → E) (ok : P p) (le : Move.size p ≤ k) :
      P (pass C e K b q k p) ∧ search C e K b q (pass C e K b q k p) = none := by
    induction k generalizing p with
    | zero =>
      refine ⟨ok,?_⟩
      rw [pass]
      cases h : search C e K b q p with
      | none => rfl
      | some j => have := (found std h).decrease; omega
    | succ k ih =>
      rw [pass]
      split
      · next h => exact ⟨ok,h⟩
      next j h =>
        have change := found std h
        exact ih _ (step change ok) (by have := change.decrease; omega)
  exact prove n p start size

theorem lower_ok (std : Standard C) (e : E ≃ Fin n) (K : Set E) :
    Lower (host C e) K (lower C e K) := by
  let U := host C e
  let R := fun D ↦ cutOrder U D ≤ 1 ∧ One K D
  have small (S : Set E) (sub : S.Subsingleton) : R S := by
    refine ⟨(cutOrder_le_card _ _).trans ?_,fun _ hi _ hj ↦ sub hi.2 hj.2⟩
    exact (Fintype.card_le_one_iff.mpr fun i j : S ↦ Subtype.ext (sub i.property j.property))
  obtain ⟨result,done⟩ := pass_ok std e K false id (fun p ↦ ∀ j, R (fiber p j))
    (fun h holds ↦ h.preserves holds (small _ Set.subsingleton_empty) ⟨h.thin,h.lower rfl⟩)
    id (fun j ↦ small _ (show ({j} : Set E).Subsingleton from Set.subsingleton_singleton))
  exact ⟨fun j ↦ (result j).1,fun j ↦ (result j).2,fun _ ↦ stuck std done⟩

theorem upper_ok (std : Standard C) (e : E ≃ Fin n) (K : Set E) :
    Upper (host C e) K (lower C e K) (upper C e K) := by
  let q := lower C e K
  let U := host C e
  have base := lower_ok std e K
  let R := fun D ↦ cutOrder U D ≤ 2 ∧ (Uniform q D ∨ Disjoint K D ∧ Triple q D)
  let P := fun (p : E → E) ↦ (∀ ⦃x y⦄, q x = q y → p x = p y) ∧ ∀ j, R (fiber p j)
  have start : P q := by
    refine ⟨fun _ _ h ↦ h,fun j ↦ ⟨(base.thin j).trans (by decide),Or.inl ?_⟩⟩
    intro i hi k hk
    exact (show q i = j from hi).trans (show q k = j from hk).symm
  have empty : R ∅ := by
    refine ⟨(cutOrder_le_card _ _).trans (by simp),Or.inl ?_⟩
    intro i hi
    contradiction
  obtain ⟨⟨coarse,result⟩,done⟩ := pass_ok std e K true q P
    (fun h holds ↦ ⟨fun _ _ eq ↦ h.join (holds.1 eq),
      h.preserves holds.2 empty ⟨h.thin,Or.inr (h.upper rfl)⟩⟩) q start
  exact ⟨base,coarse,fun j ↦ (result j).1,fun j ↦ (result j).2,
    fun _ ↦ stuck_two std done coarse⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
