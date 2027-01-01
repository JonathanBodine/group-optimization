import GeneralDeltaIP.Paper6.ArityView

/-! # Number cells by the first physical label or by the anchor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Input
variable {N : ℕ} (B : Input h m n) (e : Labels m n ≃ Fin N) (u : Labels m n → Labels m n)

def first {J : Type} (p : Fin n → J) (i : Fin n) : Fin n :=
  (univ.filter fun j ↦ p j = p i).min' ⟨i,by simp⟩

theorem first_label {J : Type} (p : Fin n → J) (i : Fin n) : p (first p i) = p i :=
  (Finset.mem_filter.mp (Finset.min'_mem (univ.filter fun k ↦ p k = p i) ⟨i,by simp⟩)).2

theorem first_eq {J : Type} (p : Fin n → J) (i j : Fin n) :
    first p i = first p j ↔ p i = p j := by
  constructor
  · intro eq
    rw [← first_label p i,eq,first_label p j]
  intro h
  have same : univ.filter (fun k ↦ p k = p i) = univ.filter (fun k ↦ p k = p j) := by rw [h]
  unfold first
  simp only [same]

def key : Labels m n → Labels m n :=
  Sum.elim (physical m ∘ first (B.parts u)) (anchor n)

def cells : Shore.Family N := fun i ↦ univ.filter fun k ↦ e (B.key u (e.symm k)) = i

theorem cells_partition : Shore.Partition (B.cells e u) := by
  intro j
  exact ⟨_,by simp [cells],fun _ hj ↦ (mem_filter.mp hj).2.symm⟩

theorem cells_back (i : Fin N) (j : Labels m n) :
    j ∈ back e (B.cells e u i) ↔ B.key u j = e.symm i := by
  simp [back,cells,Equiv.eq_symm_apply]

theorem cells_case (i : Fin N) : B.Cell u (back e (B.cells e u i)) := by
  cases he : e.symm i with
  | inl a =>
    by_cases emp : back e (B.cells e u i) = ∅
    · exact .inl emp
    obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr emp
    rw [cells_back,he] at hj
    cases j with
    | inr j => simp [key,anchor] at hj
    | inl j =>
      right
      left
      refine ⟨B.parts u j,?_⟩
      ext (b|b)
      · rw [cells_back,he,← hj]
        simp [physical,key,first_eq,fiber]
      rw [cells_back,he,← hj]
      simp [key,physical,anchor]
  | inr k =>
    right
    right
    refine ⟨k,?_⟩
    ext (b|b) <;> rw [cells_back,he] <;> simp [key,physical,anchor]

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
