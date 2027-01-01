import GeneralDeltaIP.Paper3.CliqueBall

/-!
# Matching contractions in a spanning clique
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

structure Matching (I M : Type) where
  a : I → M
  b : I → M
  left : Injective a
  right : Injective b
  apart : ∀ i j, a i ≠ b j

namespace Matching

variable {I M E : Type} (m : Matching I M)

def used := Set.range m.a ∪ Set.range m.b

abbrev Nodes := I ⊕ ↥(m.usedᶜ)

def rep : m.Nodes → M := Sum.elim m.a Subtype.val

def merge : Bits M →ₗ[ZMod 2] Bits m.Nodes where
  toFun x := Sum.elim (fun i ↦ x (m.a i) + x (m.b i)) (fun j ↦ x j)
  map_add' x y := by
    funext j
    cases j with
    | inl i => exact add_add_add_comm _ _ _ _
    | inr i => rfl
  map_smul' c x := by
    funext j
    cases j with
    | inl i => exact (mul_add c _ _).symm
    | inr i => rfl

theorem unused_a (t : ↥(m.usedᶜ)) (i : I) : t.val ≠ m.a i :=
  fun he ↦ t.property (Or.inl ⟨i,he.symm⟩)

theorem unused_b (t : ↥(m.usedᶜ)) (i : I) : t.val ≠ m.b i :=
  fun he ↦ t.property (Or.inr ⟨i,he.symm⟩)

variable [DecidableEq M] [DecidableEq I]

theorem merge_a (i : I) :
    m.merge (Pi.single (m.a i) 1) = Pi.single (Sum.inl i : m.Nodes) 1 := by
  ext j
  cases j with
  | inl j =>
    have ne := (m.apart i j).symm
    simp [merge, Pi.single_apply, m.left.eq_iff,ne]
  | inr j => simp [merge,m.unused_a j i]

theorem merge_b (i : I) :
    m.merge (Pi.single (m.b i) 1) = Pi.single (Sum.inl i : m.Nodes) 1 := by
  ext j
  cases j with
  | inl j => simp [merge,Pi.single_apply,m.right.eq_iff,m.apart j i]
  | inr j => simp [merge,m.unused_b j i]

theorem merge_one (i : m.Nodes) : m.merge (Pi.single (m.rep i) 1) = Pi.single i 1 := by
  cases i with
  | inl i => exact m.merge_a i
  | inr i =>
    ext j
    cases j with
    | inl j => simp [rep,merge,(m.unused_a i j).symm,(m.unused_b i j).symm]
    | inr j => simp [rep,merge,Pi.single_apply,Subtype.ext_iff]

variable [Fintype I] [Fintype M]

theorem contract {A : Mat M E} {U : Space E} (shows : Shows U A) (full : Complete A) :
    ∃ S : Set E, Shows (center U S) (colMap m.merge A) ∧ Complete (colMap m.merge A) := by
  let S := {e | m.merge (A.col e) = 0}
  refine ⟨S,shows_center shows _ m.rep _ (fun _ he ↦ he) ?_,
    complete_map full _ m.rep m.merge_one⟩
  intro v hv t
  by_cases ht : t ∈ m.used
  · rcases ht with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [m.merge_a,dotProduct_single_one]
      rfl
    rw [m.merge_b,dotProduct_single_one]
    obtain ⟨e,he⟩ := full.pairs _ _ (m.apart i i)
    have inS : e ∈ S := by
      change m.merge (A.col e) = 0
      rw [he,map_add,m.merge_a,m.merge_b,twice]
    have eq := hv e inS
    rw [he,dotProduct_add,dotProduct_single_one,dotProduct_single_one] at eq
    exact (by decide : ∀ x y : ZMod 2, x+y = 0 → y=x) _ _ eq
  rw [show m.merge (Pi.single t 1) = Pi.single (Sum.inr ⟨t,ht⟩ : m.Nodes) 1
    from m.merge_one (Sum.inr ⟨t,ht⟩),dotProduct_single_one]
  rfl

end Matching

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
