import TrimodularIP.Structure.Extreme

/-!
# The binary special case of the TU optimization subproblem

This file describes its mathematical input and output in the y coordinates
of equation (tu-label). A second minimization can resolve ties by the number
of ones. Finiteness gives the specification even for real objectives. The
timed solver in Corollary 5.4 of Paper II requires rational input.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ}

structure Label (ι : Type) (n : ℕ) where
  D : Matrix ι (Fin n) ℤ
  fixed : Set ι
  H : Fin n → ℤ
  modulus : ℤ
  target : ℤ

namespace Label

variable (P : Label ι n)

structure Feasible (y : Fin n → ℤ) : Prop where
  lower : 0 ≤ P.D *ᵥ y
  upper : ∀ i, (P.D *ᵥ y) i ≤ 1
  vanish : ∀ i ∈ P.fixed, (P.D *ᵥ y) i = 0
  residue : P.H ⬝ᵥ y ≡ P.target [ZMOD P.modulus]

def weight (y : Fin n → ℤ) := ∑ i, (P.D *ᵥ y) i

/-- The second component compares the number of nonzero entries of Dy. -/
def Answer (c : ι → ℝ) : Option (Fin n → ℤ) → Prop
  | none => ∀ y, ¬P.Feasible y
  | some y => P.Feasible y ∧ ∀ z, P.Feasible z →
    c ⬝ᵥ realVec (P.D *ᵥ y) ≤ c ⬝ᵥ realVec (P.D *ᵥ z) ∧
    (c ⬝ᵥ realVec (P.D *ᵥ y) = c ⬝ᵥ realVec (P.D *ᵥ z) → P.weight y ≤ P.weight z)

omit [Fintype ι] in
theorem finite (hi : HasIdentityRows P.D) : {y | P.Feasible y}.Finite := by
  refine (Set.finite_Icc (0 : Fin n → ℤ) 1).subset ?_
  intro y hy
  have h : P.Feasible y := hy
  constructor
  · intro j
    obtain ⟨i,hi⟩ := hi.integral j
    rw [← hi y]
    exact h.lower i
  · intro j
    obtain ⟨i,hi⟩ := hi.integral j
    rw [← hi y]
    exact h.upper i

theorem answer_exists (hi : HasIdentityRows P.D) (c : ι → ℝ) : ∃ r, P.Answer c r := by
  let f := fun y ↦ c ⬝ᵥ realVec (P.D *ᵥ y)
  by_cases h : ∃ y, P.Feasible y
  · let s := (P.finite hi).toFinset
    have mem (y) : y ∈ s ↔ P.Feasible y := Set.Finite.mem_toFinset _
    have ne : s.Nonempty := ⟨h.choose,(mem _).mpr h.choose_spec⟩
    obtain ⟨x,hx,hm⟩ := s.exists_min_image f ne
    obtain ⟨y,hy,hw⟩ := (s.filter fun y ↦ f y = f x).exists_min_image P.weight
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    refine ⟨some y,(mem _).mp hy',fun z hz ↦
      ⟨he.trans_le (hm z ((mem _).mpr hz)), fun eq ↦ ?_⟩⟩
    exact hw z (mem_filter.mpr ⟨(mem _).mpr hz,eq.symm.trans he⟩)
  · exact ⟨none,not_exists.mp h⟩

end Label

end GroupOptimization.TrimodularIP
