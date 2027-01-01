import GeneralDeltaIP.Paper6.ArityBoardCode

/-! # Describing each cut mask using comparisons of numbered class labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

section
variable {h n m k : ℕ} (B : Input h m n)

def back (p : Fin (Number.count m n) → Fin (Number.count m n)) :=
  Rename.pull (names m n) p

def sets (p : Fin (Number.count m n) → Fin (Number.count m n)) :=
  B.cells (names m n) (back p)

theorem firstIff {J : Type} (f : Fin n → J) (i j : Fin n) :
    Input.first f j = i ↔ f j = f i ∧ ∀ a, f a = f i → i ≤ a := by
  have below (a) (eq : f a = f j) : Input.first f j ≤ a :=
    min'_le (univ.filter fun b ↦ f b = f j) a (mem_filter.mpr ⟨mem_univ _,eq⟩)
  constructor
  · rintro rfl
    exact ⟨(Input.first_label _ _).symm,fun a eq ↦ below a (eq.trans (Input.first_label _ _))⟩
  rintro ⟨same,least⟩
  exact le_antisymm (below i same.symm) (least _ ((Input.first_label _ _).trans same))

theorem recognized (p : Fin (Number.count m n) → Fin (Number.count m n))
    (i j : Fin (Number.count m n)) :
    j ∈ sets B p i ↔
      (n ≤ i.val ∧ j = i) ∨
      (i.val < n ∧ j.val < n ∧ p j = p i ∧
        ∀ b : Fin n, p (b.castAdd (links m)) = p i → i.val ≤ b.val) := by
  have eq : j ∈ sets B p i ↔ B.key (back p) ((names m n).symm j) = (names m n).symm i := by
    simp [sets,Input.cells,Equiv.eq_symm_apply]
  rw [eq]
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      rw [Number.first,Number.first]
      have same (d : Fin n) :
          B.parts (back p) d = B.parts (back p) i ↔
            p (d.castAdd (links m)) = p (i.castAdd (links m)) :=
        Rename.eq _
      simp [Input.key,Input.physical,firstIff,same,i.isLt,j.isLt,not_le.mpr i.isLt]
    | right k =>
      simp [Number.first,Number.last,Input.key,Input.physical,Input.anchor,not_le.mpr i.isLt]
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      simp [Number.first,Number.last,Input.key,Input.physical,Input.anchor]
    | right k =>
      simp [Number.last,Input.key,Input.anchor]

end

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
