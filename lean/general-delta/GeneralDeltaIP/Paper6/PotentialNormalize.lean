import GeneralDeltaIP.Paper6.PotentialClip
import GeneralDeltaIP.Paper6.PotentialMachine

/-! # The bounded translate has only small entries and no new unbalanced sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n k g d B : ℕ} {C : Stable.Box.System (Fin n)} {w t x z : Fin n → ℤ}

def clamp (k : ℕ) (a : ℤ) : ℤ := max (-(k:ℤ)-1) (min k a)

theorem clampBounds (k : ℕ) (a : ℤ) :
    -(k:ℤ)-1 ≤ clamp k a ∧ clamp k a ≤ k := by unfold clamp; omega

theorem clampIff {v a : ℤ} (h : |v| ≤ k) :
    v ≤ clamp k a ↔ v ≤ a := by
  have := abs_le.mp h
  unfold clamp
  omega

def narrow (k : ℕ) (C : Stable.Box.System (Fin n)) (z : Fin n → ℤ) :
    Stable.Box.System (Fin n) where
  k := k
  upper i := clamp k (C.upper i - atLit z i)
  bound i j := if edge C i j
    then clamp (2*k) (C.bound i j - (atLit z i + atLit z j)) else 2*k
  box _ := (clampBounds _ _).2
  symm i j := by
    have e : edge C i j ↔ edge C j i := ⟨(signs C).symm,(signs C).symm⟩
    rw [e,C.symm,add_comm]

theorem subset {i j} (h : edge (narrow k C z) i j) : edge C i j := by
  have a := h.2
  by_contra no
  simp [narrow,no] at a

theorem packing {r} (h : Clause.Packing (signs C) r) (z : Fin n → ℤ) (k) :
    Clause.Packing (signs (narrow k C z)) r := by
  intro m A dis bad
  refine h A dis fun i bal ↦ bad i ?_
  obtain ⟨c,ok⟩ := bal
  exact ⟨c,fun a b ha hb e ↦ ok a b ha hb (subset e)⟩

theorem absLit {y : Fin n → ℤ} (h : ∀ i, |y i| ≤ k) (i : Literal (Fin n)) :
    |atLit y i| ≤ k := by
  unfold atLit act
  split <;> simpa using h i.1

theorem pairClamp {y : Fin n → ℤ} (h : ∀ i, |y i| ≤ k) (i j : Literal (Fin n)) :
    |atLit y i + atLit y j| ≤ ((2*k:ℕ):ℤ) := by
  simpa [two_mul] using (abs_add_le _ _).trans (add_le_add (absLit h i) (absLit h j))

theorem narrow_iff (y : Fin n → ℤ) :
    holds (narrow k C z) y ↔ holds C (z+y) ∧ ∀ i, |y i| ≤ k := by
  constructor
  · intro h
    have b (i) : |y i| ≤ k := abs_le.mpr (bounds h i)
    refine ⟨⟨fun i ↦ ?_,fun i j e ↦ ?_⟩,b⟩
    · rw [atAdd,add_comm]
      exact le_sub_iff_add_le.mp ((clampIff (absLit b i)).mp (h.1 i))
    have l : atLit y i + atLit y j ≤ (narrow k C z).bound i j := by
      by_cases ok : edge (narrow k C z) i j
      · exact h.2 i j ok
      have le : 2*(k:ℤ) ≤ (narrow k C z).bound i j := le_of_not_gt fun lt ↦ ok ⟨e.1,lt⟩
      exact le_trans ((le_abs_self _).trans ((pairClamp b i j).trans_eq (by push_cast; rfl))) le
    simp only [narrow,ite_eq_left e] at l
    rw [atAdd,atAdd]
    linarith [(clampIff (pairClamp b i j)).mp l]
  rintro ⟨h,b⟩
  constructor
  · intro i
    have a := h.1 i
    rw [atAdd] at a
    exact (clampIff (absLit b i)).mpr (by omega)
  intro i j e
  have a := h.2 i j (subset e)
  rw [atAdd,atAdd] at a
  simp only [narrow,ite_eq_left (subset e)]
  exact (clampIff (pairClamp b i j)).mpr (by omega)

variable {H I : Type} [AddCommGroup H] [Fintype H] [Fintype I]

omit [Fintype H] in
theorem translate {f : (Fin n → ℤ) → H} (h : Local d f) (z : Fin n → ℤ) :
    Local d (fun y ↦ f (z+y)) := by
  intro x y
  have eq : (fun S ↦ f (z+patch x y S)) = fun S ↦ f (patch (z+x) (z+y) S) := by
    funext S
    apply congrArg f
    ext i
    simp [patch]
    split <;> simp
  rw [eq]
  exact h _ _

theorem localized {f : (Fin n → ℤ) → H} {R : I → Reading n}
    (size : Fintype.card H ≤ g) (h : Short C R B) (hf : Compatible R f) (loc : Local d f)
    (hx : holds C x) (ht : Center C w t)
    {X} (ans : Captures g d (narrow (B+g+1) C (Stable.Box.floor t)) w X) :
    ∃ a ∈ X, a.ok ∧ f (Stable.Box.floor t + a.x) = f x ∧ w ⬝ᵥ x ≤ w ⬝ᵥ (Stable.Box.floor t + a.x) := by
  let z := Stable.Box.floor t
  obtain ⟨y,hy,eq,le,close⟩ := clip size h hf hx ht
  have he : z+(y-z) = y := add_sub_cancel _ _
  have ok : holds (narrow (B+g+1) C z) (y-z) := by
    rw [narrow_iff,he]
    exact ⟨hy,fun i ↦ by simpa [z] using close i⟩
  obtain ⟨a,mem,valid,label,profit⟩ := ans.2 _ size (translate loc z) _ ok
  rw [he] at label
  refine ⟨a,mem,valid,label.trans eq,le.trans ?_⟩
  rw [← he,dotProduct_add,dotProduct_add]
  exact add_le_add_right profit _

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
