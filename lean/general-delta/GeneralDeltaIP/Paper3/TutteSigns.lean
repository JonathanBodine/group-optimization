import GeneralDeltaIP.SignExtend.Results
import GeneralDeltaIP.Paper3.Clique

/-!
# Tiny obstructions to regularity. Binary tables and integer signings
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical


/- For a binary space in a coordinate basis the matrix of its remaining
columns is signable precisely when the space is regular. A pivot exchanges
one label of this basis with one of the remaining labels. -/
variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

def red (A : Matrix I J ℤ) : Matrix I J (ZMod 2) := A.map (Int.castRingHom _)

@[simp] theorem red_apply (A : Matrix I J ℤ) (i j) : red A i j = (A i j : ZMod 2) := rfl

def Signable (B : Matrix I J (ZMod 2)) : Prop :=
  ∃ A : Matrix I J ℤ, A.IsTotallyUnimodular ∧ red A = B

theorem Signable.sub {R S : Type} (h : Signable B) (u : R → I) (v : S → J) :
    Signable (B.submatrix u v) := by
  obtain ⟨A,tu,rfl⟩ := h
  exact ⟨_,tu.submatrix u v,rfl⟩

theorem Signable.flip (h : Signable B) : Signable Bᵀ := by
  obtain ⟨A,tu,rfl⟩ := h
  exact ⟨_,tu.transpose,rfl⟩

theorem tu_bit (tu : A.IsTotallyUnimodular) (i j) :
    red A i j = 0 ↔ A i j = 0 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [red_apply,← hs]
  cases s <;> decide

theorem align [Fintype I] [Fintype J] (ha : A.IsTotallyUnimodular)
    (ht : T.IsTotallyUnimodular) (eq : red A = red T) :
    ∃ (s : I → ℤˣ) (t : J → ℤˣ), ∀ i j, T i j = s i * A i j * t j := by
  let r := (Fintype.equivFin I).symm
  let c := (Fintype.equivFin J).symm
  obtain ⟨s,t,h⟩ := Polyhedra.uniqueSigning _ _ _ _
    (ha.submatrix r c) (ht.submatrix r c) (by
      intro i j
      exact ((tu_bit ha _ _).symm.trans (by rw [eq]; exact tu_bit ht _ _)))
  exact ⟨s ∘ r.symm,t ∘ c.symm,fun i j ↦ by
    simpa only [submatrix_apply,Equiv.apply_symm_apply,Function.comp_apply] using h (r.symm i) (c.symm j)⟩

theorem red_signs (A : Matrix I J ℤ) (s : I → ℤˣ) (t : J → ℤˣ) :
    red (Matrix.of fun i j ↦ (s i : ℤ) * A i j * t j) = red A := by
  ext i j
  rw [red_apply,of_apply,red_apply]
  rcases Int.isUnit_iff.mp (s i).isUnit with h|h <;>
    rcases Int.isUnit_iff.mp (t j).isUnit with g|g <;> simp [h,g,CharTwo.neg_eq]

abbrev Away (i : I) := {x // x ≠ i}
abbrev rest (i : I) : Away i → I := Subtype.val

def After (A : Matrix I J ℤ) (e : J) : Prop :=
  (A.submatrix id (rest e)).IsTotallyUnimodular

theorem After.sub {R S : Type} (h : After A e) (u : R → I) (v : S → J) (off : ∀ j, v j ≠ e) :
    (A.submatrix u v).IsTotallyUnimodular := by
  unfold After at h
  exact h.submatrix u (fun j ↦ ⟨v j,off j⟩)

theorem After.col (h : After A e) (i : I) (ne : f ≠ e) :
    |A i f| ≤ 1 :=
  (Polyhedra.sign_iff_abs_le _).mp (Matrix.IsTotallyUnimodular.apply h i ⟨f,ne⟩)

def Both (A : Matrix I J ℤ) (e f : J) : Prop := After A e ∧ After A f

theorem Both.small (h : Both A e f) (ne : e ≠ f) (i j) : |A i j| ≤ 1 := by
  by_cases eq : j = e
  · exact h.2.col i (eq ▸ ne)
  exact h.1.col i eq

theorem Both.bit (h : Both A e f) (ne : e ≠ f) (i j) :
    red A i j = 0 ↔ A i j = 0 := by
  have le := abs_le.mp (h.small ne i j)
  have cases : A i j = -1 ∨ A i j = 0 ∨ A i j = 1 := by omega
  rw [red_apply]
  rcases cases with h|h|h <;> rw [h] <;> decide

theorem glue [Fintype I] [Fintype J] (ne : e ≠ f)
    (he : Signable (B.submatrix id (rest e))) (hf : Signable (B.submatrix id (rest f))) :
    ∃ A, red A = B ∧ Both A e f := by
  obtain ⟨X,tx,hx⟩ := he
  obtain ⟨Y,ty,hy⟩ := hf
  let D := {j : J // j ≠ e ∧ j ≠ f}
  let p (j : D) : Away e := ⟨j.val,j.property.1⟩
  let q (j : D) : Away f := ⟨j.val,j.property.2⟩
  have eq : red (Y.submatrix id q) = red (X.submatrix id p) := by
    change (red Y).submatrix id q = (red X).submatrix id p
    rw [hy,hx]
    rfl
  obtain ⟨s,t,auth⟩ := align (ty.submatrix id q) (tx.submatrix id p) eq
  let v (j : Away f) := if h : j.val ≠ e then t ⟨j.val,h,j.property⟩ else 1
  let Z : Matrix I (Away f) ℤ := Matrix.of fun i j ↦ (s i : ℤ) * Y i j * v j
  let A : Matrix I J ℤ := Matrix.of fun i j ↦ if h : j = e then Z i ⟨e,ne⟩ else X i ⟨j,h⟩
  have hz : red Z = B.submatrix id (rest f) := (red_signs Y s v).trans hy
  have same : A.submatrix id (rest e) = X := by
    ext i j
    simp only [A,submatrix_apply,id_eq,rest,of_apply,dite_eq_right j.property]
  have other : A.submatrix id (rest f) = Z := by
    ext i j
    change (if h : j.val = e then Z i ⟨e,ne⟩ else X i ⟨j.val,h⟩) = Z i j
    split
    · exact congrArg (Z i) (Subtype.ext (Eq.symm ‹_›))
    rename_i off
    change X i ⟨j.val,off⟩ = (s i : ℤ) * Y i j * v j
    rw [show v j = t ⟨j.val,off,j.property⟩ from dite_eq_left off]
    exact auth i ⟨j.val,off,j.property⟩
  refine ⟨A,?_,by rw [After,same]; exact tx,by rw [After,other]; exact Polyhedra.tu_signs ty s v⟩
  ext i j
  by_cases je : j = e
  · subst j
    rw [← other] at hz
    exact congrArg (fun M ↦ M i ⟨e,ne⟩) hz
  rw [← same] at hx
  exact congrArg (fun M ↦ M i ⟨j,je⟩) hx

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
