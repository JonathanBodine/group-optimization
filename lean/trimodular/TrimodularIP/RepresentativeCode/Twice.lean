import TrimodularIP.RepresentativeCode.Box

/-! # Constrained minimum-cost rows by a TU box on positive and negative parts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Toolkit GroupConstrainedIP.Certificates

namespace Minimum

variable {C : Mat ℤ n m} {x h w : Fin n → ℤ} {M : ℤ}
    {P N : Finset (Fin n)} {y : Fin (n+n) → ℤ}

def twice (C : Mat ℤ n m) := (stack C (-C))ᵀ

theorem twiceTU (ht : C.IsTotallyUnimodular) : (twice C).IsTotallyUnimodular := by
  let f := Fin.append (id : Fin n → Fin n) id
  let s := Fin.append (fun _ : Fin n ↦ (1 : ℤˣ)) (fun _ : Fin n ↦ (-1 : ℤˣ))
  have h := tu_signs (ht.submatrix f id) s (fun _ ↦ 1)
  apply Matrix.IsTotallyUnimodular.transpose
  have he : stack C (-C) = Matrix.of fun i j ↦ (s i : ℤ) * C (f i) j * ((1 : ℤˣ) : ℤ) := by
    ext i j
    cases i using Fin.addCases <;> simp only [stack_left,stack_right,of_apply,s,f,
      Fin.append_left,Fin.append_right,id_eq,Units.val_one,Units.val_neg,one_mul,mul_one,
      neg_mul,Matrix.neg_apply]
  rw [he]
  exact h

def combine (y : Fin (n+n) → ℤ) := fun i : Fin n ↦ y (i.castAdd n) - y (Fin.natAdd n i)

def separate (w : Fin n → ℤ) := Fin.append (fun i ↦ max (w i) 0) (fun i ↦ max (-w i) 0)

theorem combine_sep (w : Fin n → ℤ) : combine (separate w) = w := by
  ext i
  simp only [combine,separate,Fin.append_left,Fin.append_right]
  omega

theorem apply_twice (C : Mat ℤ n m) (y : Fin (n+n) → ℤ) :
    twice C *ᵥ y = Cᵀ *ᵥ combine y := by
  ext i
  simp only [mulVec,dotProduct,twice,transpose_apply,Fin.sum_univ_add,stack_left,stack_right,
    Matrix.neg_apply,combine,neg_mul,sum_neg_distrib,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg]

def limit (P : Finset (Fin n)) (M : ℤ) (i : Fin n) := if i ∈ P then M else 0

def caps (P N : Finset (Fin n)) (M : ℤ) := Fin.append (limit P M) (limit N M)

def permits (P N : Finset (Fin n)) (w : Fin n → ℤ) :=
  (∀ i, 0 < w i → i ∈ P) ∧ (∀ i, w i < 0 → i ∈ N)

def Fits (C : Mat ℤ n m) (h : Fin n → ℤ) (P N : Finset (Fin n)) (M : ℤ) (w : Fin n → ℤ) :=
  Cᵀ *ᵥ w = Cᵀ *ᵥ h ∧ permits P N w ∧ ∀ i, |w i| ≤ M

theorem separate_mem (hw : Fits C h P N M w) :
    InBox (twice C) (Cᵀ *ᵥ h) (Cᵀ *ᵥ h) 0 (caps P N M) (separate w) := by
  have e : twice C *ᵥ separate w = Cᵀ *ᵥ h := by rw [apply_twice,combine_sep,hw.1]
  refine ⟨?_,?_,e.ge,e.le⟩
  · intro i
    cases i using Fin.addCases <;> simp only [Pi.zero_apply,separate,Fin.append_left,
      Fin.append_right,le_max_right]
  intro i
  cases i using Fin.addCases with
  | left j =>
    have h := abs_le.mp (hw.2.2 j)
    have hh := hw.2.1.1 j
    simp only [separate,caps,Fin.append_left,limit]; split <;> grind
  | right j =>
    have h := abs_le.mp (hw.2.2 j)
    have hh := hw.2.1.2 j
    simp only [separate,caps,Fin.append_right,limit]; split <;> grind

theorem combine_mem (hm : 0 ≤ M)
    (hy : InBox (twice C) (Cᵀ *ᵥ h) (Cᵀ *ᵥ h) 0 (caps P N M) y) :
    Fits C h P N M (combine y) := by
  have hl (i : Fin n) : 0 ≤ y (i.castAdd n) ∧ y (i.castAdd n) ≤ limit P M i :=
    ⟨hy.1 _,by simpa only [caps,Fin.append_left] using hy.2.1 (i.castAdd n)⟩
  have hr (i : Fin n) : 0 ≤ y (Fin.natAdd n i) ∧ y (Fin.natAdd n i) ≤ limit N M i :=
    ⟨hy.1 _,by simpa only [caps,Fin.append_right] using hy.2.1 (Fin.natAdd n i)⟩
  refine ⟨(apply_twice C y).symm.trans (le_antisymm hy.2.2.2 hy.2.2.1),⟨?_,?_⟩,?_⟩ <;>
    intro i <;> have ha := hl i <;> have hb := hr i <;>
    unfold limit at ha hb <;> unfold combine <;> split_ifs at * <;> first | intro; assumption | rw [abs_le]; omega | omega

end Minimum

end GroupOptimization.TrimodularIP.RepresentativeCode
