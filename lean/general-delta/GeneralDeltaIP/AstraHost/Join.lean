import GeneralDeltaChallenges.AstraHostJoin
import GeneralDeltaIP.AstraHost.Stack
import GeneralDeltaIP.AstraHost.Coordinate

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

variable {p n q r : ℕ} {R : Type}

@[simp] theorem cjoin_left (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i j) : cjoin A B i (Fin.castAdd q j) = A i j := by simp [cjoin]

@[simp] theorem cjoin_right (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i j) : cjoin A B i (Fin.natAdd n j) = B i j := by simp [cjoin]

@[simp] theorem rjoin_top (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin q) (Fin p) R)
    (i) : rjoin A B (Fin.castAdd q i) = A i := Fin.append_left ..

@[simp] theorem rjoin_bottom (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin q) (Fin p) R)
    (i) : rjoin A B (Fin.natAdd n i) = B i := Fin.append_right ..

@[simp] theorem cjoin_col_left (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (j) : (cjoin A B).col (Fin.castAdd q j) = A.col j := by ext; simp

@[simp] theorem cjoin_col_right (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (j) : (cjoin A B).col (Fin.natAdd n j) = B.col j := by ext; simp

theorem cjoin_eq (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    cjoin A B = (A.fromCols B).submatrix id finSumFinEquiv.symm := by
  ext i j
  induction j using Fin.addCases <;> simp

theorem rjoin_eq (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin q) (Fin p) R) :
    rjoin A B = (A.fromRows B).submatrix finSumFinEquiv.symm id := by
  ext i j
  induction i using Fin.addCases <;> simp

theorem grid_eq (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin n) (Fin r) R)
    (C : Matrix (Fin q) (Fin p) R) (D : Matrix (Fin q) (Fin r) R) :
    grid A B C D = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [grid]

theorem rjoin_vec [CommRing R] (A : Matrix (Fin n) (Fin p) R) (B : Matrix (Fin q) (Fin p) R)
    (x : Fin p → R) : rjoin A B *ᵥ x = Fin.append (A *ᵥ x) (B *ᵥ x) := by
  ext i
  induction i using Fin.addCases <;> simp [mulVec]

theorem cjoin_vec [CommRing R] (A : Matrix (Fin p) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (x : Fin (n+q) → R) : cjoin A B *ᵥ x = A *ᵥ (x ∘ Fin.castAdd q) + B *ᵥ (x ∘ Fin.natAdd n) := by
  ext i
  simp [mulVec,dotProduct,Fin.sum_univ_add]

theorem cjoin_pad (A : Mat ℚ p n) (B : Mat ℚ p q) (x : Fin n → ℚ) :
    cjoin A B *ᵥ pad q x = A *ᵥ x := by
  rw [cjoin_vec,show pad q x ∘ Fin.castAdd q = x from funext (Fin.append_left x 0),
    show pad q x ∘ Fin.natAdd n = 0 from funext (Fin.append_right x 0),mulVec_zero,add_zero]

theorem append_eq {x z : Fin n → R} {y w : Fin q → R} :
    Fin.append x y = Fin.append z w ↔ x = z ∧ y = w := by
  refine ⟨fun h ↦ ⟨?_,?_⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  · ext i
    simpa using congrFun h (Fin.castAdd q i)
  ext i
  simpa using congrFun h (Fin.natAdd n i)

theorem append_zero [Zero R] {x : Fin n → R} {y : Fin q → R} :
    Fin.append x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← append_eq]
  have h : Fin.append (0 : Fin n → R) (0 : Fin q → R) = 0 := by
    ext i
    induction i using Fin.addCases <;> simp
  rw [h]

theorem mapC (A : Mat ℤ p n) (B : Mat ℤ p q) : overQ (cjoin A B) = cjoin (overQ A) (overQ B) := by
  ext i j
  induction j using Fin.addCases <;> simp [overQ]

theorem mapR (A : Mat ℤ n p) (B : Mat ℤ q p) : overQ (rjoin A B) = rjoin (overQ A) (overQ B) := by
  ext i j
  induction i using Fin.addCases <;> simp [overQ]

namespace Code

variable {Ω : Type*} {E : Env Ω} {n q p r : Ω → ℕ}

theorem cols {A : ∀ u, Mat ℤ (p u) (n u)} {B : ∀ u, Mat ℤ (p u) (q u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ .mat (overQ (cjoin (A u) (B u)))) :=
  ha.representingSeparation_aux_appendColumnsZ hb

theorem rows {A : ∀ u, Mat ℤ (n u) (p u)} {B : ∀ u, Mat ℤ (q u) (p u)}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hb : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ .mat (overQ (rjoin (A u) (B u)))) := by
  refine (ha.appendArray hb).congr fun u ↦ congrArg (Value.vec _) ?_
  ext i
  induction i using Fin.addCases <;> simp [mapR]

theorem zeroMatrix (hp : SP E (fun u ↦ .idx (p u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (overQ (0 : Mat ℤ (p u) (n u)))) := by
  refine hp.vec fun _ l _ ↦ (hn.pull l).vector fun D _ _ ↦ ?_
  exact Run.literalInt D 0

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
