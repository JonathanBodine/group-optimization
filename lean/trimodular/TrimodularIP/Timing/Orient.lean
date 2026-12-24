import TrimodularIP.Reduction.Rank
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase

/-!
A deterministic pivot in the signed-adjugate construction of Proposition 2.3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine PrimeBasis
open scoped Classical

variable {n : ℕ} {p : ℤ} {B : Mat ℤ n n}

def residues (B : Mat ℤ n n) (p : ℤ) : Mat ℤ n n :=
  Matrix.of fun i j ↦ B.adjugate i j % p

theorem hasEntry (hp : p = 2 ∨ p = 3) (hd : |B.det| = p) :
    ∃ a i, residues B p a i ≠ 0 := by
  obtain ⟨a,i,hi⟩ := adjugate_row hp hd
  exact ⟨a,i,fun h ↦ hi (Int.dvd_of_emod_eq_zero h)⟩

def pivotRow {R : Mat ℤ n n} (h : ∃ a i, R a i ≠ 0) : Fin n := pick h

def pivotCol {R : Mat ℤ n n} (h : ∃ a i, R a i ≠ 0) : Fin n := pick (pick_spec h)

/-- With p = 2 or 3, inverse of a nonzero residue is a sign. -/
def orient (p t x : ℤ) := if t = 1 then x else if x = 0 then 0 else p-x

theorem orient_mod (hp : p = 2 ∨ p = 3) (t x : ℤ) :
    orient p t (x % p) = ((if t = 1 then 1 else -1) * x) % p := by
  unfold orient
  by_cases ht : t = 1
  · simp [ht]
  simp only [ht,ite_false,neg_one_mul]
  rcases hp with rfl|rfl <;> split <;> omega

def row (R : Mat ℤ n n) (p : ℤ) (a i : Fin n) : Vec ℤ n :=
  fun j ↦ orient p (R a i) (R a j)

def chosen {R : Mat ℤ n n} (p : ℤ) (h : ∃ a i, R a i ≠ 0) :=
  W p (row R p (pivotRow h) (pivotCol h)) (pivotCol h)

theorem row_spec (hp : p = 2 ∨ p = 3) (hd : |B.det| = p) {a i : Fin n}
    (hi : residues B p a i ≠ 0) :
    let r := row (residues B p) p a i
    r i = 1 ∧ (∀ j, 0 ≤ r j ∧ r j < p) ∧ ∀ x, p ∣ r ⬝ᵥ (B *ᵥ x) := by
  dsimp only
  let t := residues B p a i
  let s : ℤ := if t = 1 then 1 else -1
  have he (j) : row (residues B p) p a i j = (s * B.adjugate a j) % p :=
    orient_mod hp _ _
  have hp0 : 0 < p := by omega
  refine ⟨?_,?_,?_⟩
  · change orient p t t = 1
    have ht : t ≠ 0 := hi
    have h₁ : 0 ≤ t := Int.emod_nonneg _ hp0.ne'
    have h₂ : t < p := Int.emod_lt_of_pos _ hp0
    unfold orient
    split_ifs <;> omega
  · intro j
    rw [he]
    exact ⟨Int.emod_nonneg _ hp0.ne',Int.emod_lt_of_pos _ hp0⟩
  intro x
  have hm : row (residues B p) p a i ⬝ᵥ (B *ᵥ x) ≡
      s * (B.adjugate a ⬝ᵥ (B *ᵥ x)) [ZMOD p] := by
    simp only [dotProduct,mul_sum,← mul_assoc,he]
    exact Int.ModEq.sum fun j _ ↦ (Int.mod_modEq _ _).mul_right _
  exact hm.dvd_iff.mpr (dvd_mul_of_dvd_right (adjugate_kills hd a x) _)

end GroupOptimization.TrimodularIP.Short.Basis
