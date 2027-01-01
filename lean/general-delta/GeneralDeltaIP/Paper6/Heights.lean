import GeneralDeltaIP.Paper6.Residual
import GroupOptimization.LP.Determinant

/-! # Bit lengths for both homogeneous loops

The common denominator is multiplied once per peel by a maximal-minor
magnitude. Each numerator increase costs only an additive polynomial
number of bits, even in the inner loop. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP Circuits RationalTape

variable {m n Δ p b : ℕ} {A : Mat ℤ m n} {u v : Vec ℤ n}

def Fits (b : ℕ) (u : Vec ℤ n) := ∀ i, (u i).natAbs ≤ 2^b

def Size (p : ℕ) (A : Mat ℤ m n) := ∀ i j, (A i j).natAbs ≤ 2^p

def height (n p : ℕ) := (n+1+p)*n

def stepBits (n p : ℕ) := n+p+height n p+1

theorem height_mono {s : ℕ} (h : s ≤ n) : height s p ≤ height n p :=
  Nat.mul_le_mul (by omega) h

theorem image_fit (a : Size p A) (x : Fits b u) : Fits (n+p+b) (A *ᵥ u) := by
  intro i
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  simp only [Matrix.mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, ((2^p * 2^b : ℕ) : ℤ) := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [← Int.natCast_natAbs,Int.natAbs_mul]
      exact_mod_cast Nat.mul_le_mul (a i j) (x j)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add 2 (n+p),
        pow_add 2 n, mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right (2^p*2^b) Nat.lt_two_pow_self.le

theorem cofactor_fit {B : Mat ℤ n n} (h : Size p B) (i j : Fin n) :
    (B.adjugate i j).natAbs ≤ 2^(height n p) := by
  have e : B.adjugate i j = (B.updateRow j (Pi.single i 1)).det := by
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
    simp [mulVec_single]
  rw [e]
  apply (LP.det_power_bound (M := 2^p) _ ?_).trans
  · rw [height,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _
  intro k l
  by_cases hkj : k = j
  · subst k
    by_cases hli : l = i
    · subst l
      simp only [updateRow_self,Pi.single_eq_same,Int.natAbs_one]
      exact Nat.one_le_pow _ _ (by decide)
    simp [hli]
  simpa [hkj] using h k l

theorem axis_fit (a : (overQ A).rank = n) (u : Vec ℤ n) (h : A *ᵥ u ≠ 0)
    (ha : Size p A) : Fits (height n p) (axis a u h) := by
  have r (j : Fin n) : Fits (height n p) (dir a u j) := by
    intro i
    change (IP.Lattice.numerator (square a u) i j).natAbs ≤ _
    rw [IP.Lattice.numerator,Matrix.smul_apply,smul_eq_mul,Int.natAbs_mul,
      Int.natAbs_sign_of_ne_zero (nonsingular a u),one_mul]
    exact cofactor_fit (fun k l ↦ ha _ _) _ _
  rw [axis]
  split
  · exact r _
  intro i
  rw [Pi.neg_apply,Int.natAbs_neg]
  exact r _ _

theorem choose_fit (C : Covering A Δ) (u : Vec ℤ n) (ha : Size p A) :
    Fits (height n p) (chooseRay C u) := by
  rw [chooseRay]
  split
  · rename_i nz
    let B := C.block (index u nz)
    let y := pieceState B u (index_hit C u nz)
    have t : Size p B.matrix := fun i j ↦ ha _ _
    have q : Fits (height B.s p) (ray (rank_of_full B.full) y) := axis_fit _ _ _ t
    have hsn : B.s ≤ n := by simpa using Fintype.card_le_of_embedding B.C
    intro j
    change (Function.extend B.C (ray (rank_of_full B.full) y) 0 j).natAbs ≤ _
    by_cases hj : j ∈ Set.range B.C
    · obtain ⟨k,rfl⟩ := hj
      rw [B.C.injective.extend_apply]
      exact (q k).trans (Nat.pow_le_pow_right (by decide) (height_mono hsn))
    simp [Function.extend_apply' _ _ _ hj]
  intro i
  simp

theorem ratio_fit (ha : Size p A) (hx : Fits b u) (hy : Fits (height n p) v) :
    (ratio (A *ᵥ u) (A *ᵥ v)).1.natAbs ≤ 2^(n+p+b) ∧
    (ratio (A *ᵥ u) (A *ᵥ v)).2.natAbs ≤ 2^(n+p+height n p) := by
  rw [ratio]
  split
  · simp only [Int.natAbs_abs]
    exact ⟨image_fit ha hx _,image_fit ha hy _⟩
  exact ⟨Nat.zero_le _,Nat.one_le_pow _ _ (by decide)⟩

theorem shift_fit (ha : Size p A) (hx : Fits b u) (hy : Fits (height n p) v) :
    Fits (b+stepBits n p) (shift A u v) := by
  intro i
  obtain ⟨l,r⟩ := ratio_fit ha hx hy
  simp only [shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.mul_le_mul r (hx i)) (Nat.mul_le_mul l (hy i))).trans ?_
  rw [← pow_add,← pow_add,show n+p+b+height n p = n+p+height n p+b by omega,
    ← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold stepBits; omega)

theorem inner_fit (a : (overQ A).rank = n) (x : Active A) (ha : Size p A)
    (h : Fits b x.val) (k : ℕ) : Fits (b+k*stepBits n p) (inner a x k).val := by
  induction k with
  | zero => simpa [inner] using h
  | succ k ih =>
    rw [inner,turn,Nat.succ_mul,← add_assoc]
    split
    · exact fun i ↦ (ih i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
    exact shift_fit ha ih (axis_fit _ _ _ ha)

def State.fits (x : State n) (b : ℕ) := Fits b x.u ∧ x.d.natAbs ≤ 2^b

theorem residual_fit (C : Covering A Δ) (x : State n) (ha : Size p A)
    (h : x.fits b) (k : ℕ) : (residual C x k).fits (b+k*stepBits n p) := by
  induction k with
  | zero => simpa [residual] using h
  | succ k ih =>
    rw [residual,Nat.succ_mul,← add_assoc]
    have hv := choose_fit C (residual C x k).u ha
    refine ⟨shift_fit ha ih.1 hv,?_⟩
    simp only [next,coeff,Int.natAbs_mul]
    apply (Nat.mul_le_mul (ratio_fit ha ih.1 hv).2 ih.2).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold stepBits; omega)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
