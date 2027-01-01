import GeneralDeltaIP.Paper2.BareissBasis

/-! # Signed-minor and bit bounds for both blocks -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss

open Matrix Finset

variable {p q n K : ℕ} {h : p ≤ q} {M : Grid p q} {T : Tableau p q}

def minorBound (p K : ℕ) := (p*K)^p
def space (p K : ℕ) := 2 * (minorBound p K)^2

theorem minorBound_le (p K : ℕ) : minorBound p K ≤ space p K := by
  unfold space
  nlinarith [Nat.le_self_pow (n := 2) (by decide) (minorBound p K)]

theorem height_le_minorBound (hp : 1 ≤ p) (K : ℕ) : K ≤ minorBound p K :=
  (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_pow hp)

theorem height_le_space (hp : 1 ≤ p) (K : ℕ) : K ≤ space p K :=
  (height_le_minorBound hp K).trans (minorBound_le _ _)

theorem Fits.det {V : Grid p p} (a : Fits V K) : V.det.natAbs ≤ minorBound p K := by
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin p), K^p := by
      refine sum_le_sum fun σ _ ↦ ?_
      rw [Units.smul_def,smul_eq_mul,Int.natAbs_mul,Int.units_natAbs,one_mul,Int.natAbs_prod]
      simpa using prod_le_prod (s := univ) (f := fun i ↦ (V (σ i) i).natAbs) (g := fun _ ↦ K)
        (fun i _ ↦ a _ _)
    _ = p.factorial * K^p := by simp [Fintype.card_perm]
    _ ≤ _ := by rw [minorBound,mul_pow]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow p)

/-- Entries of the adjugate times any data block are bordered minors. -/
theorem Fits.cramer {V : Grid p p} (a : Fits V K) {A : Grid p n} (b : Fits A K) :
    Fits (V.adjugate * A) (minorBound p K) := by
  intro i j
  change ((V.adjugate *ᵥ A.col j) i).natAbs ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  apply Fits.det
  intro x y
  rw [Matrix.updateCol_apply]
  split
  · exact b x j
  exact a x y

theorem fits_one (p : ℕ) (hk : 1 ≤ K) : Fits (1 : Grid p p) K := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp [hk]

theorem fits_basis (h : p ≤ q) (T : Tableau p q) (a : Fits M K) (hk : 1 ≤ K) :
    Fits (basis h M T) K := by
  intro i j
  rw [basis,Matrix.of_apply]
  split
  · exact a _ _
  exact fits_one p hk _ _

theorem Invariant.fits_d (e : Invariant h M T) (a : Fits M K) (hk : 1 ≤ K) :
    T.d.natAbs ≤ minorBound p K := by rw [e.det]; exact (fits_basis h T a hk).det

theorem Invariant.fits_U (e : Invariant h M T) (a : Fits M K) (hk : 1 ≤ K) :
    Fits T.U (minorBound p K) := by
  rw [e.adj,← Matrix.mul_one (basis h M T).adjugate]
  exact (fits_basis h T a hk).cramer (fits_one p hk)

theorem Invariant.fits_B (e : Invariant h M T) (a : Fits M K) (hk : 1 ≤ K) :
    Fits T.B (minorBound p K) := by
  rw [e.block,e.adj]
  exact (fits_basis h T a hk).cramer a

theorem size_pow (x t : ℕ) : (x^t).size ≤ 1 + t*x.size := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (size_mul _ _).trans (by omega)

theorem space_bits (p K : ℕ) :
    1 + (space p K).size ≤ 8 * (p * ((p+1)*K).size + 1) := by
  have hm := Nat.mul_le_mul_left p (Nat.size_le_size (Nat.mul_le_mul_right K (show p ≤ p+1 by omega)))
  have e := size_pow (p*K) p
  have s := size_pow (minorBound p K) 2
  have l := size_mul 2 (minorBound p K ^ 2)
  have d := size_le 2
  unfold space minorBound at *
  omega

theorem input_bits (M : Grid p q) (_hp : 1 ≤ p) (hq : 1 ≤ q) :
    let d := min p q
    let K := max (height M) 2
    8 * (d * ((d+1)*K).size + 1) ≤ 64 * (length M+1)^2 := by
  let d := min p q
  let K := max (height M) 2
  have hd : d ≤ length M :=
    (min_le_left _ _).trans ((Nat.le_mul_of_pos_right _ hq).trans (area_le_length M))
  have hk : K.size ≤ length M + 2 := by
    rcases max_choice (height M) 2 with h | h
    · exact (Nat.size_le_size (le_of_eq h)).trans ((height_size M).trans (by omega))
    · exact (Nat.size_le_size (le_of_eq h)).trans ((size_le 2).trans (by omega))
  have sum : ((d+1)*K).size ≤ 2*length M+3 :=
    (size_mul _ _).trans (by have := size_le (d+1); omega)
  have e := Nat.mul_le_mul hd sum
  change 8 * (d * ((d+1)*K).size + 1) ≤ _
  nlinarith

theorem bareiss_cost {α : Type} {r : Run α} (M : Grid p q) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : r.Within (1024*p*q*min p q) (space (min p q) (max (height M) 2))) :
    BareissCost M r := by
  have e := (Nat.add_le_add_left (Nat.size_le_size a.peak) 1).trans (space_bits _ _)
  exact ⟨a.valid,a.ops,Nat.mul_le_mul_right _ a.words,e,e.trans (input_bits M hp hq)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss
