import GroupOptimization.Minimization.Basis

/-!
# Rational size of each support reduction

An intermediate inverse is determined by an actual basis, and all intermediate
coefficients are obtained by applying that inverse to the accumulated input.
The final bound on the common denominator counts its incoming width just once.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine GroupOptimization.RationalTape
open scoped Matrix

variable {r c B D : ℕ} {A : Fin c → Fin r → ℚ} {g : Fin c → ℚ}

/-- Uniform bound for one entry of a maintained inverse. -/
def invLimit (r B : ℕ) := linearSize r (B + 3 + 3)

theorem Frame.inv_limit {b : Frame r c} {z} (h : b.Valid A z)
    (ha : ∀ j i, ratSize (A j i) ≤ B) (i j : Fin r) : ratSize (b.inv i j) ≤ invLimit r B := by
  apply size_inverse (by simp : Fintype.card (Fin r) ≤ r) (b.identity h)
  intro k l
  cases e : b.slot l with
  | none => rw [b.mat_none e]; split <;> simp
  | some j => rw [b.mat_some e]; exact (ha _ _).trans (Nat.le_add_right ..)

/-- Storage bound inside the scan, allowing the input weights to have their own width. -/
def scanLimit (r c B : ℕ) :=
  invLimit r B + (2 * (r * (invLimit r B + (2 * (c * (2*B + 2)) + 3))) + 3)

theorem Frame.scan_limit [NeZero r] (ha : ∀ j i, ratSize (A j i) ≤ B)
    (hg : ∀ j, 0 ≤ g j) (hs : ∀ j, ratSize (g j) ≤ B)
    (k : ℕ) (hk : k ≤ c) :
    let b := scan A g k
    (∀ i j, ratSize (b.inv i j) ≤ scanLimit r c B) ∧
      ∀ i, ratSize (b.coef i) ≤ scanLimit r c B := by
  let b := scan A g k
  let z := upto (fun j ↦ g j • A j) k
  have hv : b.Valid A z := (scan_valid A g hg k hk).1
  have hi := inv_limit hv ha
  have hz (i) : ratSize (z i) ≤ 2 * (c * (2*B + 2)) + 3 := by
    unfold z upto
    rw [Finset.sum_apply]
    apply size_sum _ (by simp)
    intro j
    split
    · exact (ratSize_mul _ _).trans (by have := ha j i; have := hs j; omega)
    · simp
  refine ⟨fun i j ↦ (hi i j).trans (Nat.le_add_right ..), fun i ↦ ?_⟩
  change ratSize (b.coef i) ≤ _
  rw [b.coefficients hv]
  exact (size_sum _ (by simp : Fintype.card (Fin r) ≤ r)
    (fun j ↦ (ratSize_mul _ _).trans (Nat.add_le_add (hi i j) (hz j)))).trans
      (Nat.le_add_left ..)

theorem growth_inv {Ω : Type*} {E : Env Ω} {r b : Ω → ℕ → ℕ}
    (hr : Growth E r) (hb : Growth E b) :
    Growth E (fun u B ↦ invLimit (r u B) (b u B)) :=
  growth_linear hr ((hb.add (.const 3)).add (.const 3))

theorem growth_scan {Ω : Type*} {E : Env Ω} {r c b : Ω → ℕ → ℕ}
    (hr : Growth E r) (hc : Growth E c) (hb : Growth E b) :
    Growth E (fun u B ↦ scanLimit (r u B) (c u B) (b u B)) := by
  have hz := ((Growth.const 2).mul (hc.mul (((Growth.const 2).mul hb).add (.const 2)))).add
    (.const 3)
  have hi := growth_inv hr hb
  exact hi.add (((Growth.const 2).mul (hr.mul (hi.add hz))).add (.const 3))

/-- Additional bits in the common denominator after one support reduction. -/
def scanExtra (r c B : ℕ) := (r*c*B + 1) + (r*r*invLimit r B + 1)

theorem growth_extra {Ω : Type*} {E : Env Ω} {r c b : Ω → ℕ → ℕ}
    (hr : Growth E r) (hc : Growth E c) (hb : Growth E b) :
    Growth E (fun u B ↦ scanExtra (r u B) (c u B) (b u B)) :=
  (((hr.mul hc).mul hb).add (.const 1)).add
    (((hr.mul hr).mul (growth_inv hr hb)).add (.const 1))

/-- The increment is independent of the coefficients and their incoming widths. -/
theorem Frame.denominator [NeZero r] (ha : ∀ j i, ratSize (A j i) ≤ B)
    (hg : ∀ j, 0 ≤ g j) (hd : 0 < D) (hc : ∀ j, Clears D (g j)) :
    ∃ d : ℕ, 0 < d ∧ d.size ≤ D.size + scanExtra r c B ∧
      ∀ i, Clears d ((scan A g c).coef i) := by
  let b := scan A g c
  let M : Matrix (Fin r) (Fin c) ℚ := fun i j ↦ A j i
  let x := fun p : Fin r × Fin c ↦ M p.1 p.2
  let y := fun p : Fin r × Fin r ↦ b.inv p.1 p.2
  have hv := (complete A g hg).1
  have he : M *ᵥ g = ∑ j, g j • A j := by
    ext i
    simp [Matrix.mulVec, dotProduct, M, mul_comm]
  have hm : (denominators x).size ≤ r*c*B + 1 :=
    denominator_size (by simp) fun p ↦ ha p.2 p.1
  have hi : (denominators y).size ≤ r*r*invLimit r B + 1 :=
    denominator_size (by simp) fun p ↦ inv_limit hv ha p.1 p.2
  refine ⟨D * denominators x * denominators y,
    Nat.mul_pos (Nat.mul_pos hd (denominator_pos x)) (denominator_pos y), ?_, fun i ↦ ?_⟩
  · have h₁ := Nat.size_mul_le D (denominators x)
    have h₂ := Nat.size_mul_le (D * denominators x) (denominators y)
    unfold scanExtra
    omega
  · change Clears _ (b.coef i)
    rw [b.coefficients hv, ← he]
    exact clear_mulVec (A := b.inv) (clear_mulVec (A := M) hc) i

end GroupOptimization.GroupSFM.Schrijver
