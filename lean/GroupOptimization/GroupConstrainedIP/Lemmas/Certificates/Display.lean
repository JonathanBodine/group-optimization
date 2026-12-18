import GroupOptimization.RAM.Determinant
import Challenges.GroupConstrainedIP.Lemmas.LinearData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

def weight (A : Mat ℤ p n) := (Aᵀ * A).det
def active (A : Mat ℤ p n) (b : Vec ℤ p) (x : Vec ℚ n) : Mat ℤ p n :=
  Matrix.of fun i ↦ if (overQ A *ᵥ x) i = b i then A i else 0

theorem castVec (A : Mat ℤ p n) (v : Vec ℤ n) :
    intVec ℚ (A *ᵥ v) = overQ A *ᵥ intVec ℚ v :=
  funext ((Int.castRingHom ℚ).map_mulVec A v)

theorem castMM (A : Mat ℤ p m) (B : Mat ℤ m n) : overQ (A * B) = overQ A * overQ B := by
  ext
  simp [overQ,Matrix.mul_apply]

theorem castWeight (A : Mat ℤ p n) : (weight A : ℚ) = ((overQ A)ᵀ * overQ A).det := by
  change (Int.castRingHom ℚ) _ = _
  rw [weight,RingHom.map_det]
  exact congrArg Matrix.det (castMM Aᵀ A)

theorem weight_ne (h : ∀ d : Vec ℚ n, overQ A *ᵥ d = 0 → d = 0) : weight A ≠ 0 := by
  have g := Elimination.gram_regular (overQ A) (fun x y e ↦ sub_eq_zero.mp
    (h _ (by rw [mulVec_sub,e,sub_self]))) n le_rfl
  rw [Elimination.leading_full,← castWeight] at g
  exact Int.cast_ne_zero.mp g

theorem fullWeight (h : (overQ A).rank = n) : weight A ≠ 0 := by
  apply weight_ne
  have sum := (overQ A).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at sum
  change (overQ A).rank + _ = _ at sum
  have e : LinearMap.ker (overQ A).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  intro d hd
  exact (LinearMap.ker_eq_bot.mp e) (hd.trans (overQ A).mulVec_zero.symm)

def display (A : Mat ℤ p n) (b : Vec ℤ p) (x : Vec ℚ n) (k : ℕ) :=
  let d := (weight (active A b x) : ℚ)^2
  Value.pair (.rats fun i ↦ d*x i) (.rats fun _ : Fin n ↦ d*k)

/-- The active Gram determinant clears every denominator of a vertex.
Squaring gives a common positive denominator without a sign test. -/
theorem display_ok (h : Vertex A (intVec ℚ b) x) {k : ℕ} (hk : 0 < k) :
    ∃ z : Fractions n, display A b x k = .fractions z ∧ (k : ℚ) • z.val = x := by
  let R := active A b x
  let t : Vec ℤ p := fun i ↦ if (overQ A *ᵥ x) i = b i then b i else 0
  have nd : weight R ≠ 0 := by
    apply weight_ne
    intro d hd
    apply h.2 d
    intro i hi
    have hi' : (overQ A *ᵥ x) i = b i := hi
    have row : overQ R i = overQ A i := by
      have he : R i = A i := ite_eq_left hi'
      ext j
      change (R i j : ℚ) = A i j
      rw [he]
    change overQ A i ⬝ᵥ d = 0
    rw [← row]
    exact congrFun hd i
  have eq : overQ R *ᵥ x = intVec ℚ t := by
    ext i
    by_cases hi : (overQ A *ᵥ x) i = b i
    · rw [show intVec ℚ t i = b i by simp [intVec,t,hi],← hi]
      have he : R i = A i := ite_eq_left hi
      simp only [overQ,mulVec,Matrix.map_apply,he]
    have he : R i = 0 := ite_eq_right hi
    rw [show intVec ℚ t i = 0 by simp [intVec,t,hi]]
    simp [overQ,mulVec,he]
  let W := Rᵀ * R
  let v := W.adjugate *ᵥ (Rᵀ *ᵥ t)
  have ev : intVec ℚ v = (weight R : ℚ) • x := by
    unfold v
    rw [castVec,castVec,← eq,mulVec_mulVec,mulVec_mulVec]
    have mm : overQ W.adjugate * (overQ Rᵀ * overQ R) = (weight R : ℚ) • 1 := by
      rw [← castMM,← castMM]
      change overQ (W.adjugate * W) = _
      rw [adjugate_mul]
      ext i j
      simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,Matrix.smul_apply,smul_eq_mul,Int.cast_mul, W, weight, Matrix.one_apply]
      split <;> simp
    rw [Matrix.mul_assoc,mm,smul_mulVec,one_mulVec]
  let z : Fractions n := ⟨(weight R) • v,fun _ ↦ (weight R).natAbs ^2 * k,
    fun _ ↦ Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr nd) _) hk⟩
  have ez (i) : (z.num i : ℚ) = (weight R : ℚ)^2 * x i := by
    have hi : (v i : ℚ) = weight R * x i := congrFun ev i
    simp [z,hi,pow_two,mul_assoc]
  have ed (i) : (z.den i : ℚ) = (weight R : ℚ)^2 * k := by
    simp [z,sq_abs]
  refine ⟨z,?_,?_⟩
  · change Value.pair (.rats _) (.rats _) = .pair (.rats fun i ↦ (z.num i : ℚ))
      (.rats fun i ↦ (z.den i : ℚ))
    rw [funext ez,funext ed]
  ext i
  simp only [Pi.smul_apply,Fractions.val,smul_eq_mul,ez,ed]
  have : (weight R : ℚ) ≠ 0 := by exact_mod_cast nd
  field_simp

end GroupOptimization.GroupConstrainedIP.Certificates
