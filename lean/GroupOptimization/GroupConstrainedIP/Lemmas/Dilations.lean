import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity
import GroupOptimization.GroupConstrainedIP.TotalUnimodularity

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-- Section 14.1 and (14.1). For a vertex v and dilation t, r lists the tight rows R,
I selects a tight basis, and h is the least positive denominator of v. -/
structure Cone (p n k : ℕ) where
  A : Mat ℤ p n
  b : Vec ℤ p
  c : Fractions n
  v : Fractions n
  t : ℤ
  r : Fin k → Fin p
  I : Fin n → Fin p
  h : ℕ

namespace Cone

variable {p n k : ℕ} (X : Cone p n k)

/-- Section 14.1. The tight basis B consists of the rows indexed by I. -/
def B := X.A.submatrix X.I id

/-- Hypotheses before (14.1), with h the least denominator. -/
def Standing :=
  RankMinors X.A 3 ∧ 2 ≤ X.t ∧ X.B.det ≠ 0 ∧
  Vertex X.A (intVec ℚ X.b) X.v.val ∧
  (∀ y, overQ X.A *ᵥ y ≤ intVec ℚ X.b → X.c.val ⬝ᵥ X.v.val ≤ X.c.val ⬝ᵥ y) ∧
  Function.Injective X.r ∧
  (∀ i, i ∈ Set.range X.r ↔ (overQ X.A *ᵥ X.v.val) i = X.b i) ∧
  (∀ j, X.I j ∈ Set.range X.r) ∧ (¬∃ z, X.t • X.v.val = intVec ℚ z) ∧
  IsLeast {d : ℕ | 0 < d ∧ ∃ z, d • X.v.val = intVec ℚ z} X.h

/-- Section 14.1 and (14.1). Normalize the tight rows by B⁻¹ to obtain D. -/
def Represents (D : Mat ℤ k n) := overQ D = overQ (X.A.submatrix X.r id) * (overQ X.B)⁻¹

/-- Equation (14.1). Membership in the prescribed residue class uses the image lattice. -/
def Allowed (D : Mat ℤ k n) (z : Vec ℤ n) :=
  0 ≤ D *ᵥ z ∧ ∃ y, X.t • (X.b ∘ X.I) - z = X.B *ᵥ y

/-- Equation (14.1). The cost after subtracting the constant at tv. -/
def cost (z : Vec ℤ n) := -(X.c.val ⬝ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ z))

/-- Claim 14.A. Only circuits with nonzero class are used. -/
def ShortOptimum (D : Mat ℤ k n) (z : Vec ℤ n) :=
  X.Allowed D z ∧ (∀ y, X.Allowed D y → X.cost z ≤ X.cost y) ∧
  ∃ l ≤ X.h - 1, ∃ f : Fin l → Vec ℤ n, (∑ i, D *ᵥ f i) = D *ᵥ z ∧
    ∀ i, Circuit (Circuits.columns D) (D *ᵥ f i) ∧ ConformalTo (D *ᵥ f i) (D *ᵥ z) ∧
      ¬∃ y, f i = X.B *ᵥ y

/-- Claim 14.A. Supply the dilation, original data, vertex, tight rows and selected basis. -/
def input : Value :=
  .pair (.rat X.t) (.pair (.integerMatrix X.A) (.pair (.integerVector X.b)
    (.pair (.fractions X.c) (.pair (.fractions X.v)
      (.pair (.vec k fun i ↦ .idx (X.r i).val) (.vec n fun j ↦ .idx (X.I j).val))))))

end Cone

open CircuitRows

namespace Cone
variable {p n k : ℕ} {X : Cone p n k} {D : Mat ℤ k n}

theorem Standing.unit (h : X.Standing) : IsUnit (overQ X.B).det := by
  rw [det_cast, isUnit_iff_ne_zero]
  exact_mod_cast h.2.2.1

theorem Standing.basisValue (h : X.Standing) :
    overQ X.B *ᵥ X.v.val = intVec ℚ (X.b ∘ X.I) :=
  funext fun j ↦ (h.2.2.2.2.2.2.1 _).mp (h.2.2.2.2.2.2.2.1 j)

theorem Standing.minor (h : X.Standing) (J : Fin n → Fin p) :
    (X.A.submatrix J id).det.natAbs ≤ 3 := by
  refine h.1 n ?_ J id
  have hl := (overQ X.A).rank_submatrix_le X.I id
  change (overQ X.B).rank ≤ _ at hl
  rw [rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr h.unit), Fintype.card_fin] at hl
  exact hl.antisymm (by simpa using (overQ X.A).rank_le_card_width)

theorem integral_multiple {B : Mat ℤ n n} {x : Vec ℚ n} {b : Vec ℤ n}
    (hb : overQ B *ᵥ x = intVec ℚ b) :
    ∃ y, B.det.natAbs • x = intVec ℚ y := by
  have h : (B.det : ℚ) • x = intVec ℚ (B.adjugate *ᵥ b) := by
    rw [← product]
    have ha : overQ B.adjugate = (overQ B).adjugate :=
      (Int.castRingHom ℚ).map_adjugate B
    rw [ha, ← hb, mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,det_cast]
  by_cases hp : 0 ≤ B.det
  · exact ⟨_, by rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_natCast, Int.natCast_natAbs,
        abs_of_nonneg hp, h]⟩
  · refine ⟨-(B.adjugate *ᵥ b), ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_natCast, Int.natCast_natAbs,
      abs_of_nonpos (le_of_not_ge hp), Int.cast_neg, neg_smul, h]
    ext i
    simp [intVec]

theorem Standing.size (h : X.Standing) :
    2 ≤ X.h ∧ X.h ≤ X.B.det.natAbs ∧ X.B.det.natAbs ≤ 3 := by
  obtain ⟨hn,hl⟩ := h.2.2.2.2.2.2.2.2
  have hd := hl.2 (show X.B.det.natAbs ∈ _ from
    ⟨Int.natAbs_pos.mpr h.2.2.1, integral_multiple h.basisValue⟩)
  have hp : 0 < X.h := hl.1.1
  refine ⟨?_,hd,h.minor X.I⟩
  by_contra hs
  obtain ⟨z,hz⟩ := hl.1.2
  rw [show X.h = 1 by omega,one_smul] at hz
  apply hn
  refine ⟨X.t • z, ?_⟩
  rw [hz]
  ext i
  simp [intVec]

theorem Standing.rows (h : X.Standing) (hd : X.Represents D) :
    D * X.B = X.A.submatrix X.r id := by
  have he : overQ (D * X.B) = overQ (X.A.submatrix X.r id) := by
    rw [overQ, Matrix.map_mul]
    change overQ D * overQ X.B = _
    rw [hd,Matrix.mul_assoc,nonsing_inv_mul _ h.unit, Matrix.mul_one]
  ext i j
  exact_mod_cast (show ((D * X.B) i j : ℚ) = (X.A.submatrix X.r id i j : ℚ)
    from congrFun (congrFun he i) j)

theorem Standing.minor_eq (h : X.Standing) (hd : X.Represents D) (J : Fin n → Fin k) :
    (X.A.submatrix (X.r ∘ J) id).det = (D.submatrix J id).det * X.B.det := by
  change ((X.A.submatrix X.r id).submatrix J id).det = _
  rw [← h.rows hd, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id,det_mul]

theorem Standing.identityRows (h : X.Standing) (hd : X.Represents D) :
    ∃ r : Fin n → Fin k, D.submatrix r id = 1 := by
  choose r hr using h.2.2.2.2.2.2.2.1
  have he : X.r ∘ r = X.I := funext hr
  refine ⟨r, ?_⟩
  have hh : overQ (D.submatrix r id) = 1 := by
    change (overQ D).submatrix r id = _
    rw [hd, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id]
    change overQ (X.A.submatrix (X.r ∘ r) id) * (overQ X.B)⁻¹ = 1
    rw [he]
    exact mul_nonsing_inv _ h.unit
  ext i j
  have hh' := congrFun (congrFun hh i) j
  simp only [overQ, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply] at hh' ⊢
  split_ifs at * <;> exact_mod_cast hh'

theorem Standing.ternary (h : X.Standing) (hd : X.Represents D) (r : Fin n → Fin k) :
    |(D.submatrix r id).det| ≤ 1 := by
  have hm := h.minor (X.r ∘ r)
  rw [h.minor_eq hd, Int.natAbs_mul] at hm
  have h₂ := h.size
  rw [← Int.natCast_natAbs]
  by_contra hn
  have := Nat.mul_le_mul (show 2 ≤ (D.submatrix r id).det.natAbs by omega)
    (show 2 ≤ X.B.det.natAbs by omega)
  omega

theorem Standing.tightValue (_h : X.Standing) (hd : X.Represents D) (f : Vec ℤ n) (i : Fin k) :
    (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) (X.r i) = (D *ᵥ f) i := by
  change (overQ (X.A.submatrix X.r id) *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) i = _
  rw [mulVec_mulVec, ← hd, product]
  rfl

theorem Standing.bound (h : X.Standing) (hd : X.Represents D) (f : Vec ℤ n)
    (hc : Circuit (Circuits.columns D) (D *ᵥ f)) (i : Fin p) :
    |(overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) i| ≤ 3 / (X.h : ℚ) := by
  obtain ⟨r,j,a,ha,hr,he⟩ := unit_coordinate (h.identityRows hd) (h.ternary hd) hc
  let J := X.r ∘ r
  let x := (overQ X.B)⁻¹ *ᵥ intVec ℚ f
  have ht (b : Fin n) :
      (overQ (X.A.submatrix J id) *ᵥ x) b = if b = j then (a : ℚ) else 0 := by
    have hx := h.tightValue hd f (r b)
    change _ = ((D.submatrix r id *ᵥ f) b : ℚ) at hx
    rw [he, Pi.single_apply, apply_ite Int.cast, Int.cast_zero] at hx
    exact hx
  have hf := row_formula X.A J x i
  simp only [ht,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hf
  have ha' : |(a : ℚ)| = 1 := by exact_mod_cast ha
  have hb : (X.h : ℚ) ≤ |((X.A.submatrix J id).det : ℚ)| := by
    rw [← Int.cast_abs,show (X.A.submatrix J id).det = _ from h.minor_eq hd r,
      abs_mul,hr,one_mul,← Int.natCast_natAbs]
    exact_mod_cast h.size.2.1
  have hp : 0 < (X.h : ℚ) := by exact_mod_cast (show 0 < X.h by have := h.size; omega)
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
  rw [← abs_mul,hf,abs_mul,ha',mul_one,← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h.minor (Function.update J j i)


private theorem triple_integral {B : Mat ℤ n n} {x : Vec ℚ n} {b : Vec ℤ n}
    (hb : overQ B *ᵥ x = intVec ℚ b) (hB : B.det.natAbs = 3) :
    ∃ y, (3 : ℚ) • x = intVec ℚ y := by
  obtain ⟨y,hy⟩ := integral_multiple hb
  rw [hB, ← Nat.cast_smul_eq_nsmul ℚ] at hy
  exact ⟨y,by simpa using hy⟩

private theorem multiple_row (A : Mat ℤ p n) (x : Vec ℚ n) (i : Fin p) (d : ℚ)
    (h : ∃ y, d • x = intVec ℚ y) :
    ∃ a : ℤ, d * (overQ A *ᵥ x) i = a := by
  obtain ⟨y,hy⟩ := h
  refine ⟨(A *ᵥ y) i, ?_⟩
  change (d • (overQ A *ᵥ x)) i = _
  rw [← mulVec_smul, hy, product]
  rfl

/-- If the omitted row is integral on a nonintegral direction of order three,
all determinants obtained by exchanging it into the basis are multiples of
three. Hence its value at the vertex is also integral. -/
theorem Standing.integralRow (h : X.Standing) (hB : X.B.det.natAbs = 3)
    (f : Vec ℤ n) (hn : ¬∃ y, f = X.B *ᵥ y) (i : Fin p) (a : ℤ)
    (ha : (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) i = a) :
    ∃ b : ℤ, (overQ X.A *ᵥ X.v.val) i = b := by
  let w := (overQ X.B)⁻¹ *ᵥ intVec ℚ f
  have hw : overQ X.B *ᵥ w = intVec ℚ f := by
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ h.unit, one_mulVec]
  obtain ⟨v,hv⟩ := triple_integral hw hB
  have hw' (y : Vec ℤ n) (he : w = intVec ℚ y) : False := by
    apply hn
    refine ⟨y, ?_⟩
    rw [he, product] at hw
    ext j
    exact_mod_cast (show (f j : ℚ) = (X.B *ᵥ y) j from congrFun hw.symm j)
  have hv' (J : Fin n → Fin p) (y : Vec ℤ n)
      (he : overQ (X.A.submatrix J id) *ᵥ w = intVec ℚ y) :
      X.B.det ∣ (X.A.submatrix J id).det := by
    obtain ⟨z,hz⟩ := integral_multiple he
    have hm := h.minor J
    let d := (X.A.submatrix J id).det
    have hdet : d.natAbs = 0 ∨ d.natAbs = 3 := by
      change d.natAbs • w = _ at hz
      change d.natAbs ≤ 3 at hm
      by_contra! hne
      rcases (show d.natAbs = 1 ∨ d.natAbs = 2 by omega) with hd | hd
      · rw [hd,one_smul] at hz
        exact hw' z hz
      · rw [hd] at hz
        apply hw' (v-z)
        have hsub : intVec ℚ (v-z) = intVec ℚ v - intVec ℚ z := by ext j; simp [intVec]
        rw [hsub, ← hv, ← hz]
        ext j
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,two_smul,Pi.add_apply]
        ring
    have hd : d = 0 ∨ d = X.B.det ∨ d = -X.B.det := by omega
    change _ ∣ d
    rcases hd with he | he | he <;> rw [he] <;> simp
  have hdiv (j : Fin n) : X.B.det ∣ (X.A.submatrix (Function.update X.I j i) id).det := by
    apply hv' _ (Function.update f j a)
    ext k
    change (overQ X.A *ᵥ w) (Function.update X.I j i k) = ((Function.update f j a k : ℤ) : ℚ)
    by_cases hk : k = j
    · simpa only [hk,Function.update_self] using ha
    · rw [Function.update_of_ne hk,Function.update_of_ne hk]
      exact congrFun hw k
  choose q hq using hdiv
  refine ⟨∑ j, q j * X.b (X.I j), ?_⟩
  apply mul_left_cancel₀ (show (X.B.det : ℚ) ≠ 0 by exact_mod_cast h.2.2.1)
  rw [show X.B = X.A.submatrix X.I id from rfl, row_formula, ← show X.B = X.A.submatrix X.I id from rfl, h.basisValue, Int.cast_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hq j, Int.cast_mul, Int.cast_mul, mul_assoc]
  rfl

private theorem slack_lower (h : X.Standing) (i : Fin p) (hi : i ∉ Set.range X.r) :
    1 ≤ (X.h : ℚ) * ((X.b i : ℚ) - (overQ X.A *ᵥ X.v.val) i) := by
  have hl : (overQ X.A *ᵥ X.v.val) i < X.b i :=
    lt_of_le_of_ne (h.2.2.2.1.1 i) (mt (h.2.2.2.2.2.2.1 i).mpr hi)
  obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2.1.2
  obtain ⟨a,ha⟩ := multiple_row X.A X.v.val i X.h ⟨y, by rw [Nat.cast_smul_eq_nsmul, hy]⟩
  have hh : (0 : ℚ) < X.h := by exact_mod_cast (show 0 < X.h by have := h.size; omega)
  have hp := mul_pos hh (sub_pos.mpr hl)
  rw [mul_sub,ha] at hp ⊢
  exact_mod_cast (show 1 ≤ (X.h : ℤ) * X.b i - a from
    Int.add_one_le_iff.mpr (by exact_mod_cast hp))

private theorem short_step (h : X.Standing) (hd : X.Represents D) (hh : X.h = 3)
    (i : Fin p) (hi : i ∉ Set.range X.r) (f : Vec ℤ n)
    (hc : Circuit (Circuits.columns D) (D *ᵥ f)) (hn : ¬∃ y, f = X.B *ᵥ y) :
    -(2/3 : ℚ) - ((X.b i : ℚ) - (overQ X.A *ᵥ X.v.val) i - 1/3) ≤
      (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) i := by
  have hB : X.B.det.natAbs = 3 := by have := h.size; omega
  have hb := (abs_le.mp (h.bound hd f hc i)).1
  have hs := slack_lower h i hi
  rw [hh] at hb hs
  norm_num at hb hs
  rw [← mulVec_mulVec] at hb
  have hw : overQ X.B *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f) = intVec ℚ f := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h.unit, one_mulVec]
  obtain ⟨a,ha⟩ := multiple_row X.A _ i 3 (triple_integral hw hB)
  have h₁ : -3 ≤ a := by exact_mod_cast (show (-3 : ℚ) ≤ (a : ℚ) by linarith)
  by_cases he : a = -3
  · rw [he] at ha
    norm_num at ha
    rw [← mulVec_mulVec] at ha
    obtain ⟨b,hb'⟩ := h.integralRow hB f hn i (-1) (by norm_num only [Int.cast_neg,Int.cast_one]; linarith)
    rw [hb'] at hs ⊢
    have h₂ : b < X.b i := by exact_mod_cast (show (b : ℚ) < X.b i by linarith)
    have h₃ : (b : ℚ) + 1 ≤ X.b i := by exact_mod_cast (show b+1 ≤ X.b i by omega)
    linarith
  · have h₂ : (-2 : ℚ) ≤ a := by exact_mod_cast (show -2 ≤ a by omega)
    linarith

private theorem sum_coordinates (h : X.Standing) (hd : X.Represents D)
    {l : ℕ} (f : Fin l → Vec ℤ n) {z : Vec ℤ n}
    (hf : ∑ i, D *ᵥ f i = D *ᵥ z) : ∑ i, f i = z := by
  obtain ⟨r,hr⟩ := h.identityRows hd
  rw [← mulVec_sum] at hf
  have he : D.submatrix r id *ᵥ (∑ i, f i) = D.submatrix r id *ᵥ z :=
    funext fun i ↦ congrFun hf (r i)
  rwa [hr,one_mulVec,one_mulVec] at he

private theorem total_bound (h : X.Standing) (hd : X.Represents D)
    {z : Vec ℤ n} (hz : X.ShortOptimum D z) (i : Fin p) (hi : i ∉ Set.range X.r) :
    -1 < (X.t : ℚ) * ((X.b i : ℚ) - (overQ X.A *ᵥ X.v.val) i) +
      (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ z)) i := by
  obtain ⟨l,hl,f,hf,hc⟩ := hz.2.2
  let d := (X.b i : ℚ) - (overQ X.A *ᵥ X.v.val) i
  let a := fun j ↦ (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ (f j))) i
  have he : intVec ℚ z = ∑ j, intVec ℚ (f j) := by
    rw [← sum_coordinates h hd f hf]
    ext j
    simp [intVec,Finset.sum_apply]
  rw [he,mulVec_sum,mulVec_sum,Finset.sum_apply]
  change -1 < (X.t : ℚ) * d + ∑ j, a j
  have ht : (2 : ℚ) ≤ X.t := by exact_mod_cast h.2.1
  have hs := slack_lower h i hi
  change 1 ≤ (X.h : ℚ) * d at hs
  have lower (b : ℚ) (hb : ∀ j, b ≤ a j) : (l : ℚ) * b ≤ ∑ j, a j := by
    simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hb j)
  have hsize := h.size
  rcases (show X.h = 2 ∨ X.h = 3 by omega) with hh | hh
  · have hm := lower (-(3 / 2)) (by
      intro j
      have hh' := (abs_le.mp (h.bound hd (f j) (hc j).1 i)).1
      rw [hh] at hh'
      exact_mod_cast hh')
    have hl' : (l : ℚ) ≤ 1 := by exact_mod_cast (show l ≤ 1 by omega)
    rw [hh] at hs
    norm_num at hs
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ d by linarith)]
  · have hm := lower (-(2/3) - (d - 1/3)) (fun j ↦
      short_step h hd hh i hi (f j) (hc j).1 (hc j).2.2)
    have hl' : (l : ℚ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
    rw [hh] at hs
    norm_num at hs
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ d by linarith),
      mul_le_mul_of_nonneg_right hl' (show 0 ≤ d by linarith)]

theorem Standing.decode (h : X.Standing) (hd : X.Represents D)
    {z : Vec ℤ n} (hz : X.ShortOptimum D z) :
    ∃ x, intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z ∧ X.A *ᵥ x ≤ X.t • X.b := by
  obtain ⟨x,hx⟩ := hz.1.2
  have he : intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z := by
    apply Matrix.mulVec_injective_of_det_ne_zero h.unit.ne_zero
    rw [product,← hx,mulVec_sub,mulVec_smul,h.basisValue,mulVec_mulVec,
      mul_nonsing_inv _ h.unit,one_mulVec]
    ext i
    simp [intVec]
  refine ⟨x,he, fun i ↦ ?_⟩
  have ha := congrArg (fun y ↦ overQ X.A *ᵥ y) he
  rw [product, mulVec_sub, mulVec_smul] at ha
  have eq : ((X.A *ᵥ x) i : ℚ) = X.t * (overQ X.A *ᵥ X.v.val) i -
      (overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ z)) i := by
    have ha' := congrFun ha i
    simp only [intVec, Pi.sub_apply, Pi.smul_apply] at ha'
    simpa only [zsmul_eq_mul] using ha'
  change (X.A *ᵥ x) i ≤ X.t * X.b i
  by_cases hi : i ∈ Set.range X.r
  · rw [(h.2.2.2.2.2.2.1 i).mp hi] at eq
    obtain ⟨j,rfl⟩ := hi
    rw [h.tightValue hd z j] at eq
    have hn : 0 ≤ (D *ᵥ z) j := hz.1.1 j
    exact_mod_cast (show ((X.A *ᵥ x) (X.r j) : ℚ) ≤ (X.t : ℚ) * X.b (X.r j)
      by linarith [show (0 : ℚ) ≤ (D *ᵥ z) j by exact_mod_cast hn])
  · have ht := total_bound h hd hz i hi
    have hl : (X.A *ᵥ x) i < X.t * X.b i + 1 := by
      exact_mod_cast (show ((X.A *ᵥ x) i : ℚ) < (X.t : ℚ) * X.b i + 1 by linarith)
    omega

end Cone

/-! ## Claim 14.A

Let S select the identity rows of D. In slack coordinates y the equations
are (1 − DS)y = 0 and the original variables are z = Sy. The quotient map
from Lemma 11.1 therefore acts on Sy. Its table size supplies both the box
radius and the multiplier for breaking ties by total slack.
-/

section
open Certificates
open Circuits (realMat columns)

variable {p n k : ℕ} {X : Cone p n k} {D : Mat ℤ k n}

/-- The least denominator is the determinant magnitude. The only possible
strict inequality would give integral multiples of orders two and three. -/
private theorem numberOfCircuits_aux_order (h : X.Standing) : X.B.det.natAbs = X.h := by
  have hs := h.size
  by_contra ne
  have he : X.B.det.natAbs = X.h + 1 := by omega
  obtain ⟨x,hx⟩ := Cone.integral_multiple h.basisValue
  obtain ⟨y,hy⟩ := h.2.2.2.2.2.2.2.2.2.1.2
  have hz : X.v.val = intVec ℚ (x-y) := by
    have hs : intVec ℚ (x-y) = intVec ℚ x - intVec ℚ y := by ext; simp [intVec]
    rw [hs,← hx,← hy,he,add_smul,one_smul,add_sub_cancel_left]
  apply h.2.2.2.2.2.2.2.2.1
  exact ⟨X.t • (x-y),by rw [hz]; ext; simp [intVec]⟩

/-- Read off the selected identity rows without changing the order of the slacks. -/
private def numberOfCircuits_aux_read (X : Cone p n k) : Mat ℤ n k :=
  Matrix.of fun j i ↦ if X.I j = X.r i then 1 else 0

local notation "readRows" => numberOfCircuits_aux_read

private theorem numberOfCircuits_aux_rows (h : X.Standing) (hd : X.Represents D) :
    ∃ s : Fin n → Fin k, D.submatrix s id = 1 ∧
      ∀ j i, readRows X j i = if s j = i then 1 else 0 := by
  choose s hs using h.2.2.2.2.2.2.2.1
  have e : X.r ∘ s = X.I := funext hs
  refine ⟨s,?_,fun j i ↦ ?_⟩
  · have eq : overQ (D.submatrix s id) = 1 := by
      change (overQ D).submatrix s id = _
      rw [hd,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_id_id]
      change overQ (X.A.submatrix (X.r ∘ s) id) * (overQ X.B)⁻¹ = 1
      rw [e]
      exact mul_nonsing_inv _ h.unit
    ext i j
    have ht := congrFun (congrFun eq i) j
    simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,Matrix.one_apply] at ht ⊢
    split_ifs at * <;> exact_mod_cast ht
  · simp only [numberOfCircuits_aux_read,of_apply,← hs,h.2.2.2.2.2.1.eq_iff]

private theorem numberOfCircuits_aux_left (h : X.Standing) (hd : X.Represents D) :
    readRows X * D = 1 := by
  obtain ⟨s,hs,hr⟩ := numberOfCircuits_aux_rows h hd
  ext i j
  simp [Matrix.mul_apply,hr]
  exact congrFun (congrFun hs i) j

/-- The equations of Corollary 10.4 with the redundant zero rows retained. -/
private def numberOfCircuits_aux_equations (X : Cone p n k) (D : Mat ℤ k n) :=
  (1 : Mat ℤ k k) - D * readRows X

local notation "slackEq" => numberOfCircuits_aux_equations

private theorem numberOfCircuits_aux_tu (h : X.Standing) (hd : X.Represents D) :
    TotallyUnimodular (slackEq X D) := by
  obtain ⟨s,hs,hr⟩ := numberOfCircuits_aux_rows h hd
  have row (i j) : D (s i) j = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun hs i) j
  have inj : Function.Injective s := by
    intro i j e
    by_contra ne
    have := row i i
    rw [e,row,ite_eq_right (Ne.symm ne),ite_eq_left rfl] at this
    contradiction
  have ht : TotallyUnimodular (-D) := by
    intro m f g _ hg
    obtain ⟨J,he⟩ := Affine.complete_minor hs f g hg
    change (-(D.submatrix f g)).det ∈ _
    rw [Affine.sign_iff_abs_le,det_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,← he]
    exact h.ternary hd J
  intro m f g _ _
  by_cases hb : ∃ i j, f i = s j
  · obtain ⟨i,j,he⟩ := hb
    rw [det_eq_zero_of_row_eq_zero i]
    · exact ⟨0,rfl⟩
    · intro a
      simp only [numberOfCircuits_aux_equations,submatrix_apply,he,Matrix.sub_apply,
        Matrix.mul_apply,row,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        ite_true,hr,Matrix.one_apply,sub_self]
  have cols (a : Fin k) : ∃ b : Fin n ⊕ Fin k, ∀ i,
      slackEq X D (f i) a = ((-D).fromCols (1 : Mat ℤ k k)) (f i) b := by
    by_cases ha : a ∈ Set.range s
    · obtain ⟨j,rfl⟩ := ha
      refine ⟨.inl j,fun i ↦ ?_⟩
      have ne : f i ≠ s j := fun e ↦ hb ⟨i,j,e⟩
      simp [numberOfCircuits_aux_equations,Matrix.mul_apply,hr,inj.eq_iff,mul_ite,ne]
    · refine ⟨.inr a,fun i ↦ ?_⟩
      have ne (j) : s j ≠ a := fun e ↦ ha ⟨j,e⟩
      simp [numberOfCircuits_aux_equations,Matrix.mul_apply,hr,ne]
  choose b he using cols
  have eq : (slackEq X D).submatrix f g =
      ((-D).fromCols (1 : Mat ℤ k k)).submatrix f (b ∘ g) :=
    Matrix.ext fun i j ↦ he (g j) i
  rw [eq]
  exact (isTotallyUnimodular_iff _).mp ht.fromCols_one _ _ _

private theorem numberOfCircuits_aux_kernel (h : X.Standing) (hd : X.Represents D) :
    kernel (slackEq X D) = columns D := by
  have left : realMat (readRows X) * realMat D = 1 := by
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (numberOfCircuits_aux_left h hd)
    rw [map_one] at e
    rw [← e]
    ext i j
    simp [realMat,Matrix.mul_apply]
  have eq : realMat (slackEq X D) = 1 - realMat D * realMat (readRows X) := by
    ext i j
    simp [realMat,numberOfCircuits_aux_equations,Matrix.one_apply,Matrix.mul_apply]
  ext y
  change realMat (slackEq X D) *ᵥ y = 0 ↔ ∃ x, realMat D *ᵥ x = y
  rw [eq,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero]
  constructor
  · exact fun he ↦ ⟨_,he.symm⟩
  rintro ⟨x,rfl⟩
  rw [mulVec_mulVec x (realMat (readRows X)),left,one_mulVec]

open Filter Topology in
private theorem numberOfCircuits_aux_nonneg (h : X.Standing) (hd : X.Represents D)
    (z : Vec ℤ n) (hz : 0 ≤ D *ᵥ z) : 0 ≤ X.cost z := by
  let d := (overQ X.B)⁻¹ *ᵥ intVec ℚ z
  have near : ∀ᶠ t : ℚ in 𝓝[>] 0, overQ X.A *ᵥ (X.v.val - t • d) ≤ intVec ℚ X.b := by
    simp only [mulVec_sub,mulVec_smul,Pi.le_def,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    apply eventually_all.mpr
    intro i
    rcases (h.2.2.2.1.1 i).eq_or_lt with he|he
    · obtain ⟨j,rfl⟩ := (h.2.2.2.2.2.2.1 i).mpr he
      have hp : 0 ≤ (overQ X.A *ᵥ d) (X.r j) := by
        unfold d
        rw [h.tightValue hd]
        exact_mod_cast (show 0 ≤ (D *ᵥ z) j from hz j)
      have pos : ∀ᶠ t : ℚ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      exact pos.mono fun _ ht ↦
        (sub_le_self _ (mul_nonneg (le_of_lt ht) hp)).trans_eq he
    have hc : Continuous (fun t : ℚ ↦ (overQ X.A *ᵥ X.v.val) i - t * (overQ X.A *ᵥ d) i) :=
      by fun_prop
    exact ((hc.continuousAt.eventually (gt_mem_nhds (by simpa using he))).mono
      fun _ ht ↦ le_of_lt ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (near.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℚ)))).exists
  have ho := h.2.2.2.2.1 _ ht
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,le_sub_self_iff] at ho
  exact neg_nonneg.mpr (nonpos_of_mul_nonpos_right ho (show 0 < t from ht'))

private abbrev numberOfCircuits_aux_unit (n : ℕ) : Labelling.{0} n :=
  ⟨1,Unit,inferInstance,
    ⟨fun _ ↦ (),fun _ ↦ 0,fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Subsingleton.elim _ _⟩,
    0,()⟩

local notation "trivialLabels" => numberOfCircuits_aux_unit

variable {H : Labelling.{0} n}

private theorem numberOfCircuits_aux_card (h : X.Standing)
    (hq : QuotientLabelling (trivialLabels n) X.B H) : H.m = X.h := by
  have e : Set.range (evaluate (trivialLabels n).γ) = {()} := by
    ext i
    exact iff_of_true ⟨0,Subsingleton.elim _ _⟩ (Subsingleton.elim _ _)
  rw [hq.1,e,Set.ncard_singleton,mul_one,numberOfCircuits_aux_order h]

private theorem numberOfCircuits_aux_zero (hq : QuotientLabelling (trivialLabels n) X.B H)
    (z : Vec ℤ n) : evaluate H.γ z = 0 ↔ ∃ x, z = X.B *ᵥ x := by
  rw [hq.2.2.1]
  exact ⟨fun ⟨x,e,_⟩ ↦ ⟨x,e.symm⟩,fun ⟨x,e⟩ ↦ ⟨x,e.symm,Subsingleton.elim _ _⟩⟩

private def numberOfCircuits_aux_primary (X : Cone p n k) : Vec ℤ k :=
  -((clearVec X.c ᵥ* Lattice.numerator X.B) ᵥ* readRows X)

local notation "primaryCost" => numberOfCircuits_aux_primary

private theorem numberOfCircuits_aux_cost (h : X.Standing) (y : Vec ℤ k) :
    ((primaryCost X ⬝ᵥ y : ℤ) : ℚ) =
      ((factor X.c : ℚ) * X.h) * X.cost (readRows X *ᵥ y) := by
  have num : overQ (Lattice.numerator X.B) = (X.h : ℚ) • (overQ X.B)⁻¹ := by
    rw [← numberOfCircuits_aux_order h]
    exact (Lattice.Inverse.ofDet h.2.2.1).num_cast
  have cast (u v : Vec ℤ n) : ((u ⬝ᵥ v : ℤ) : ℚ) = intVec ℚ u ⬝ᵥ intVec ℚ v :=
    (Int.castRingHom ℚ).map_dotProduct _ _
  rw [numberOfCircuits_aux_primary,neg_dotProduct,← dotProduct_mulVec,← dotProduct_mulVec,
    Int.cast_neg,cast,castVec,cleared,num,smul_mulVec,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Cone.cost]
  ring

private theorem numberOfCircuits_aux_recover (y : Vec ℤ k) :
    slackEq X D *ᵥ y = 0 ↔ D *ᵥ (readRows X *ᵥ y) = y := by
  rw [numberOfCircuits_aux_equations,sub_mulVec,one_mulVec,← mulVec_mulVec,sub_eq_zero,eq_comm]

private theorem numberOfCircuits_aux_base (h : X.Standing) (hd : X.Represents D)
    {y : Vec ℤ k} (he : slackEq X D *ᵥ y = 0) (hn : 0 ≤ y) :
    0 ≤ primaryCost X ⬝ᵥ y := by
  have hp := numberOfCircuits_aux_nonneg h hd (readRows X *ᵥ y)
    (by rwa [(numberOfCircuits_aux_recover _).mp he])
  have hu : (0 : ℚ) ≤ ((primaryCost X ⬝ᵥ y : ℤ) : ℚ) := by
    rw [numberOfCircuits_aux_cost h]
    exact mul_nonneg (mul_nonneg (posQ _).le (Nat.cast_nonneg _)) hp
  exact_mod_cast hu

private abbrev numberOfCircuits_aux_labels (X : Cone p n k) (H : Labelling.{0} n) :
    Labelling.{0} k :=
  ⟨H.m,H.G,H.add,H.e,fun i ↦ evaluate H.γ ((readRows X).col i),
    evaluate H.γ (X.t • (X.b ∘ X.I))⟩

local notation "slackLabels" => numberOfCircuits_aux_labels

private theorem numberOfCircuits_aux_pull (X : Cone p n k) (H : Labelling.{0} n)
    (y : Vec ℤ k) : evaluate (slackLabels X H).γ y = evaluate H.γ (readRows X *ᵥ y) := by
  change evaluate (fun i ↦ evaluate H.γ ((readRows X).col i)) y = _
  simp only [evaluate,mulVec,dotProduct,col_apply,
    Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private abbrev numberOfCircuits_aux_trial (X : Cone p n k) (D : Mat ℤ k n) (H : Labelling.{0} n)
    (upper : Vec (Option ℤ) k) (w : Vec ℤ k) : Center.Data :=
  ⟨k,k,slackLabels X H,⟨slackEq X D,0,fun _ ↦ some 0,upper⟩,whole w⟩

local notation "trial" => numberOfCircuits_aux_trial

private theorem numberOfCircuits_aux_eval (w y : Vec ℤ k) :
    evaluate (whole w).val y = ((w ⬝ᵥ y : ℤ) : ℚ) := by
  rw [whole_val,evaluate_eq_dot]
  exact ((Int.castRingHom ℚ).map_dotProduct w y).symm

private theorem numberOfCircuits_aux_contains {u : Vec (Option ℤ) k} {w y : Vec ℤ k} :
    (trial X D H u w).problem.Contains y ↔
      slackEq X D *ᵥ y = 0 ∧ 0 ≤ y ∧ ∀ i b, u i = some b → y i ≤ b := by
  change (slackEq X D *ᵥ y = (0 : Vec ℤ k) ∧ Within (fun _ ↦ some 0) u y) ↔ _
  simp only [Within,Pi.le_def,Pi.zero_apply,Option.some.injEq,forall_eq']

private theorem numberOfCircuits_aux_feasible (hq : QuotientLabelling (trivialLabels n) X.B H)
    {u : Vec (Option ℤ) k} {w y : Vec ℤ k} :
    (trial X D H u w).problem.Feasible y ↔
      D *ᵥ (readRows X *ᵥ y) = y ∧ X.Allowed D (readRows X *ᵥ y) ∧
        ∀ i b, u i = some b → y i ≤ b := by
  have label : evaluate (slackLabels X H).γ y = (slackLabels X H).r ↔
      ∃ x, X.t • (X.b ∘ X.I) - readRows X *ᵥ y = X.B *ᵥ x := by
    rw [numberOfCircuits_aux_pull,← numberOfCircuits_aux_zero hq]
    change labelHom H.γ _ = labelHom H.γ _ ↔ labelHom H.γ _ = 0
    rw [map_sub,sub_eq_zero,eq_comm]
  change ((trial X D H u w).problem.Contains y ∧
    evaluate (slackLabels X H).γ y = (slackLabels X H).r) ↔ _
  rw [numberOfCircuits_aux_contains,numberOfCircuits_aux_recover]
  rw [label,Cone.Allowed]
  exact ⟨fun ⟨⟨e,hn,hu⟩,hg⟩ ↦ ⟨e,⟨by rwa [e],hg⟩,hu⟩,
    fun ⟨e,⟨hn,hg⟩,hu⟩ ↦ ⟨⟨e,by rwa [e] at hn,hu⟩,hg⟩⟩

private def numberOfCircuits_aux_weight (k m : ℕ) : ℤ := (k : ℤ) * ↑(m-1) + 1

private def numberOfCircuits_aux_price (X : Cone p n k) (m : ℕ) : Vec ℤ k :=
  numberOfCircuits_aux_weight k m • primaryCost X + 1

private abbrev numberOfCircuits_aux_box (X : Cone p n k) (D : Mat ℤ k n) (H : Labelling.{0} n) :=
  trial X D H (fun _ ↦ some ↑(H.m-1)) (numberOfCircuits_aux_price X H.m)

local notation "boxTask" => numberOfCircuits_aux_box

private theorem numberOfCircuits_aux_boxed (hq : QuotientLabelling (trivialLabels n) X.B H)
    {y : Vec ℤ k} :
    (boxTask X D H).problem.Feasible y ↔
      D *ᵥ (readRows X *ᵥ y) = y ∧ X.Allowed D (readRows X *ᵥ y) ∧
        ∀ i, y i ≤ ↑(H.m-1) := by
  unfold numberOfCircuits_aux_box
  rw [numberOfCircuits_aux_feasible hq]
  simp only [Option.some.injEq,forall_eq']

/-- Lemma 2.3 puts a primary optimum in the smaller box, before tie breaking. -/
private theorem numberOfCircuits_aux_competitor (h : X.Standing) (hd : X.Represents D)
    (hq : QuotientLabelling (trivialLabels n) X.B H) {z : Vec ℤ n} (hz : X.Allowed D z) :
    ∃ x, (boxTask X D H).problem.Feasible x ∧ primaryCost X ⬝ᵥ x ≤ primaryCost X ⬝ᵥ (D *ᵥ z) := by
  let P : Instance k k H.G := (trial X D H (fun _ ↦ none) (primaryCost X)).problem
  have he : readRows X *ᵥ (D *ᵥ z) = z := by
    rw [mulVec_mulVec,numberOfCircuits_aux_left h hd,one_mulVec]
  have hf : P.Feasible (D *ᵥ z) := by
    unfold P
    rw [numberOfCircuits_aux_feasible hq,he]
    exact ⟨rfl,hz,by simp⟩
  have hx : P.Contains 0 := numberOfCircuits_aux_contains.mpr
    ⟨mulVec_zero _,le_rfl,by simp⟩
  have hm (y) (hy : P.Contains y) : evaluate P.c 0 ≤ evaluate P.c y := by
    obtain ⟨e,hn,_⟩ := numberOfCircuits_aux_contains.mp hy
    change evaluate (whole (primaryCost X)).val _ ≤ evaluate (whole (primaryCost X)).val _
    rw [numberOfCircuits_aux_eval,numberOfCircuits_aux_eval,Int.cast_le,dotProduct_zero]
    exact numberOfCircuits_aux_base h hd e hn
  obtain ⟨x,⟨hx,ho⟩,hb,_⟩ := proximityInTUSystem H.G k k P 0
    (numberOfCircuits_aux_tu h hd) hx hm ⟨_,hf⟩
  have hc : Fintype.card H.G = H.m := (Fintype.card_congr H.e).symm.trans (Fintype.card_fin _)
  rw [hc] at hb
  obtain ⟨e,ha,_⟩ := (numberOfCircuits_aux_feasible hq).mp hx
  refine ⟨x,(numberOfCircuits_aux_boxed hq).mpr ⟨e,ha,fun i ↦ ?_⟩,?_⟩
  · have b := hb i
    rw [Pi.zero_apply,sub_zero] at b
    omega
  have le := ho _ hf
  change evaluate (whole (primaryCost X)).val _ ≤ evaluate (whole (primaryCost X)).val _ at le
  rwa [numberOfCircuits_aux_eval,numberOfCircuits_aux_eval,Int.cast_le] at le

private theorem numberOfCircuits_aux_price_eq (X : Cone p n k) (m : ℕ) (y : Vec ℤ k) :
    numberOfCircuits_aux_price X m ⬝ᵥ y =
      numberOfCircuits_aux_weight k m * (primaryCost X ⬝ᵥ y) + ∑ i, y i := by
  rw [numberOfCircuits_aux_price,add_dotProduct,smul_dotProduct]
  simp [dotProduct]

/-- The multiplier separates consecutive primary costs. Among ties a strict
coordinatewise decrease is impossible. -/
private theorem numberOfCircuits_aux_compare (hq : QuotientLabelling (trivialLabels n) X.B H)
    {y : Vec ℤ k} (ho : (boxTask X D H).problem.Correct (.optimal y))
    {x : Vec ℤ k} (hx : (boxTask X D H).problem.Feasible x) :
    primaryCost X ⬝ᵥ y ≤ primaryCost X ⬝ᵥ x ∧
      (primaryCost X ⬝ᵥ x ≤ primaryCost X ⬝ᵥ y → x ≤ y → x = y) := by
  have le := ho.2 x hx
  change evaluate (whole (numberOfCircuits_aux_price X H.m)).val y ≤
    evaluate (whole (numberOfCircuits_aux_price X H.m)).val x at le
  rw [numberOfCircuits_aux_eval,numberOfCircuits_aux_eval,Int.cast_le,
    numberOfCircuits_aux_price_eq,numberOfCircuits_aux_price_eq] at le
  have pos : 0 ≤ numberOfCircuits_aux_weight k H.m := by
    unfold numberOfCircuits_aux_weight
    positivity
  constructor
  · obtain ⟨e,hy,_⟩ := (numberOfCircuits_aux_boxed hq).mp ho.1
    have nonneg : 0 ≤ y := e ▸ hy.1
    have bound := ((numberOfCircuits_aux_boxed hq).mp hx).2.2
    have small : (∑ i, x i) < numberOfCircuits_aux_weight k H.m := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ bound i) ?_
      simp [numberOfCircuits_aux_weight]
    by_contra! lt
    have hi := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt lt) pos
    rw [mul_add,mul_one] at hi
    linarith [show 0 ≤ ∑ i, y i from Finset.sum_nonneg fun i _ ↦ nonneg i]
  · intro hle hxy
    by_contra ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hxy j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hxy i) hi⟩
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle pos) lt).not_ge le

private theorem numberOfCircuits_aux_minimal (h : X.Standing) (hd : X.Represents D)
    (hq : QuotientLabelling (trivialLabels n) X.B H) {y : Vec ℤ k}
    (ho : (boxTask X D H).problem.Correct (.optimal y))
    {x : Vec ℤ k} (he : slackEq X D *ᵥ x = 0) (hn : 0 ≤ x) (hle : x ≤ y)
    (hg : labelHom (slackLabels X H).γ x = labelHom (slackLabels X H).γ y) : x = y := by
  obtain ⟨ey,_,hu⟩ := numberOfCircuits_aux_contains.mp ho.1.1
  have hx : (boxTask X D H).problem.Feasible x :=
    ⟨numberOfCircuits_aux_contains.mpr ⟨he,hn,fun i b hb ↦ (hle i).trans (hu i b hb)⟩,
      hg.trans ho.1.2⟩
  apply (numberOfCircuits_aux_compare hq ho hx).2 _ hle
  have hab := numberOfCircuits_aux_base h hd (y := y-x)
    (by rw [mulVec_sub,ey,he,sub_self]) (sub_nonneg.mpr hle)
  rwa [dotProduct_sub,sub_nonneg] at hab

/-- Expand integer multiplicities before applying the group bound. -/
private theorem numberOfCircuits_aux_expand (h : X.Standing) (hd : X.Represents D)
    {y : Vec ℤ k} (he : slackEq X D *ᵥ y = 0) (hn : 0 ≤ y) :
    ∃ (l : ℕ) (f : Fin l → Vec ℤ k), (∑ i, f i) = y ∧
      ∀ i, Circuit (columns D) (f i) ∧ ConformalTo (f i) y ∧
        0 ≤ f i ∧ slackEq X D *ᵥ f i = 0 := by
  have eq := numberOfCircuits_aux_kernel h hd
  have hy : intVec ℝ y ∈ columns D := by
    rw [← eq]
    change realMat (slackEq X D) *ᵥ intVec ℝ y = 0
    exact funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec _ y j).symm.trans (by rw [he]; simp)
  obtain ⟨l,_,f,a,⟨hf,hs⟩,_⟩ :=
    ((conformalDecomposition k (columns D) ⟨n,D,rfl⟩).2 k (slackEq X D)
      (numberOfCircuits_aux_tu h hd) eq.symm).2 y hy
  let J := (i : Fin l) × Fin (a i)
  let e := (Fintype.equivFin J).symm
  refine ⟨_,fun i ↦ f (e i).1,?_,fun i ↦ ?_⟩
  · rw [e.sum_comp (fun j : J ↦ f j.1),Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    ext j
    have hsum := congrFun hs j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,intVec] at hsum
    simp only [Finset.sum_apply,nsmul_eq_mul]
    exact_mod_cast hsum.symm
  have hc := hf (e i).1
  have conf : ConformalTo (f (e i).1) y := by
    intro j
    refine ⟨fun hj ↦ (hc.2 j).1 (by simp [intVec,hj]),?_⟩
    rw [mul_comm]
    exact_mod_cast (show (0 : ℝ) ≤ (y j : ℝ) * f (e i).1 j from (hc.2 j).2)
  refine ⟨hc.1,conf,fun j ↦ ?_,?_⟩
  · rcases (show 0 ≤ y j from hn j).eq_or_lt with hj|hj
    · exact ((conf j).1 hj.symm).symm.le
    exact nonneg_of_mul_nonneg_left (conf j).2 hj
  have hk := hc.1.2.1
  change intVec ℝ (f (e i).1) ∈ columns D at hk
  rw [← eq] at hk
  change realMat (slackEq X D) *ᵥ intVec ℝ (f (e i).1) = 0 at hk
  ext j
  have hc' : ((slackEq X D *ᵥ f (e i).1) j : ℝ) = 0 :=
    ((Int.castRingHom ℝ).map_mulVec _ _ j).trans (congrFun hk j)
  exact_mod_cast hc'

/-- Keeping a sublist of the same class can only decrease the feasible slacks.
Minimality forces equality, and the same test excludes a single zero-class step. -/
private theorem numberOfCircuits_aux_short (h : X.Standing) (hd : X.Represents D)
    (hq : QuotientLabelling (trivialLabels n) X.B H) {y : Vec ℤ k}
    (ho : (boxTask X D H).problem.Correct (.optimal y)) :
    ∃ l ≤ X.h - 1, ∃ f : Fin l → Vec ℤ n, (∑ i, D *ᵥ f i) = y ∧
      ∀ i, Circuit (columns D) (D *ᵥ f i) ∧ ConformalTo (D *ᵥ f i) y ∧
        ¬∃ z, f i = X.B *ᵥ z := by
  obtain ⟨he,hn,_⟩ := numberOfCircuits_aux_contains.mp ho.1.1
  obtain ⟨l,f,hs,hf⟩ := numberOfCircuits_aux_expand h hd he hn
  let g : Vec ℤ k →+ H.G := labelHom (slackLabels X H).γ
  have pos (i) (_ : i ∈ Finset.univ) := (hf i).2.2.1
  have nz (i) : g (f i) ≠ 0 := by
    intro hi
    have le : f i ≤ y := hs ▸ Finset.single_le_sum pos (Finset.mem_univ i)
    have e : y - f i = y := numberOfCircuits_aux_minimal h hd hq ho
      (by rw [mulVec_sub,he,(hf i).2.2.2,sub_zero]) (sub_nonneg.mpr le)
      (sub_le_self _ (hf i).2.2.1)
      (show g (y - f i) = g y by rw [map_sub,hi,sub_zero])
    exact (hf i).1.1 (sub_eq_self.mp e)
  obtain ⟨t,ht,hg,hl⟩ := Decomposition.short_subsum (fun i ↦ g (f i)) Finset.univ
  have hsum : (∑ i ∈ t, f i) = y := by
    apply numberOfCircuits_aux_minimal h hd hq ho
    · rw [mulVec_sum]
      exact Finset.sum_eq_zero fun i _ ↦ (hf i).2.2.2
    · exact Finset.sum_nonneg fun i _ ↦ (hf i).2.2.1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg ht fun i hi _ ↦ pos i hi).trans_eq hs
    change g _ = g y
    rw [← hs,map_sum,map_sum,hg]
  have hc : Fintype.card H.G = H.m := (Fintype.card_congr H.e).symm.trans (Fintype.card_fin _)
  rw [hc,numberOfCircuits_aux_card h hq] at hl
  let e := (Fintype.equivFin t).symm
  have len : Fintype.card t = t.card := Fintype.card_coe _
  have read (i) : D *ᵥ (readRows X *ᵥ f i) = f i :=
    (numberOfCircuits_aux_recover _).mp (hf i).2.2.2
  refine ⟨Fintype.card t,by omega,fun i ↦ readRows X *ᵥ f (e i).val,?_,fun i ↦ ?_⟩
  · simp only [read]
    exact (e.sum_comp (fun j ↦ f j.val)).trans ((Finset.sum_attach t f).trans hsum)
  rw [read]
  refine ⟨(hf _).1,(hf _).2.1,fun he ↦ nz (e i).val ?_⟩
  change evaluate (slackLabels X H).γ (f (e i).val) = 0
  rw [numberOfCircuits_aux_pull]
  exact (numberOfCircuits_aux_zero hq _).mpr he

private theorem numberOfCircuits_aux_optimal (h : X.Standing) (hd : X.Represents D)
    (hq : QuotientLabelling (trivialLabels n) X.B H) {y : Vec ℤ k}
    (ho : (boxTask X D H).problem.Correct (.optimal y)) :
    X.ShortOptimum D (readRows X *ᵥ y) := by
  obtain ⟨he,ha,_⟩ := (numberOfCircuits_aux_boxed hq).mp ho.1
  refine ⟨ha,fun z hz ↦ ?_,by rw [he]; exact numberOfCircuits_aux_short h hd hq ho⟩
  obtain ⟨x,hx,le⟩ := numberOfCircuits_aux_competitor h hd hq hz
  have hv := (numberOfCircuits_aux_compare hq ho hx).1.trans le
  have lt : 0 < (factor X.c : ℚ) * X.h :=
    mul_pos (posQ X.c) (by exact_mod_cast (show 0 < X.h by have := h.size; omega))
  apply le_of_mul_le_mul_left _ lt
  have hc := numberOfCircuits_aux_cost h (D *ᵥ z)
  rw [mulVec_mulVec,numberOfCircuits_aux_left h hd,one_mulVec] at hc
  rw [← numberOfCircuits_aux_cost h,← hc]
  exact_mod_cast hv

private def numberOfCircuits_aux_accept (X : Cone p n k) (D : Mat ℤ k n) (out : Value) :=
  (out = noResult ∧ ¬∃ z, X.Allowed D z) ∨
    ∃ z, out = withResult (.integerVector z) ∧ X.ShortOptimum D z

private theorem numberOfCircuits_aux_answer (h : X.Standing) (hd : X.Represents D)
    (hq : QuotientLabelling (trivialLabels n) X.B H) (a : Answer k)
    (ha : (boxTask X D H).problem.Correct a) :
    ∃ b : Bool, ∃ y : Vec ℤ k, a = (if b then .optimal y else .infeasible) ∧
      numberOfCircuits_aux_accept X D
        (if b then withResult (.integerVector (readRows X *ᵥ y)) else noResult) := by
  cases a with
  | infeasible =>
    refine ⟨false,0,rfl,.inl ⟨rfl,?_⟩⟩
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,_⟩ := numberOfCircuits_aux_competitor h hd hq hz
    exact ha x hx
  | optimal y => exact ⟨true,y,rfl,.inr ⟨_,rfl,numberOfCircuits_aux_optimal h hd hq ha⟩⟩
  | unbounded x d =>
    obtain ⟨_,⟨⟨_,hl,hu⟩,_⟩,hc⟩ := ha
    have eq : d = 0 := funext fun i ↦ le_antisymm (hu i _ rfl) (hl i _ rfl)
    rw [eq] at hc
    simp [evaluate] at hc

end

/-! ## Construction and solution of the labelled box -/

section
open Certificates

local notation "readRows" => numberOfCircuits_aux_read
local notation "slackEq" => numberOfCircuits_aux_equations
local notation "trivialLabels" => numberOfCircuits_aux_unit
local notation "slackLabels" => numberOfCircuits_aux_labels
local notation "boxTask" => numberOfCircuits_aux_box

variable {Ω : Type} {E : Env Ω} {p n k : Ω → ℕ}
  {X : ∀ u, Cone (p u) (n u) (k u)} {D : ∀ u, Mat ℤ (k u) (n u)}
  {H : ∀ u, Labelling.{0} (n u)}

private theorem numberOfCircuits_aux_basisProgram (hx : SP E (fun u ↦ (X u).input)) :
    SP E (fun u ↦ .mat (overQ (X u).B)) := by
  have ha : SP E (fun u ↦ .mat (overQ (X u).A)) := hx.snd.fst
  exact ha.pickRows (R := fun u ↦ (X u).I) hx.snd.snd.snd.snd.snd.snd

private theorem numberOfCircuits_aux_unitProgram (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ (trivialLabels (n u)).input) := by
  have table : SP E (fun _ ↦ .vec 1 fun _ ↦ .vec 1 fun _ ↦ .idx 0) :=
    (Run.one E).vec fun F _ _ ↦ (Run.one F).vec fun G _ _ ↦ Run.zero G
  have lab : SP E (fun u ↦ .vec (n u) fun _ ↦ .idx 0) :=
    hn.vec fun F _ _ ↦ Run.zero F
  exact table.both (lab.both (Run.zero E))

private theorem numberOfCircuits_aux_readerProgram (hx : SP E (fun u ↦ (X u).input)) :
    SP E (fun u ↦ .mat (overQ (readRows (X u)))) := by
  have hi := hx.snd.snd.snd.snd.snd.snd
  have hr := hx.snd.snd.snd.snd.snd.fst
  refine hi.len.vec fun _ l hj ↦ (hr.len.pull l).vector fun F r ht ↦ ?_
  have a := ((hi.pull l).get (i := fun j ↦ j.2) hj).pull r
  have b := (hr.pull (r.trans l)).get (i := fun j ↦ j.2) ht
  refine ((a.eqFin b).ite (Run.oneQ F) (Run.zeroQ F)).congr fun i ↦ ?_
  simp [numberOfCircuits_aux_read,overQ,apply_ite Value.rat]

private theorem numberOfCircuits_aux_matrixProgram (hx : SP E (fun u ↦ (X u).input))
    (h : ∀ u, (X u).Standing) (hd : ∀ u, (X u).Represents (D u)) :
    SP E (fun u ↦ .mat (overQ (D u))) := by
  have ha : SP E (fun u ↦ .mat (overQ (X u).A)) := hx.snd.fst
  have hr := ha.pickRows (R := fun u ↦ (X u).r) hx.snd.snd.snd.snd.snd.fst
  have hb := numberOfCircuits_aux_basisProgram hx
  have hi := hb.invertQ fun u ↦ (h u).unit.ne_zero
  have hm : SP E fun u ↦ .mat (overQ ((X u).A.submatrix (X u).r id) * (overQ (X u).B)⁻¹) := by
    refine hr.len.vec fun _ l hj ↦ (hb.len.pull l).vector fun _ r ht ↦ ?_
    exact (((hr.pull l).line hj).pull r).dot ((hi.pull (r.trans l)).matrixColumn ht)
  exact hm.congr fun u ↦ congrArg Value.mat (hd u).symm

private theorem numberOfCircuits_aux_eqProgram
    (hd : SP E (fun u ↦ .mat (overQ (D u))))
    (hr : SP E (fun u ↦ .mat (overQ (readRows (X u))))) :
    SP E (fun u ↦ .mat (overQ (slackEq (X u) (D u)))) := by
  have hm : SP E (fun u ↦ .mat (1 - overQ (D u) * overQ (readRows (X u)))) := by
    refine hd.len.vec fun _ l hi ↦ (hd.len.pull l).vector fun _ r hj ↦ ?_
    have a := (((hd.len.identityMatrix.pull l).line hi).pull r).entry hj
    exact a.subQ ((((hd.pull l).line hi).pull r).dot ((hr.pull (r.trans l)).matrixColumn hj))
  refine hm.congr fun u ↦ congrArg Value.mat ?_
  ext i j
  simp [numberOfCircuits_aux_equations,overQ,Matrix.mul_apply,Matrix.one_apply]

private theorem numberOfCircuits_aux_vecMul {A : ∀ u, Mat ℤ (p u) (n u)}
    {x : ∀ u, Vec ℤ (p u)} (hx : SP E (fun u ↦ .heights (x u)))
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .heights (x u ᵥ* A u)) := by
  refine hn.vector fun _ l hi ↦ ?_
  have col : SP _ (fun j : Steps n ↦ .heights ((A j.1).col j.2)) :=
    (ha.pull l).matrixColumn hi
  exact (hx.pull l).dotZ col

private theorem numberOfCircuits_aux_priceProgram (hx : SP E (fun u ↦ (X u).input))
    (h : ∀ u, (X u).Standing) (hm : SP E (fun u ↦ .idx (H u).m)) :
    SP E (fun u ↦ .fractions (whole (numberOfCircuits_aux_price (X u) (H u).m))) := by
  have hk := hx.snd.snd.snd.snd.snd.fst.len
  have hb := numberOfCircuits_aux_basisProgram hx
  have hi : SP E (fun u ↦ .mat (overQ (Lattice.numerator (X u).B))) :=
    (hb.integerInverse (fun u ↦ Lattice.Inverse.ofDet (h u).2.2.1)).snd
  have c := clearProgram hx.snd.snd.snd.fst
  have v := numberOfCircuits_aux_vecMul c hi hb.len
  have w := negProgram (numberOfCircuits_aux_vecMul v (numberOfCircuits_aux_readerProgram hx) hk)
  have weight : SP E (fun u ↦ .rat (numberOfCircuits_aux_weight (k u) (H u).m)) :=
    ((hk.mul (hm.sub (Run.one E))).add (Run.one E)).castQ.congr fun u ↦ by
      simp [numberOfCircuits_aux_weight]
  have ones : SP E (fun u ↦ .heights (1 : Vec ℤ (k u))) :=
    hk.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp
  exact ((weight.timesHeights w).addHeights ones).both
    (hk.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [whole])

/-- Pull the quotient map back along the projection onto the identity rows.
The target is evaluated on the dilated basis right side. -/
private theorem numberOfCircuits_aux_labelProgram (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ (X u).input)) (hl : SP E (fun u ↦ (H u).input)) :
    ISP E (fun u ↦ (slackLabels (X u) (H u)).input) := by
  have hr := numberOfCircuits_aux_readerProgram hx
  have hk := hx.snd.snd.snd.snd.snd.fst.len
  have hb : SP E (fun u ↦ .heights ((X u).b ∘ (X u).I)) :=
    hx.snd.snd.fst.selectedHeights (I := fun u ↦ (X u).I) hx.snd.snd.snd.snd.snd.snd
  have target := hl.evaluateZ (hx.fst.timesHeights hb) hs
  refine (hl.fst.integer hs).pair (ISP.pair ?_ target)
  refine (hk.integer hs).vec fun F l hj ↦ ?_
  have col : SP F (fun j ↦ .heights ((readRows (X j.1)).col j.2)) :=
    (hr.pull l).matrixColumn hj
  exact (hl.pull l).evaluateZ col (l.silent hs)

private theorem numberOfCircuits_aux_prepare (hs : ∀ u, E.oracle u = silent)
    (hx : SP E (fun u ↦ (X u).input)) (hl : SP E (fun u ↦ (H u).input))
    (h : ∀ u, (X u).Standing) (hd : ∀ u, (X u).Represents (D u)) :
    ISP E (fun u ↦ (boxTask (X u) (D u) (H u)).input) := by
  have eq := numberOfCircuits_aux_eqProgram (numberOfCircuits_aux_matrixProgram hx h hd)
    (numberOfCircuits_aux_readerProgram hx)
  have hk := eq.len
  have lo : SP E (fun u ↦ .ends (fun _ : Fin (k u) ↦ some 0)) := by
    refine hk.vec fun F _ _ ↦ ?_
    exact ((Run.yes F).both (Run.zeroQ F)).congr fun _ ↦ by simp [Value.endpoint]
  have hi : SP E (fun u ↦ .ends (fun _ : Fin (k u) ↦ some ↑((H u).m-1))) := by
    have b := (hl.fst.len.sub (Run.one E)).castQ
    refine hk.vec fun F l _ ↦ ?_
    exact ((Run.yes F).both (b.pull l)).congr fun _ ↦ by simp [Value.endpoint]
  have cost := numberOfCircuits_aux_priceProgram (H := H) hx h hl.fst.len
  exact (numberOfCircuits_aux_labelProgram hs hx hl).pair
    ((eq.both (hk.zeroHeights.both (lo.both (hi.both cost)))).integer hs)

private theorem numberOfCircuits_aux_restore {b : Ω → Bool} {y : ∀ u, Vec ℤ (k u)}
    (hx : SP E (fun u ↦ (X u).input))
    (ha : SP E (fun u ↦ .ipAnswer (if b u then .optimal (y u) else .infeasible))) :
    SP E (fun u ↦ if b u then withResult (.integerVector (readRows (X u) *ᵥ y u))
      else noResult) := by
  have reply : SP E (fun u ↦ .pair (.bit (b u))
      (if b u then .pair (.bit false) (.integerVector (y u)) else .bit false)) :=
    ha.congr fun u ↦ by cases b u <;> rfl
  apply reply.fst.holds.branchOn
  · intro F l
    have good : SP F (fun i ↦ .pair (.bit false) (.integerVector (y i.val))) :=
      (reply.snd.pull l).congr fun i ↦ ite_eq_left i.2
    have z := ((numberOfCircuits_aux_readerProgram hx).pull l).matrixVecZ good.snd
    exact ((Run.yes F).both z).congr fun i ↦ (ite_eq_left i.2).symm
  intro F _
  exact ((Run.no F).both (Run.no F)).congr fun i ↦ (ite_eq_right i.2).symm

/-- Only the groups of orders two and three can arise. The same code from
Theorem 1.1 works with the larger of the two bounds. -/
private theorem numberOfCircuits_aux_solver :
    ∃ (q : ICode) (d e C : ℕ), ∀ I : Center.Data, (I.L.m = 2 ∨ I.L.m = 3) →
      TotallyUnimodular I.sys.T → Solves q d e I.size I.input I.problem.Correct C := by
  obtain ⟨q,d,e,_,_,solve⟩ := tuOptimization
  obtain ⟨C₂,s₂⟩ := solve (ZMod 2)
  obtain ⟨C₃,s₃⟩ := solve (ZMod 3)
  refine ⟨q,max (d 2) (d 3),max (e 2) (e 3),max C₂ C₃,fun I hm ht ↦ ?_⟩
  have card : Nat.card I.L.G = I.L.m := by
    rw [Nat.card_eq_fintype_card,← Fintype.card_congr I.L.e,Fintype.card_fin]
  have lift (C : ℕ) (hc : C ≤ max C₂ C₃)
      (ok : Solves q (d I.L.m) (e I.L.m) I.size I.input I.problem.Correct C) :
      Solves q (max (d 2) (d 3)) (max (e 2) (e 3)) I.size I.input I.problem.Correct
        (max C₂ C₃) := by
    have le (f : ℕ → ℕ) : f I.L.m ≤ max (f 2) (f 3) :=
      hm.elim (fun h ↦ h.symm ▸ le_max_left _ _) (fun h ↦ h.symm ▸ le_max_right _ _)
    obtain ⟨t,out,he,hc',ht',hb,ha⟩ := ok
    exact ⟨t,out,he,hc',ht'.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) (le d))),
      hb.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) (le e))),ha⟩
  rcases hm with hm|hm
  · have iso : I.L.G ≃+ ZMod 2 := addEquivOfPrimeCardEq (card.trans hm)
      (by rw [Nat.card_eq_fintype_card,ZMod.card])
    exact lift _ (le_max_left _ _) (s₂ I iso ht)
  · have iso : I.L.G ≃+ ZMod 3 := addEquivOfPrimeCardEq (card.trans hm)
      (by rw [Nat.card_eq_fintype_card,ZMod.card])
    exact lift _ (le_max_right _ _) (s₃ I iso ht)

/-- Charge a subroutine using the width of its computed input. -/
private theorem numberOfCircuits_aux_call {q : ICode} {d e C : ℕ} {s : Ω → ℕ}
    {x : Ω → Value} {P : Ω → Value → Prop} (hx : Act E x) (hs : Time E.N s)
    (run : ∀ u, Runs q d e (s u) (x u) (P u) C) :
    ∃ y, Act E y ∧ ∀ u, P u (y u) := by
  obtain ⟨_,prep⟩ := hx
  choose t y he _ ht hb ok using run
  refine ⟨y,⟨_,prep.comp (q := q) ⟨t,he,?_,?_⟩⟩,ok⟩
  · exact ((Small.const C).mul ((hs.add (.const 2)).pow d)).mono ht
  exact ((Small.const C).mul (((hs.of_time.add prep.out.2).add (.const 2)).pow e)).mono hb

/-- The fractional vertex ensures that the cost array has a denominator
from which to construct the rational unit. -/
private theorem numberOfCircuits_aux_compute {x y : Ω → Value}
    (hx : Act E (fun u ↦ (X u).input)) (ha : Act E x) (h : ∀ u, (X u).Standing)
    (body : ∀ F : Env Ω, (∀ u, F.oracle u = silent) →
      SP F (fun u ↦ (X u).input) → SP F x → ISP F y) : Act E y := by
  have pos (u) : 0 < n u := by
    by_contra zero
    apply (h u).2.2.2.2.2.2.2.2.1
    refine ⟨0,funext fun i ↦ ?_⟩
    have := i.isLt
    omega
  obtain ⟨_,pre⟩ := hx.pair ha
  let src := fun u ↦ Value.pair (X u).input (x u)
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,src,E.pre,pre.out.1,pre.out.2⟩
  have arg : Act F src := Act.arg _ rfl
  have inp : SP F src := Run.arg _
  obtain ⟨_,post⟩ := Act.beginInteger (E := F) arg arg.fst.snd.snd.snd.fst pos
    (body F (fun _ ↦ rfl) inp.fst inp.snd)
  exact ⟨_,pre.comp post⟩

private theorem numberOfCircuits_aux_quotient (hx : Act E (fun u ↦ (X u).input))
    (h : ∀ u, (X u).Standing) (hn : Time E.N n) :
    ∃ H : ∀ u, Labelling.{0} (n u), Act E (fun u ↦ (H u).input) ∧
      ∀ u, QuotientLabelling (trivialLabels (n u)) (X u).B (H u) := by
  have input : Act E (fun u ↦ .pair (trivialLabels (n u)).input (.integerMatrix (X u).B)) := by
    refine numberOfCircuits_aux_compute hx hx h fun _ hs a _ ↦ ?_
    have hb := numberOfCircuits_aux_basisProgram a
    exact ((numberOfCircuits_aux_unitProgram hb.len).both hb).integer hs
  obtain ⟨q,d,e,_,_,program⟩ := integralityAndLabel.2.1 3
  obtain ⟨C,run⟩ := program Unit
  obtain ⟨y,hy,ok⟩ := numberOfCircuits_aux_call (q := q) (d := d 1) (e := e 1) (C := C)
    (P := fun u ↦ QuotientReply (trivialLabels (n u)) (X u).B) input (hn.add (.const 1)) fun u ↦
    run _ (trivialLabels (n u)) (X u).B (.refl Unit) (h u).2.2.1 (h u).size.2.2
  have good (u) : ∃ H : Labelling.{0} (n u), y u = withResult H.input ∧
      QuotientLabelling (trivialLabels (n u)) (X u).B H :=
    (ok u).resolve_left fun bad ↦ bad.2 ⟨0,Subsingleton.elim _ _⟩
  choose H out hq using good
  have reply : Act E (fun u ↦ withResult (H u).input) := funext out ▸ hy
  exact ⟨H,reply.snd,hq⟩

private theorem numberOfCircuits_aux_program (hx : Act E (fun u ↦ (X u).input))
    (h : ∀ u, (X u).Standing) (hd : ∀ u, (X u).Represents (D u))
    (hn : Time E.N n) (hk : Time E.N k) :
    ∃ y, Act E y ∧ ∀ u, numberOfCircuits_aux_accept (X u) (D u) (y u) := by
  obtain ⟨H,hl,hq⟩ := numberOfCircuits_aux_quotient hx h hn
  let I := fun u ↦ boxTask (X u) (D u) (H u)
  have input : Act E (fun u ↦ (I u).input) :=
    numberOfCircuits_aux_compute hx hl h fun _ hs a b ↦ numberOfCircuits_aux_prepare hs a b h hd
  have order (u) : (I u).L.m = 2 ∨ (I u).L.m = 3 := by
    change (H u).m = 2 ∨ (H u).m = 3
    rw [numberOfCircuits_aux_card (h u) (hq u)]
    have := (h u).size
    omega
  have size : Time E.N (fun u ↦ (I u).size) := by
    refine ((hk.add hk).add (.const 3)).mono fun u ↦ ?_
    change (I u).p + (I u).n + (I u).L.m ≤ (I u).p + (I u).n + 3
    have := order u
    omega
  obtain ⟨q,d,e,C,run⟩ := numberOfCircuits_aux_solver
  obtain ⟨out,hout,ok⟩ := numberOfCircuits_aux_call input size fun u ↦
    run (I u) (order u) (numberOfCircuits_aux_tu (h u) (hd u))
  choose a eq ha using ok
  choose b y shape post using fun u ↦ numberOfCircuits_aux_answer (h u) (hd u) (hq u) (a u) (ha u)
  have reply : Act E (fun u ↦ .ipAnswer (if b u then .optimal (y u) else .infeasible)) := by
    have e : out = fun u ↦ Value.ipAnswer (if b u then .optimal (y u) else .infeasible) :=
      funext fun u ↦ (eq u).trans (congrArg Value.ipAnswer (shape u))
    exact e ▸ hout
  refine ⟨_,numberOfCircuits_aux_compute hx reply h ?_,post⟩
  exact fun _ hs src ans ↦ (numberOfCircuits_aux_restore src ans).integer hs

private theorem numberOfCircuits_aux_count {N : Ω → ℕ} (h : ∀ u, (X u).Standing)
    (hp : Time N p) : Time N k := by
  refine hp.mono fun u ↦ ?_
  simpa using Fintype.card_le_of_injective (X u).r (h u).2.2.2.2.2.1

private theorem numberOfCircuits_aux_words (X : ∀ u, Cone (p u) (n u) (k u))
    (h : ∀ u, (X u).Standing) :
    Time (fun u ↦ p u + n u) (fun u ↦ (X u).input.words) := by
  let N := fun u ↦ p u + n u
  have hp : Time N p := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time N n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hk := numberOfCircuits_aux_count h hp
  have indices {m : Ω → ℕ} (hm : Time N m) (r : ∀ u, Fin (m u) → Fin (p u)) :
      Time N (fun u ↦ (Value.vec (m u) fun i ↦ .idx (r u i).val).words) := by
    refine (((hm.mul hp).add hm).add (.const 1)).mono fun u ↦ ?_
    rw [Value.words]
    gcongr
    simpa only [Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        (show (r u i).val + 1 ≤ p u from (r u i).isLt))
  let pair := fun {a b : Ω → ℕ} (x : Time N a) (y : Time N b) ↦ (x.add y).add (.const 1)
  have row := pair hn hn
  have mat := ((hp.mul row).add hp).add (.const 1)
  have rhs := pair hp hp
  have cost := pair row row
  have tail := pair (indices hk (fun u ↦ (X u).r)) (indices hn (fun u ↦ (X u).I))
  have matrix (u) : (Value.integerMatrix (X u).A).words = p u * (n u + n u + 1) + p u + 1 :=
    Value.mat_words (overQ (X u).A)
  simp only [Cone.input,Value.words,matrix,Value.fractions,Value.integerVector,Value.rats_words]
  exact pair (.const 1) (pair mat (pair rhs (pair cost (pair cost tail))))

end

private structure numberOfCircuits_aux_Data where
  p : ℕ
  n : ℕ
  k : ℕ
  X : Cone p n k
  D : Mat ℤ k n
  standing : X.Standing
  represents : X.Represents D

/-- Claim 14.A (Number of circuits). In the fractional case of Theorem 1.8, return an optimum
z of (14.1) in strongly polynomial time or certify infeasibility. Its image Dz must be a
conformal sum of at most h − 1 circuits of nonzero class. Only z is returned on success. -/
theorem numberOfCircuits :
    ∃ (q : ICode) (d e : ℕ), ∀ (p n k : ℕ) (X : Cone p n k) D,
      X.Standing → X.Represents D → Runs q d e (p+n) X.input fun out ↦
        (out = noResult ∧ ¬∃ z, X.Allowed D z) ∨
        ∃ z, out = withResult (.integerVector z) ∧ X.ShortOptimum D z := by
  let N := fun u : numberOfCircuits_aux_Data ↦ u.p + u.n
  let src := fun u : numberOfCircuits_aux_Data ↦ u.X.input
  have hw : Time N (fun u ↦ (src u).words) :=
    numberOfCircuits_aux_words (p := numberOfCircuits_aux_Data.p)
      (n := numberOfCircuits_aux_Data.n) (k := numberOfCircuits_aux_Data.k)
      numberOfCircuits_aux_Data.X numberOfCircuits_aux_Data.standing
  let E := Certificates.make N src hw
  have arg : Certificates.Act E src := Certificates.Act.arg _ rfl
  have hn : Time E.N (fun u ↦ u.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hp : Time E.N (fun u ↦ u.p) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hk := numberOfCircuits_aux_count numberOfCircuits_aux_Data.standing hp
  obtain ⟨out,hout,ok⟩ := numberOfCircuits_aux_program (E := E)
    (X := numberOfCircuits_aux_Data.X) (D := numberOfCircuits_aux_Data.D)
    arg (fun u ↦ u.standing) (fun u ↦ u.represents) hn hk
  obtain ⟨q,d,e,run⟩ := Certificates.Act.finish (N := N) (src := src) (h := hw) hout ok
  exact ⟨q,d,e,fun p n k X D h hd ↦ run ⟨p,n,k,X,D,h,hd⟩⟩

/-- Claim 14.B (Feasibility after decoding). Under the same vertex and basis hypotheses
in Theorem 1.8, every optimum of the form in Claim 14.A decodes to a point of tP. -/
theorem feasibilityAfterDecoding :
    ∀ (p n k : ℕ) (X : Cone p n k) D z, X.Standing → X.Represents D → X.ShortOptimum D z →
      ∃ x, intVec ℚ x = X.t • X.v.val - (overQ X.B)⁻¹ *ᵥ intVec ℚ z ∧ X.A *ᵥ x ≤ X.t • X.b := by
  intro p n k X D z h hd hz
  exact h.decode hd hz

/-- Equation (14.2). The change on any omitted row for a circuit direction. -/
theorem omittedRowBound :
  ∀ (p n k : ℕ) (X : Cone p n k) D, X.Standing → X.Represents D →
    ∀ f, Circuit (Circuits.columns D) (D *ᵥ f) → ∀ i, i ∉ Set.range X.r →
      |(overQ X.A *ᵥ ((overQ X.B)⁻¹ *ᵥ intVec ℚ f)) i| ≤ 3 / (X.h : ℚ) := by
  intro p n k X D h hd f hc i _
  exact h.bound hd f hc i

end GroupOptimization.GroupConstrainedIP
