import Challenges.DeltaModularIP.Shared.Tensors
import GroupOptimization.DeltaModularIP.Defs

/-!
# Appendix O. Multilinear forms against tests in other characteristics
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Tensor Finset
open MvPolynomial

/-- A product of one-bit functionals annihilates every monomial of degree below
the number of factors that annihilate constants. -/
private theorem densityOfNonzeroPoints_aux_cancel {ι K L : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [CommRing L] (φ : K →+* L) (f : MvPolynomial ι K)
    (w : ι → Bool → L) (S : Finset ι) (hs : f.totalDegree < S.card)
    (hw : ∀ i ∈ S, w i true + w i false = 0) :
    ∑ x : ι → Bool, φ (cubeEval f x) * ∏ i, w i (x i) = 0 := by
  simp only [cubeEval, eval_eq', map_sum, map_mul, map_prod, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have small : m.support.card ≤ f.totalDegree := by
    refine le_trans ?_ (le_totalDegree hm)
    simpa [Finsupp.sum] using sum_le_sum (s := m.support) (f := fun _ ↦ 1) (g := fun i ↦ m i)
      (fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt hs)
  have hmi : m i = 0 := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi')
  simp only [mul_assoc, ← prod_mul_distrib, ← mul_sum]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ φ ((bit b : K) ^ m j) * w j b)]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [hmi, hw i hi]))

/-- The mixed difference in the variables of M, fixing the other bits at x. -/
private def densityOfNonzeroPoints_aux_diff {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (f : MvPolynomial ι K) (M : Finset ι) (x : ι → Bool) : K :=
  ∑ y : ι → Bool, cubeEval f y * ∏ i,
    if i ∈ M then (if y i then 1 else -1) else (if y i = x i then 1 else 0)

private theorem densityOfNonzeroPoints_aux_step {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (f : MvPolynomial ι K) (M : Finset ι) (x : ι → Bool) (i : ι) (hi : i ∉ M) :
    densityOfNonzeroPoints_aux_diff f M (Function.update x i true) -
      densityOfNonzeroPoints_aux_diff f M (Function.update x i false) =
    densityOfNonzeroPoints_aux_diff f (insert i M) x := by
  unfold densityOfNonzeroPoints_aux_diff
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [← mul_sub, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j ↦ if j ∈ M then (if y j then (1 : K) else -1)
      else (if y j = Function.update x i false j then 1 else 0)) (mem_univ i),
    ← mul_prod_erase _ (fun j ↦ if j ∈ insert i M then (if y j then (1 : K) else -1)
      else (if y j = x j then 1 else 0)) (mem_univ i)]
  have eq (b : Bool) :
      (∏ j ∈ univ.erase i, if j ∈ M then (if y j then (1 : K) else -1)
        else (if y j = Function.update x i b j then 1 else 0)) =
      ∏ j ∈ univ.erase i, if j ∈ insert i M then (if y j then (1 : K) else -1)
        else (if y j = x j then 1 else 0) := by
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [eq, eq]
  cases y i <;> simp [hi]

/-- Lemma O.1 (Density of nonzero points). A degree-at-most-dP polynomial nonzero
somewhere on the Boolean cube is nonzero at at least 2^(n − dP) points.
Multiplication by 2^dP keeps the bound exact even for dP > n. -/
theorem densityOfNonzeroPoints {K : Type*} [Field K] (n dP : ℕ)
    (f : MvPolynomial (Fin n) K) (hdeg : f.totalDegree ≤ dP)
    (hf : ∃ x : Fin n → Bool, cubeEval f x ≠ 0) :
    2 ^ n ≤ 2 ^ dP * {x : Fin n → Bool | cubeEval f x ≠ 0}.ncard := by
  classical
  obtain ⟨x₀, hx₀⟩ := hf
  let D := densityOfNonzeroPoints_aux_diff f
  let U := univ.filter fun M : Finset (Fin n) ↦ ∃ x, D M x ≠ 0
  have hempty : (∅ : Finset (Fin n)) ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, x₀, ?_⟩
    unfold D densityOfNonzeroPoints_aux_diff
    rw [sum_eq_single x₀]
    · simpa using hx₀
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [hi]))
    · simp
  -- A maximal nonzero mixed difference is independent of the fixing outside M.
  obtain ⟨M, hM, hmax⟩ := exists_max_image U card ⟨_, hempty⟩
  obtain ⟨x, hx⟩ := (mem_filter.mp hM).2
  have hdegM : M.card ≤ dP := by
    by_contra! h
    exact hx (densityOfNonzeroPoints_aux_cancel (RingHom.id K) f
      (fun i b ↦ if i ∈ M then (if b then 1 else -1) else (if b = x i then 1 else 0))
      M (hdeg.trans_lt h) (by intro i hi; simp [hi]))
  have changeBit (z : Fin n → Bool) (i) (hi : i ∉ M) (b : Bool) :
      D M (Function.update z i b) = D M z := by
    have e : D M (Function.update z i true) = D M (Function.update z i false) := by
      apply sub_eq_zero.mp
      unfold D
      rw [densityOfNonzeroPoints_aux_step f M z i hi]
      by_contra h
      have := hmax (insert i M) (mem_filter.mpr ⟨mem_univ _, z, h⟩)
      simp [hi] at this
    have e' : D M (Function.update z i b) = D M (Function.update z i (z i)) := by
      cases b <;> cases z i <;> first | rfl | exact e | exact e.symm
    simpa using e'
  let R := Mᶜ
  let V := {y : Fin n → Bool | cubeEval f y ≠ 0}
  have sur : Function.Surjective (fun y : V ↦ fun i : R ↦ y.val i) := by
    intro a
    let b : Fin n → Bool := fun i ↦ if h : i ∈ R then a ⟨i, h⟩ else false
    have fixBits (T : Finset (Fin n)) (ht : T ⊆ R) :
        ∃ z, D M z ≠ 0 ∧ ∀ i ∈ T, z i = b i := by
      induction T using Finset.induction_on with
      | empty => exact ⟨x, hx, by simp⟩
      | @insert i T hi ih =>
        obtain ⟨z, hz, hzb⟩ := ih ((subset_insert _ _).trans ht)
        refine ⟨Function.update z i (b i), ?_, ?_⟩
        · rw [changeBit z i (mem_compl.mp (ht (mem_insert_self _ _)))]
          exact hz
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · rw [Function.update_of_ne (show j ≠ i from fun eq ↦ hi (eq ▸ hj)), hzb j hj]
    obtain ⟨z, hz, hzb⟩ := fixBits R Subset.rfl
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hz
    refine ⟨⟨y, left_ne_zero_of_mul hy⟩, ?_⟩
    funext i
    have ey : y i = z i := by
      by_contra h
      exact hy (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i.val)
        (by simp [mem_compl.mp i.property, h])))
    change y i = a i
    rw [ey, hzb i i.property]
    simp [b, i.property]
  have count : 2 ^ (n - M.card) ≤ V.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    simpa [Fintype.card_fun, R, card_compl] using
      Fintype.card_le_of_surjective _ sur
  calc
    2 ^ n = 2 ^ M.card * 2 ^ (n - M.card) := by
      rw [← pow_add, Nat.add_sub_of_le (by simpa using M.card_le_univ)]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdegM) count

/-- Test against the dual product basis for the two functions 1 and χ(aᵢ xᵢ).
A low degree polynomial and its character twist have disjoint possible coefficients. -/
private theorem linearForms_aux_dual {p q s dP : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] (φ : ZMod q →+* K) (χ : AddChar (ZMod p) K)
    (hc : χ.IsPrimitive) (hs : 2 * dP + 1 ≤ s) (a : Fin s → ZMod p) (ha : ∀ i, a i ≠ 0)
    (P : MvPolynomial (Fin s) (ZMod q)) (hP : IsTest dP P)
    (hn : ∀ x : Fin s → Bool, (∑ i, a i * bit (x i)) ≠ 0 → cubeEval P x = 0) : False := by
  classical
  let w (i : Fin s) (c b : Bool) : K :=
    if c then (if b then -1 else χ (a i)) else (if b then 1 else -1)
  have vanish (c : Fin s → Bool) :
      ∑ x : Fin s → Bool, φ (cubeEval P x) * ∏ i, w i (c i) (x i) = 0 := by
    let T := univ.filter fun i ↦ c i = true
    by_cases h : dP < Tᶜ.card
    · apply densityOfNonzeroPoints_aux_cancel φ P (fun i ↦ w i (c i)) Tᶜ (hP.1.trans_lt h)
      intro i hi
      have hci : c i = false := by simpa [T] using hi
      simp [w, hci]
    have ht : dP < T.card := by
      simp [card_compl] at h
      omega
    let u (i : Fin s) (b : Bool) := χ (a i * bit b) * w i (c i) b
    have hu : ∀ i ∈ T, u i true + u i false = 0 := by
      intro i hi
      simp [u, bit, w, (mem_filter.mp hi).2, AddChar.map_zero_eq_one]
    rw [← densityOfNonzeroPoints_aux_cancel φ P u T (hP.1.trans_lt ht) hu]
    apply sum_congr rfl
    intro x _
    have he : (∏ i, χ (a i * bit (x i))) = χ (∑ i, a i * bit (x i)) := by
      induction (univ : Finset (Fin s)) using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert i S hi ih => rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]
    by_cases hψ : (∑ i, a i * bit (x i)) = 0
    · simp only [u, prod_mul_distrib, he, hψ, AddChar.map_zero_eq_one, one_mul]
    · simp [hn x hψ]
  -- Summing the two functionals at each coordinate isolates the all-zero point.
  have H := sum_eq_zero (s := univ) (fun c _ ↦ vanish c)
  rw [sum_comm] at H
  simp only [← mul_sum] at H
  let z : Fin s → Bool := fun _ ↦ false
  rw [sum_eq_single z] at H
  · rw [← Fintype.prod_sum (fun i (c : Bool) ↦ w i c (z i))] at H
    apply (mul_ne_zero _ _ H)
    · apply (map_ne_zero_iff φ φ.injective).mpr
      simpa [cubeEval, z, bit, Pi.zero_def] using hP.2
    · apply prod_ne_zero_iff.mpr
      intro i _
      simpa [Fintype.sum_bool, w, z, ← sub_eq_add_neg, sub_ne_zero] using
        mt (hc.zmod_char_eq_one_iff p (a i)).mp (ha i)
  · intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hi' : x i = true := by simpa [z] using hi
    rw [← Fintype.prod_sum (fun i (c : Bool) ↦ w i c (x i))]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [w, hi']))
  · simp

/-- Lemma O.2 (Linear forms). At length at least 2dP + 1, a linear form with all
coefficients nonzero and a test of degree at most dP in a different prime characteristic
are both nonzero at some Boolean input. -/
theorem linearForms (p p' dP s : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hs : 2 * dP + 1 ≤ s) (a : Fin s → ZMod p) (ha : ∀ i, a i ≠ 0)
    (P : MvPolynomial (Fin s) (ZMod p')) (hP : IsTest dP P) :
    let ψ := fun x : Fin s → Bool ↦ ∑ i, a i * bit (x i)
    ∃ x : Fin s → Bool, ψ x ≠ 0 ∧ cubeEval P x ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact p'.Prime := ⟨hp'⟩
  have h : (p : ZMod p') ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hne ((hp.dvd_iff_eq hp'.ne_one).mp hd)
  let χ := AddChar.primitiveZModChar ⟨p, hp.pos⟩ (ZMod p') h
  dsimp only
  by_contra! hn
  exact linearForms_aux_dual (p := p) (algebraMap (ZMod p') _) χ.char χ.prim hs a ha P hP hn

/-- Equation (O.1) (Threshold for one secondary test). For d ≥ 2 the preceding length
t_{d−1}(dP) determines t_d(dP). -/
theorem oneTestThresholdRecurrence (d dP : ℕ) (hd : 2 ≤ d) :
    t d dP = 1 + (dP + 2) * (3 * t (d - 1) dP + 2 * dP) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm 2 d]
  simp [t, Function.iterate_succ_apply']

section
variable {p q d s dP : ℕ}

/-- Substituting affine functions in the test preserves its degree bound. -/
private theorem oneSecondaryTest_aux_degree {ι κ : Type} (P : MvPolynomial ι (ZMod q))
    (g : ι → MvPolynomial κ (ZMod q)) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (bind₁ g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  unfold Finsupp.sum
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

private theorem oneSecondaryTest_aux_eval {ι κ : Type} (P : MvPolynomial ι (ZMod q))
    (g : ι → MvPolynomial κ (ZMod q)) (x : κ → ZMod q) :
    eval x (bind₁ g P) = eval (fun i ↦ eval x (g i)) P :=
  eval₂Hom_bind₁ _ _ _ _

private def oneSecondaryTest_aux_pad (I : Finset (Fin s)) (x : Fin I.card → Bool) :
    Fin s → Bool := fun i ↦ if h : i ∈ I then x (I.equivFin ⟨i, h⟩) else false

private def oneSecondaryTest_aux_sub (I : Finset (Fin s)) (A : Form p d s) :
    Form p d I.card := fun u ↦ A (fun j ↦ (I.equivFin.symm (u j)).val)

private theorem oneSecondaryTest_aux_pad_eval (I : Finset (Fin s)) (A : Form p d s)
    (y : Input d I.card) :
    (oneSecondaryTest_aux_sub I A).eval y =
      A.eval (fun j ↦ oneSecondaryTest_aux_pad I (y j)) := by
  let e (u : Fin d → Fin I.card) := fun j ↦ (I.equivFin.symm (u j)).val
  apply Fintype.sum_of_injective e
  · intro u v h
    exact funext fun j ↦ I.equivFin.symm.injective (Subtype.ext (congrFun h j))
  · intro u hu
    have : ¬ ∀ j, u j ∈ I := by
      intro h
      exact hu ⟨fun j ↦ I.equivFin ⟨u j, h j⟩, by ext j; simp [e]⟩
    obtain ⟨j, hj⟩ := not_forall.mp this
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j)
      (by simp [oneSecondaryTest_aux_pad, hj, bit]))
  · intro u
    simp [oneSecondaryTest_aux_sub, oneSecondaryTest_aux_pad, e]

/-- A coordinatewise substitution by constants and single bits. -/
private theorem oneSecondaryTest_aux_pull {ι κ : Type} [Fact q.Prime]
    (P : MvPolynomial ι (ZMod q)) (F : (κ → Bool) → ι → Bool)
    (hF : ∀ i, (∃ b, ∀ x, F x i = b) ∨ ∃ j, ∀ x, F x i = x j) :
    ∃ Q : MvPolynomial κ (ZMod q), Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, cubeEval Q x = cubeEval P (F x) := by
  have ex (i) : ∃ g : MvPolynomial κ (ZMod q), g.totalDegree ≤ 1 ∧
      ∀ x, cubeEval g x = bit (F x i) := by
    rcases hF i with ⟨b, hb⟩ | ⟨j, hj⟩
    · exact ⟨C (bit b), by simp, by simp [cubeEval, hb]⟩
    · exact ⟨X j, by simp, by simp [cubeEval, hj]⟩
  choose g hg he using ex
  refine ⟨bind₁ g P, oneSecondaryTest_aux_degree P g hg, ?_⟩
  intro x
  unfold cubeEval
  rw [oneSecondaryTest_aux_eval]
  congr 2
  exact funext fun i ↦ he i x

private theorem oneSecondaryTest_aux_zero {ι : Type} (P : MvPolynomial ι (ZMod q)) :
    cubeEval P (fun _ ↦ false) = eval 0 P := by
  simp [cubeEval, bit, Pi.zero_def]

private theorem oneSecondaryTest_aux_restrict_test [Fact q.Prime]
    (I : Finset (Fin s)) (P : TestPolynomial q d s) (hP : IsTest dP P) :
    ∃ Q : TestPolynomial q d I.card, IsTest dP Q ∧ ∀ x,
      testValue Q x = testValue P (fun j ↦ oneSecondaryTest_aux_pad I (x j)) := by
  let F (x : Fin d × Fin I.card → Bool) (u : Fin d × Fin s) :=
    oneSecondaryTest_aux_pad I (fun i ↦ x (u.1, i)) u.2
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_pull P F (by
    intro u
    by_cases h : u.2 ∈ I
    · exact Or.inr ⟨(u.1, I.equivFin ⟨u.2, h⟩), by simp [F, oneSecondaryTest_aux_pad, h]⟩
    exact Or.inl ⟨false, by simp [F, oneSecondaryTest_aux_pad, h]⟩)
  refine ⟨Q, ⟨hq.trans hP.1, ?_⟩, fun x ↦ he (Function.uncurry x)⟩
  rw [← oneSecondaryTest_aux_zero, he, show F (fun _ ↦ false) = (fun _ ↦ false) by
    ext; simp [F, oneSecondaryTest_aux_pad], oneSecondaryTest_aux_zero]
  exact hP.2

/-- Restrict both the form and the test to I, then extend a solution by zeros. -/
private theorem oneSecondaryTest_aux_restrict [Fact q.Prime] (I : Finset (Fin s)) (A : Form p d s)
    (P : TestPolynomial q d s) {l : ℕ} (h : Sufficient p q d dP l) (hl : l ≤ I.card)
    (hA : ∀ i ∈ I, A (fun _ ↦ i) ≠ 0) (hP : IsTest dP P) :
    ∃ x, SupportedOn x I ∧ A.eval x ≠ 0 ∧ testValue P x ≠ 0 := by
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_restrict_test I P hP
  obtain ⟨y, hy, hy'⟩ := h _ hl (oneSecondaryTest_aux_sub I A) Q
    (fun i ↦ hA _ (I.equivFin.symm i).property) hq
  refine ⟨fun j ↦ oneSecondaryTest_aux_pad I (y j), ?_, ?_, ?_⟩
  · intro j i hi
    by_contra h
    simp [oneSecondaryTest_aux_pad, h] at hi
  · rwa [← oneSecondaryTest_aux_pad_eval]
  · rwa [← he]

private def oneSecondaryTest_aux_contract (A : Form p (d + 1) s) (x : Fin s → Bool) :
    Form p d s := fun u ↦ ∑ i, A (Fin.cons i u) * bit (x i)

private theorem oneSecondaryTest_aux_contract_eval (A : Form p (d + 1) s) (x : Fin s → Bool)
    (y : Input d s) :
    (oneSecondaryTest_aux_contract A x).eval y = A.eval (Fin.cons x y) := by
  unfold Form.eval oneSecondaryTest_aux_contract
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin s)).sum_comp, Fintype.sum_prod_type]
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro u _
  change _ = A (Fin.cons i u) * ∏ j,
    bit ((Fin.cons x y : Input (d + 1) s) j ((Fin.cons i u : Fin (d + 1) → Fin s) j))
  rw [Fin.prod_univ_succ]
  simp

private theorem oneSecondaryTest_aux_diagonal (A : Form p (d + 1) s) (x : Fin s → Bool)
    (i : Fin s) :
    oneSecondaryTest_aux_contract A x (fun _ ↦ i) =
      (firstSlotMatrix A).mulVec (fun j ↦ bit (x j)) i := by
  apply sum_congr rfl
  intro j _
  congr 2
  funext l
  cases l using Fin.cases <;> simp

/-- The first step of the induction, before selecting any rows. -/
private theorem oneSecondaryTest_aux_weight [Fact q.Prime]
    (A : Form p (d + 1) s) (P : TestPolynomial q (d + 1) s)
    (hP : P.totalDegree ≤ dP) {l : ℕ} (ih : Sufficient p q d dP l)
    (x : Fin s → Bool)
    (hno : ¬ ∃ y : Input (d + 1) s, y 0 = x ∧ A.eval y ≠ 0 ∧ testValue P y ≠ 0)
    (hx : l ≤ wt ((firstSlotMatrix A).mulVec (fun j ↦ bit (x j)))) : P₀ P x = 0 := by
  classical
  by_contra h
  let v := (firstSlotMatrix A).mulVec (fun j ↦ bit (x j))
  let I := univ.filter fun i ↦ v i ≠ 0
  have hI : l ≤ I.card := by
    simpa [wt, Set.ncard_eq_toFinset_card', I, v] using hx
  let g : Fin (d + 1) × Fin s → TestPolynomial q d s :=
    fun u ↦ Fin.cases (C (bit (x u.2))) (fun j ↦ X (j, u.2)) u.1
  have hg : ∀ i, (g i).totalDegree ≤ 1 := by
    rintro ⟨j, i⟩
    cases j using Fin.cases <;> simp [g]
  have hp : IsTest dP (bind₁ g P) := by
    refine ⟨(oneSecondaryTest_aux_degree P g hg).trans hP, ?_⟩
    rw [oneSecondaryTest_aux_eval]
    unfold P₀ testValue cubeEval at h
    convert h using 2
    congr 1
    funext u
    rcases u with ⟨j, i⟩
    cases j using Fin.cases <;> simp [g, Function.uncurry, bit]
  obtain ⟨y, _, hy, hy'⟩ := oneSecondaryTest_aux_restrict I
    (oneSecondaryTest_aux_contract A x) _ ih hI (by
      intro i hi
      rw [oneSecondaryTest_aux_diagonal]
      exact (mem_filter.mp hi).2) hp
  apply hno
  refine ⟨Fin.cons x y, Fin.cons_zero .., by rwa [← oneSecondaryTest_aux_contract_eval], ?_⟩
  unfold testValue cubeEval at hy' ⊢
  rw [oneSecondaryTest_aux_eval] at hy'
  convert hy' using 2
  congr 1
  funext u
  rcases u with ⟨j, i⟩
  cases j using Fin.cases <;> simp [g, Function.uncurry]

end

private theorem weightOnRemainder_aux_mul {p s : ℕ} (B : Matrix (Fin s) (Fin s) (ZMod p))
    (I : Finset (Fin s)) (x : I → Bool) (i : I) :
    (B.submatrix (Subtype.val : I → Fin s) Subtype.val).mulVec (fun j ↦ bit (x j)) i =
      B.mulVec (fun j ↦ bit (if hj : j ∈ I then x ⟨j, hj⟩ else false)) i := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro j hj
    have h : j ∉ I := fun he ↦ hj ⟨⟨j, he⟩, rfl⟩
    simp [h, bit]
  · intro j
    simp

/-- Restricting to a principal submatrix can only decrease the weight of the product
with the zero extension of x. Apply Step 1 with the same first slot. -/
private theorem weightOnRemainder_aux_induction {p q d dP s : ℕ} [Fact q.Prime]
    (A : Form p (d + 1) s) (P : TestPolynomial q (d + 1) s) (hP : P.totalDegree ≤ dP)
    (ih : Sufficient p q d dP (t d dP)) (I : Finset (Fin s)) (x : I → Bool) :
    let B := firstSlotMatrix A
    let B' := B.submatrix (Subtype.val : I → Fin s) (Subtype.val : I → Fin s)
    let xExt (i : Fin s) := if hi : i ∈ I then x ⟨i, hi⟩ else false
    (¬ ∃ y : Input (d + 1) s, y 0 = xExt ∧ A.eval y ≠ 0 ∧ testValue P y ≠ 0) →
    t d dP ≤ wt (B'.mulVec (fun i ↦ bit (x i))) →
    P₀ P xExt = 0 := by
  intro B B' xExt hno hx
  apply oneSecondaryTest_aux_weight A P hP ih xExt hno
  refine hx.trans (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
  intro i hi
  exact ne_of_eq_of_ne (weightOnRemainder_aux_mul B I x i).symm hi

section

variable {p q s d dP k n : ℕ} [Fact p.Prime]

/-- Extract a basis with the original indexing, keeping track of its cardinality. -/
private theorem oneSecondaryTest_aux_basis {ι V : Type} [Fintype ι] [AddCommGroup V]
    [Module (ZMod p) V] (v : ι → V) :
    ∃ J : Finset ι, LinearIndependent (ZMod p) (fun i : J ↦ v i) ∧
      Submodule.span (ZMod p) (Set.range (fun i : J ↦ v i)) =
        Submodule.span (ZMod p) (Set.range v) ∧
      J.card = Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) := by
  classical
  obtain ⟨κ, a, _, he, hl⟩ := exists_linearIndependent' (ZMod p) v
  let J := (Set.range a).toFinset
  have hm (i : J) : ∃ j, a j = i.val := Set.mem_toFinset.mp i.property
  choose b hb using hm
  have li : LinearIndependent (ZMod p) (fun i : J ↦ v i) := by
    have inj : Function.Injective b := fun i j h ↦
      Subtype.ext ((hb i).symm.trans ((congrArg a h).trans (hb j)))
    simpa only [Function.comp_def, hb] using hl.comp b inj
  have eq : Set.range (fun i : J ↦ v i) = Set.range (v ∘ a) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨b i, by simp [hb]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨a i, Set.mem_toFinset.mpr ⟨i, rfl⟩⟩, rfl⟩
  rw [← eq] at he
  exact ⟨J, li, he, by rw [← he, finrank_span_eq_card li, Fintype.card_coe]⟩

private theorem oneSecondaryTest_aux_rows (B : Matrix (Fin s) (Fin s) (ZMod p))
    (I : Finset (Fin s)) (hk : k ≤ (B.submatrix (Subtype.val : I → Fin s) id).rank) :
    ∃ R ⊆ I, R.card = k ∧ LinearIndependent (ZMod p) (fun i : R ↦ B.row i) := by
  classical
  obtain ⟨J, hl, _, hc⟩ := oneSecondaryTest_aux_basis (p := p) (fun i : I ↦ B.row i)
  rw [Matrix.rank_eq_finrank_span_row] at hk
  have hj : k ≤ J.card := hc.symm ▸ hk
  obtain ⟨T, ht, he⟩ := exists_subset_card_eq hj
  let R := T.image Subtype.val
  refine ⟨R, ?_, (card_image_of_injective _ Subtype.val_injective).trans he, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  have hm (i : R) : ∃ j : J, j.val.val = i.val := by
    obtain ⟨j, hj, h⟩ := mem_image.mp i.property
    exact ⟨⟨j, ht hj⟩, h⟩
  choose b hb using hm
  have inj : Function.Injective b := fun i j h ↦
    Subtype.ext ((hb i).symm.trans ((congrArg (fun z : J ↦ z.val.val) h).trans (hb j)))
  simpa only [Function.comp_def, hb] using hl.comp b inj

/-- Select disjoint independent blocks until the remaining rows have rank less than k. -/
private theorem oneSecondaryTest_aux_greedy (B : Matrix (Fin s) (Fin s) (ZMod p)) (hk : 0 < k) :
    ∃ (n : ℕ) (R : Fin n → Finset (Fin s)),
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧ (∀ i, (R i).card = k) ∧
      (∀ i, LinearIndependent (ZMod p) (fun j : R i ↦ B.row j)) ∧
      (B.submatrix (Subtype.val : ((univ.biUnion R)ᶜ : Finset (Fin s)) → Fin s) id).rank < k := by
  classical
  let good (T : Finset (Fin s)) :=
    T.card = k ∧ LinearIndependent (ZMod p) (fun j : T ↦ B.row j)
  let U := univ.filter fun F : Finset (Finset (Fin s)) ↦
    (∀ T ∈ F, good T) ∧ (↑F : Set (Finset (Fin s))).PairwiseDisjoint id
  have em : (∅ : Finset (Finset (Fin s))) ∈ U := by simp [U]
  obtain ⟨F, hf, hmax⟩ := exists_max_image U card ⟨_, em⟩
  obtain ⟨hg, hd⟩ := (mem_filter.mp hf).2
  let R (i : Fin F.card) := (F.equivFin.symm i).val
  have hr (i) := hg _ (F.equivFin.symm i).property
  refine ⟨_, R, fun i j hij ↦ hd (F.equivFin.symm i).property (F.equivFin.symm j).property
    (fun e ↦ hij (F.equivFin.symm.injective (Subtype.ext e))),
    fun i ↦ (hr i).1, fun i ↦ (hr i).2, ?_⟩
  by_contra! h
  obtain ⟨T, ht, ht₁, ht₂⟩ := oneSecondaryTest_aux_rows B _ h
  have dis (X) (hx : X ∈ F) : Disjoint T X := by
    apply disjoint_left.mpr
    intro i hi hix
    apply mem_compl.mp (ht hi)
    exact mem_biUnion.mpr ⟨F.equivFin ⟨X, hx⟩, mem_univ _, by simpa [R]⟩
  have out : T ∉ F := by
    intro hin
    have := (disjoint_self_iff_empty T).mp (dis T hin)
    simp [this] at ht₁
    omega
  have hnew : insert T F ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro Y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨ht₁, ht₂⟩
      exact hg Y hy
    intro X hx Y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact dis _ hy'
    · exact (dis _ hx').symm
    · exact hd hx' hy' hxy
  have := hmax _ hnew
  simp [out] at this

/-- The zero fibre is determined by the bits outside a column basis. -/
private theorem oneSecondaryTest_aux_fibre {ι : Type} [Fintype ι]
    (B : Matrix ι (Fin s) (ZMod p)) :
    2 ^ B.rank * (univ.filter fun x : Fin s → Bool ↦
      B.mulVec (fun i ↦ bit (x i)) = 0).card ≤ 2 ^ s := by
  classical
  obtain ⟨J, hl, _, hc⟩ := oneSecondaryTest_aux_basis (p := p) B.col
  rw [← Matrix.rank_eq_finrank_span_cols] at hc
  let V := univ.filter fun x : Fin s → Bool ↦ B.mulVec (fun i ↦ bit (x i)) = 0
  let r (x : V) := fun i : (Jᶜ : Finset (Fin s)) ↦ x.val i
  have inj : Function.Injective r := by
    intro x y h
    let v : Fin s → ZMod p := fun i ↦ bit (x.val i) - bit (y.val i)
    have hv : B.mulVec v = 0 := by
      rw [show v = (fun i ↦ bit (x.val i)) - (fun i ↦ bit (y.val i)) from rfl,
        Matrix.mulVec_sub, (mem_filter.mp x.property).2, (mem_filter.mp y.property).2, sub_self]
    have he (i) (hi : i ∉ J) : x.val i = y.val i := congrFun h ⟨i, mem_compl.mpr hi⟩
    let C' := B.submatrix id (Subtype.val : J → Fin s)
    have hz : C'.mulVec (fun i ↦ v i) = C'.mulVec 0 := by
      rw [Matrix.mulVec_zero, ← hv]
      ext i
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro j hj
        have h' : j ∉ J := fun he' ↦ hj ⟨⟨j, he'⟩, rfl⟩
        simp [v, he j h']
      · exact fun _ ↦ rfl
    have eq := (Matrix.mulVec_injective_iff (M := C')).mpr hl hz
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · have hb : (bit (x.val i) : ZMod p) = bit (y.val i) :=
        sub_eq_zero.mp (congrFun eq ⟨i, hi⟩)
      cases hx : x.val i <;> cases hy : y.val i <;> simp_all only [bit,
        Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero]
    exact he i hi
  have size : V.card ≤ 2 ^ (s - B.rank) := by
    simpa [Fintype.card_fun, card_compl, hc] using Fintype.card_le_of_injective r inj
  refine (Nat.mul_le_mul_left _ size).trans ?_
  rw [← pow_add, Nat.add_sub_of_le (by simpa [hc] using J.card_le_univ)]

/-- Count pairs of a point in the support and a block on which all rows vanish. -/
private theorem oneSecondaryTest_aux_count (B : Matrix (Fin s) (Fin s) (ZMod p))
    (R : Fin n → Finset (Fin s)) (hd : Pairwise fun i j ↦ Disjoint (R i) (R j))
    (hc : ∀ i, (R i).card = dP + 2)
    (hl : ∀ l, LinearIndependent (ZMod p) (fun i : R l ↦ B.row i))
    (V : Finset (Fin s → Bool)) (hv : 2 ^ s ≤ 2 ^ dP * V.card)
    {l : ℕ} (hpos : 0 < l)
    (hw : ∀ x ∈ V, wt (B.mulVec (fun i ↦ bit (x i))) < l) : n < 2 * l := by
  classical
  by_contra! hn
  let C' (j) := B.submatrix (Subtype.val : R j → Fin s) id
  let E (j) (x : Fin s → Bool) := (C' j).mulVec (fun i ↦ bit (x i)) = 0
  have upper (j : Fin n) :
      2 ^ (dP + 2) * (∑ x ∈ V, if E j x then 1 else 0) ≤ 2 ^ s := by
    have hli : LinearIndependent (ZMod p) (C' j).row := hl j
    have h := oneSecondaryTest_aux_fibre (C' j)
    rw [hli.rank_matrix, Fintype.card_coe, hc] at h
    rw [sum_boole, Nat.cast_id]
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card
      (filter_subset_filter _ (subset_univ V)))) h
  have lower (x) (hx : x ∈ V) :
      n ≤ 2 * (∑ j, if E j x then 1 else 0) := by
    let v := B.mulVec (fun i ↦ bit (x i))
    let D := univ.filter fun j ↦ ¬ E j x
    have hD (j : D) : ∃ i ∈ R j, v i ≠ 0 := by
      by_contra! h
      apply (mem_filter.mp j.property).2
      exact funext fun i ↦ h i i.property
    choose f hf he using hD
    have inj : Function.Injective f := by
      intro i j h
      apply Subtype.ext
      by_contra hij
      exact disjoint_left.mp (hd hij) (hf i) (h.symm ▸ hf j)
    have small : D.card < l := by
      have h' := Fintype.card_le_of_injective
        (fun i : D ↦ (⟨f i, he i⟩ : {i | v i ≠ 0}))
        (fun _ _ e ↦ inj (congrArg Subtype.val e))
      rw [Fintype.card_coe, Set.fintypeCard_eq_ncard] at h'
      exact h'.trans_lt (hw x hx)
    have eq : (univ.filter (fun j ↦ E j x)).card + D.card = n := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := univ) (fun j ↦ E j x))
    rw [sum_boole, Nat.cast_id]
    omega
  have tot : 2 ^ (dP + 2) * (V.card * n) ≤ 2 * (n * 2 ^ s) := by
    calc
      _ = 2 ^ (dP + 2) * ∑ _x ∈ V, n := by simp
      _ ≤ 2 ^ (dP + 2) * ∑ x ∈ V, 2 * (∑ j, if E j x then 1 else 0) :=
        Nat.mul_le_mul_left _ (sum_le_sum lower)
      _ = 2 * ∑ j, 2 ^ (dP + 2) * (∑ x ∈ V, if E j x then 1 else 0) := by
        rw [← mul_sum, sum_comm, ← mul_sum, mul_left_comm]
      _ ≤ 2 * ∑ _j : Fin n, 2 ^ s := Nat.mul_le_mul_left _ (sum_le_sum fun j _ ↦ upper j)
      _ = _ := by simp
  have h : 4 * (n * 2 ^ s) ≤ 2 * (n * 2 ^ s) := by
    refine le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hv)) ?_
    rw [pow_add] at tot
    convert tot using 1
    ring
  have : 0 < n * 2 ^ s := Nat.mul_pos (by omega) (by positivity)
  omega

/-- All coordinates seen by vectors of weight at most l are covered by
the supports of a basis chosen from those vectors. -/
private theorem oneSecondaryTest_aux_cover {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : κ → ι → ZMod p) {l : ℕ}
    (hr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) ≤ k)
    (hw : ∀ j, wt (v j) ≤ l) :
    ∃ E : Finset ι, E.card ≤ k * l ∧ ∀ i ∉ E, ∀ j, v j i = 0 := by
  classical
  obtain ⟨J, _, he, hc⟩ := oneSecondaryTest_aux_basis (p := p) v
  let supp (j : κ) := univ.filter fun i ↦ v j i ≠ 0
  refine ⟨J.biUnion supp, ?_, ?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ l) ?_).trans ?_)
    · intro j _
      simpa [supp, wt, Set.ncard_eq_toFinset_card'] using hw j
    · simpa using Nat.mul_le_mul_right l (hc.trans_le hr)
  intro i hi j
  have hv : v j ∈ Submodule.span (ZMod p) (Set.range (fun j : J ↦ v j)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self j)
  refine Submodule.span_induction (p := fun x _ ↦ x i = 0) ?_ rfl ?_ ?_ hv
  · rintro _ ⟨a, rfl⟩
    by_contra h
    exact hi (mem_biUnion.mpr ⟨a, a.property, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- In the column space, take the span of the low-weight outputs. Rows outside
their combined support annihilate that span. A basis among those rows must
cover the remaining diagonal, so one of them has more than 2dP entries. -/
private theorem oneSecondaryTest_aux_large_row {ι : Type} [Fintype ι] {l : ℕ}
    (B : Matrix ι ι (ZMod p)) (hd : ∀ i, B i i ≠ 0) (hr : B.rank ≤ k)
    (hc : k * (l + 2 * dP) < Fintype.card ι) :
    ∃ i, 2 * dP < wt (B.row i) ∧ ∀ x, wt (B.mulVec x) < l → B.mulVec x i = 0 := by
  classical
  let L := {x : ι → ZMod p // wt (B.mulVec x) < l}
  let v (x : L) := B.mulVec x.val
  have hv : Submodule.span (ZMod p) (Set.range v) ≤ LinearMap.range B.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  obtain ⟨E, he, hz⟩ := oneSecondaryTest_aux_cover v (l := l)
    ((Submodule.finrank_mono hv).trans hr) (fun x ↦ x.property.le)
  let F := Eᶜ
  let W := B.submatrix (Subtype.val : F → ι) id
  by_contra! hn
  have small (i : F) : wt (W.row i) ≤ 2 * dP := by
    by_contra! h
    obtain ⟨x, hx, hne⟩ := hn i h
    exact hne (hz i (mem_compl.mp i.property) ⟨x, hx⟩)
  have hw := (B.rank_submatrix_le (Subtype.val : F → ι) id).trans hr
  rw [Matrix.rank_eq_finrank_span_row] at hw
  obtain ⟨D, hd', hD⟩ := oneSecondaryTest_aux_cover W.row hw small
  have sub : F ⊆ D := by
    intro i hi
    by_contra ho
    exact hd i (hD i ho ⟨i, hi⟩)
  have := card_le_card sub
  rw [show F = Eᶜ from rfl, card_compl] at this
  rw [mul_add] at hc
  omega

private theorem oneSecondaryTest_aux_first [Fact q.Prime] (P : TestPolynomial q d s)
    (hP : IsTest dP P) :
    ∃ Q : MvPolynomial (Fin s) (ZMod q), IsTest dP Q ∧ ∀ x, cubeEval Q x = P₀ P x := by
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_pull P
    (fun x : Fin s → Bool ↦ fun i ↦ if i.1.val = 0 then x i.2 else false) (by
      intro i
      by_cases h : i.1.val = 0
      · exact Or.inr ⟨i.2, by simp [h]⟩
      · exact Or.inl ⟨false, by simp [h]⟩)
  refine ⟨Q, ⟨hq.trans hP.1, ?_⟩, he⟩
  rw [← oneSecondaryTest_aux_zero, he]
  simpa only [ite_self, oneSecondaryTest_aux_zero] using hP.2

private theorem oneSecondaryTest_aux_hit [Fact q.Prime] (hne : p ≠ q)
    (I : Finset (Fin s)) (B : Matrix I I (ZMod p)) (i : I)
    (hi : 2 * dP < wt (B.row i)) (Q : MvPolynomial (Fin s) (ZMod q)) (hQ : IsTest dP Q) :
    ∃ x : I → Bool, B.mulVec (fun j ↦ bit (x j)) i ≠ 0 ∧
      cubeEval Q (fun j ↦ if h : j ∈ I then x ⟨j, h⟩ else false) ≠ 0 := by
  classical
  let J := univ.filter fun j ↦ B i j ≠ 0
  have hc : 2 * dP + 1 ≤ J.card := by
    simpa [wt, Set.ncard_eq_toFinset_card', J, Matrix.row] using hi
  let pad (y : Fin J.card → Bool) (j : I) :=
    if h : j ∈ J then y (J.equivFin ⟨j, h⟩) else false
  let F (y : Fin J.card → Bool) (j : Fin s) :=
    if h : j ∈ I then pad y ⟨j, h⟩ else false
  obtain ⟨P, hp, he⟩ := oneSecondaryTest_aux_pull Q F (by
    intro j
    by_cases h : j ∈ I
    · by_cases h' : (⟨j, h⟩ : I) ∈ J
      · exact Or.inr ⟨J.equivFin ⟨⟨j, h⟩, h'⟩, by simp [F, pad, h, h']⟩
      · exact Or.inl ⟨false, by simp [F, pad, h, h']⟩
    exact Or.inl ⟨false, by simp [F, h]⟩)
  have ht : IsTest dP P := by
    refine ⟨hp.trans hQ.1, ?_⟩
    rw [← oneSecondaryTest_aux_zero, he,
      show F (fun _ ↦ false) = (fun _ ↦ false) by ext; simp [F, pad], oneSecondaryTest_aux_zero]
    exact hQ.2
  let a := fun j ↦ B i (J.equivFin.symm j).val
  obtain ⟨y, hy, hy'⟩ := linearForms p q dP _ Fact.out Fact.out hne hc a
    (fun j ↦ (mem_filter.mp (J.equivFin.symm j).property).2) P ht
  refine ⟨pad y, ?_, by rwa [he] at hy'⟩
  apply ne_of_eq_of_ne _ hy
  symm
  apply Fintype.sum_of_injective (fun j ↦ (J.equivFin.symm j).val)
    (Subtype.val_injective.comp J.equivFin.symm.injective)
  · intro j hj
    have out : j ∉ J := fun h ↦ hj ⟨J.equivFin ⟨j, h⟩, by simp⟩
    simp [pad, out, bit]
  · intro j
    simp [pad, a]

private theorem oneSecondaryTest_aux_base [Fact q.Prime] (hne : p ≠ q) :
    Sufficient p q 1 dP (2 * dP + 1) := by
  intro s hs A P hA hP
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_first P hP
  obtain ⟨x, hx, hx'⟩ := linearForms p q dP _ Fact.out Fact.out hne hs
    (fun i ↦ A (fun _ ↦ i)) hA Q hq
  refine ⟨fun _ ↦ x, ?_, ?_⟩
  · apply ne_of_eq_of_ne _ hx
    symm
    let e (i : Fin s) : Fin 1 → Fin s := fun _ ↦ i
    apply Fintype.sum_of_injective e (fun _ _ h ↦ congrFun h 0)
    · intro u hu
      exact (hu ⟨u 0, funext fun j ↦ congrArg u (Subsingleton.elim _ _)⟩).elim
    · intro i
      simp [e]
  · rw [he] at hx'
    simpa [P₀, show ∀ i : Fin 1, i.val = 0 from fun i ↦ by omega] using hx'

/-- The induction step for a single secondary polynomial. -/
private theorem oneSecondaryTest_aux_succ [Fact q.Prime] (hne : p ≠ q) (hd : 1 ≤ d)
    (ih : Sufficient p q d dP (t d dP)) (ht : 0 < t d dP) :
    Sufficient p q (d + 1) dP (t (d + 1) dP) := by
  classical
  intro s hs A P hA hP
  by_contra hn
  have hno (x : Fin s → Bool) :
      ¬ ∃ y : Input (d + 1) s, y 0 = x ∧ A.eval y ≠ 0 ∧ testValue P y ≠ 0 := by
    rintro ⟨y, _, hy, hy'⟩
    exact hn ⟨y, hy, hy'⟩
  let B := firstSlotMatrix A
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_first P hP
  obtain ⟨n, R, hr, hc, hl, hk⟩ := oneSecondaryTest_aux_greedy B (k := dP + 2) (by omega)
  -- Count the vanishing blocks on the support of the first-slot test.
  have hcount : n < 2 * t d dP := by
    let V := univ.filter fun x ↦ cubeEval Q x ≠ 0
    apply oneSecondaryTest_aux_count B R hr hc hl V _ ht
    · intro x hx
      by_contra! h
      exact (mem_filter.mp hx).2
        ((he x).trans (oneSecondaryTest_aux_weight A P hP.1 ih x (hno x) h))
    · have hdens := densityOfNonzeroPoints s dP Q hq.1
        ⟨fun _ ↦ false, by rw [oneSecondaryTest_aux_zero]; exact hq.2⟩
      simpa [V, Set.ncard_eq_toFinset_card'] using hdens
  let I := (univ.biUnion R)ᶜ
  let B' := B.submatrix (Subtype.val : I → Fin s) (Subtype.val : I → Fin s)
  have size : (dP + 2) * (t d dP + 2 * dP) < Fintype.card I := by
    have hu : (univ.biUnion R).card ≤ n * (dP + 2) :=
      card_biUnion_le.trans (by simp [hc])
    rw [Fintype.card_coe, show I = (univ.biUnion R)ᶜ from rfl, card_compl, Fintype.card_fin]
    rw [oneTestThresholdRecurrence _ _ (by omega), Nat.add_sub_cancel] at hs
    rw [Nat.lt_sub_iff_add_lt]
    nlinarith [Nat.mul_le_mul_right (dP + 2) hcount.le]
  have rank : B'.rank ≤ dP + 2 :=
    ((B.submatrix (Subtype.val : I → Fin s) id).rank_submatrix_le id
      (Subtype.val : I → Fin s)).trans hk.le
  have diag (i : I) : B' i i ≠ 0 := by
    simpa [B', B, firstSlotMatrix] using hA i
  obtain ⟨i, hi, hzero⟩ := oneSecondaryTest_aux_large_row B' diag rank size
  obtain ⟨x, hx, hx'⟩ := oneSecondaryTest_aux_hit hne I B' i hi Q hq
  have hw := weightOnRemainder_aux_induction A P hP.1 ih I x (hno _)
    (le_of_not_gt fun h ↦ hx (hzero _ h))
  exact hx' ((he _).trans hw)

private theorem oneSecondaryTest_aux_bound (d dP : ℕ) (hd : 1 ≤ d) :
    2 * dP + 1 ≤ t d dP ∧ t d dP ≤ (8 * (dP + 1)) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp [t]; omega
  | succ d hd ih =>
    rw [oneTestThresholdRecurrence _ _ (by omega), Nat.add_sub_cancel, pow_succ]
    refine ⟨by nlinarith [ih.1], ?_⟩
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih.2)
    nlinarith [Nat.mul_le_mul_left (dP + 2) ih.1]

end

/-- Lemma O.3 (One secondary test). The length t_d(dP) suffices for every d-linear form
with nonzero diagonal and every test of degree at most dP in a different prime
characteristic. Moreover, t_d(dP) ≤ [8(dP + 1)]^d. -/
theorem oneSecondaryTest (p p' d dP : ℕ) (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p')
    (hd : 1 ≤ d) :
    Sufficient p p' d dP (t d dP) ∧ t d dP ≤ (8 * (dP + 1)) ^ d := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact p'.Prime := ⟨hp'⟩
  refine ⟨?_, (oneSecondaryTest_aux_bound d dP hd).2⟩
  induction d, hd using Nat.le_induction with
  | base => exact oneSecondaryTest_aux_base hne
  | succ d hd ih =>
    exact oneSecondaryTest_aux_succ hne hd ih
      (lt_of_lt_of_le (by omega) (oneSecondaryTest_aux_bound d dP hd).1)

/-- Equation (O.2) (Weight on the low-rank remainder). In Step 3 of Lemma O.3, take any
coordinate set I, let B' be the principal submatrix of B on I and extend x by zeros
outside I. If no Boolean input with this first slot passes both A and P, then
wt(B'x) ≥ t_{d−1}(dP) forces P₀ to vanish at the zero extension of x. -/
theorem weightOnRemainder (p p' d dP s : ℕ) [Fact p.Prime] (hp' : p'.Prime)
    (hne : p ≠ p') (hd : 2 ≤ d) (hs : t d dP ≤ s)
    (A : Form p d s) (P : TestPolynomial p' d s)
    (hA : A.NonzeroDiagonal) (hP : IsTest dP P)
    (I : Finset (Fin s)) (x : I → Bool) :
    let B := firstSlotMatrix A
    let B' := B.submatrix (Subtype.val : I → Fin s) (Subtype.val : I → Fin s)
    let xExt (i : Fin s) := if hi : i ∈ I then x ⟨i, hi⟩ else false
    let first : Fin d := ⟨0, Nat.lt_trans Nat.zero_lt_one hd⟩
    (¬ ∃ y : Input d s, y first = xExt ∧ A.eval y ≠ 0 ∧ testValue P y ≠ 0) →
    t (d - 1) dP ≤ wt (B'.mulVec (fun i ↦ bit (x i))) →
    P₀ P xExt = 0 := by
  let : Fact p'.Prime := ⟨hp'⟩
  cases d with
  | zero => omega
  | succ d =>
    have ih := (oneSecondaryTest p p' d dP Fact.out hp' hne (by omega)).1
    exact weightOnRemainder_aux_induction A P hP.1 ih I x

section

variable {m p q d dP s : ℕ}

/-- Encode the active positions by a list padded to dP entries. -/
private theorem nonzeroOnPool_aux_card (T : Finset (Fin m → Fin d → Bool))
    (hT : ∀ θ ∈ T, {c : Fin m × Fin d | θ c.1 c.2 = true}.ncard ≤ dP) :
    T.card ≤ (1 + d * m)^dP := by
  classical
  let decode (w : Fin dP → Option (Fin m × Fin d)) (a : Fin m) (j : Fin d) :=
    decide (∃ i, w i = some (a, j))
  have sub : T ⊆ univ.image decode := by
    intro θ ht
    let V := {c : Fin m × Fin d | θ c.1 c.2 = true}
    have hc : Fintype.card V ≤ Fintype.card (Fin dP) := by
      rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
      exact hT θ ht
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let w := Function.extend e (fun a : V ↦ some a.val) (fun _ ↦ none)
    refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
    funext a j
    apply Bool.eq_iff_iff.mpr
    simp only [decode, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : ∃ z, e z = i
      · obtain ⟨z, rfl⟩ := h
        rw [show w (e z) = some z.val from e.injective.extend_apply _ _ _] at hi
        exact show (a, j) ∈ V from (Option.some.inj hi) ▸ z.property
      · simp [w, h] at hi
    · intro h
      let z : V := ⟨(a, j), h⟩
      exact ⟨e z, e.injective.extend_apply _ _ _⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [mul_comm m d, add_comm]

private theorem nonzeroOnPool_aux_switch (y : Fin m → Input d s) (π : Fin m)
    (z : Input d s) (θ : Fin m → Fin d → Bool) (j : Fin d) (i : Fin s) :
    switchedInput (Function.update y π z) θ j i = true ↔
      (∃ a, a ≠ π ∧ θ a j = true ∧ y a j i = true) ∨ (θ π j = true ∧ z j i = true) := by
  simp only [switchedInput, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, h⟩
    by_cases e : a = π
    · subst a
      exact Or.inr ⟨ha, by simpa using h⟩
    exact Or.inl ⟨a, e, ha, by simpa [e] using h⟩
  · rintro (⟨a, e, ha, h⟩ | ⟨ha, h⟩)
    · exact ⟨a, ha, by simpa [e]⟩
    exact ⟨π, ha, by simpa⟩

private theorem nonzeroOnPool_aux_polynomial [Fact q.Prime] (P : TestPolynomial q d s)
    (y : Fin m → Input d s) (π : Fin m)
    (hprev : ∀ θ : Fin m → Fin d → Bool, (∀ a ≥ π, ∀ j, θ a j = false) →
      testValue P (switchedInput y θ) = eval 0 P)
    (θ : Fin m → Fin d → Bool) (hθ : ∀ a > π, ∀ j, θ a j = false) :
    ∃ H : TestPolynomial q d s, H.totalDegree ≤ P.totalDegree ∧ eval 0 H = eval 0 P ∧
      ∀ z, testValue H z = testValue P (switchedInput (Function.update y π z) θ) := by
  let F (x : Fin d × Fin s → Bool) :=
    Function.uncurry (switchedInput (Function.update y π (Function.curry x)) θ)
  obtain ⟨H, hd, he⟩ := oneSecondaryTest_aux_pull P F (by
    rintro ⟨j, i⟩
    by_cases h : ∃ a, a ≠ π ∧ θ a j = true ∧ y a j i = true
    · exact Or.inl ⟨true, fun x ↦ (nonzeroOnPool_aux_switch _ _ _ _ _ _).mpr (Or.inl h)⟩
    cases ht : θ π j with
    | false =>
      refine Or.inl ⟨false, fun x ↦ ?_⟩
      simp [F, Bool.eq_false_iff, nonzeroOnPool_aux_switch, ht, h]
    | true =>
      refine Or.inr ⟨(j, i), fun x ↦ Bool.eq_iff_iff.mpr ?_⟩
      simp [F, nonzeroOnPool_aux_switch, ht, h])
  have eq (z) : testValue H z = testValue P (switchedInput (Function.update y π z) θ) :=
    he (Function.uncurry z)
  refine ⟨H, hd, ?_, eq⟩
  let θ₀ := fun a j ↦ if a = π then false else θ a j
  have prev := hprev θ₀ (by
    intro a ha j
    rcases ha.eq_or_lt with h | h
    · simp [θ₀, h]
    simp [θ₀, hθ a h j])
  have e : switchedInput (Function.update y π (fun _ _ ↦ false)) θ = switchedInput y θ₀ := by
    funext j i
    apply Bool.eq_iff_iff.mpr
    rw [nonzeroOnPool_aux_switch]
    simp only [Bool.false_eq_true, and_false, or_false, switchedInput, decide_eq_true_eq]
    apply exists_congr
    intro a
    by_cases ha : a = π <;> simp [θ₀, ha]
  rw [← oneSecondaryTest_aux_zero]
  change testValue H (fun _ _ ↦ false) = _
  rw [eq, e, prev]

end

/-- Equation (O.3) (Nonzero value on a pool). In the induction step of Lemma O.4, assume
its data for r ≥ 3, the restriction to s = t b₀, the disjoint pools and the invariant
for the earlier rows. Choose z = (y^{π,1},…,y^{π,d}) on pool π with A(z) nonzero while
preserving Pᵣ(0) on Σπ, the switch settings of weight at most dP through row π. -/
theorem nonzeroOnPool (p r d dP s : ℕ) (hp : p.Prime) (hr : 3 ≤ r) (hd : 1 ≤ d)
    (q : ℕ → ℕ) (hq : ∀ j ∈ Set.Icc 2 r, (q j).Prime ∧ q j ≠ p)
    (hdist : Set.InjOn q (Set.Icc 2 r)) (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 r, IsTest dP (P j)) :
    let m := S q d dP (r - 1)  -- the number t of pools
    let b₀ := t d (barDegree (q r) d dP m)
    s = m * b₀ →
    ∀ B : Fin m → Finset (Fin s), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, (B i).card = b₀) →
    ∀ (π : Fin m) (y : Fin m → Input d s), (∀ a < π, SupportedOn (y a) (B a)) →
    (∀ θ : Fin m → Fin d → Bool, (∀ a ≥ π, ∀ j, θ a j = false) →
      testValue (P r) (switchedInput y θ) = MvPolynomial.eval 0 (P r)) →
    ∃ z : Input d s, SupportedOn z (B π) ∧ A.eval z ≠ 0 ∧
      ∀ θ : Fin m → Fin d → Bool, (∀ a > π, ∀ j, θ a j = false) →
        {c : Fin m × Fin d | θ c.1 c.2 = true}.ncard ≤ dP →
        testValue (P r) (switchedInput (Function.update y π z) θ) = MvPolynomial.eval 0 (P r) := by
  classical
  -- Only the characteristic of the last test enters this choice.
  intro m b₀ _ B _ hsize π y _ prev
  obtain ⟨hprime, hne⟩ := hq r ⟨by omega, le_rfl⟩
  let : Fact (q r).Prime := ⟨hprime⟩
  let T := univ.filter fun θ : Fin m → Fin d → Bool ↦
    (∀ a > π, ∀ j, θ a j = false) ∧ {c : Fin m × Fin d | θ c.1 c.2 = true}.ncard ≤ dP
  have hc : T.card ≤ (1 + d * m)^dP :=
    nonzeroOnPool_aux_card T (fun _ h ↦ (mem_filter.mp h).2.2)
  have ex (θ : T) := nonzeroOnPool_aux_polynomial (P r) y π prev θ.val
    (mem_filter.mp θ.property).2.1
  choose H hdeg hzero he using ex
  -- Each factor is the indicator that the specified setting preserves the value at zero.
  let U (θ : T) := 1 - (H θ - C (eval 0 (P r))) ^ (q r - 1)
  let Q := ∏ θ, U θ
  have hQ : IsTest (barDegree (q r) d dP m) Q := by
    constructor
    · have hdθ (θ : T) : (U θ).totalDegree ≤ (q r - 1) * dP := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
          ((totalDegree_sub_C_le _ _).trans ((hdeg θ).trans (hP r ⟨by omega, le_rfl⟩).1)))
      refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun θ _ ↦ hdθ θ).trans ?_)
      rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, barDegree, mul_comm T.card]
      exact Nat.mul_le_mul_left _ hc
    · have hqpos : q r - 1 ≠ 0 := by have := hprime.two_le; omega
      simp only [Q, U, map_prod, map_sub, map_one, map_pow, eval_C, hzero, sub_self, zero_pow hqpos,
        sub_zero, prod_const_one, ne_eq, one_ne_zero, not_false_eq_true]
  obtain ⟨z, hz, ha, hpass⟩ := oneSecondaryTest_aux_restrict (B π) A Q
    (oneSecondaryTest p (q r) d _ hp hprime hne.symm hd).1
    (hsize π).ge (fun i _ ↦ hA i) hQ
  refine ⟨z, hz, ha, ?_⟩
  intro θ hθ hw
  let a : T := ⟨θ, mem_filter.mpr ⟨mem_univ _, hθ, hw⟩⟩
  rw [← show testValue (H a) z = _ from he a z]
  by_contra hn
  have hz' := ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hn)
  apply hpass
  unfold testValue cubeEval Q
  rw [map_prod]
  refine prod_eq_zero (mem_univ a) ?_
  unfold testValue cubeEval at hz'
  simp only [U, map_sub, map_one, map_pow, eval_C, hz', sub_self]

section
variable {m b p q s d r dP : ℕ}

/-- A polynomial on a coordinate subcube is determined by its values on
the inputs whose weight is at most its degree bound. -/
private theorem secondaryTestsOverSeveralPrimes_aux_low {ι : Type} [Fintype ι] [Fact q.Prime]
    (P : MvPolynomial ι (ZMod q)) (c : ZMod q) (hd : P.totalDegree ≤ dP)
    (D : ι → Prop)
    (hl : ∀ x : ι → Bool, (∀ i, D i → x i = false) →
      {i | x i = true}.ncard ≤ dP → cubeEval P x = c)
    (x₀ : ι → Bool) (h₀ : ∀ i, D i → x₀ i = false) : cubeEval P x₀ = c := by
  classical
  by_contra h
  let V := univ.filter fun x ↦ (∀ i, D i → x i = false) ∧ cubeEval P x ≠ c
  let S (x : ι → Bool) := univ.filter fun i ↦ x i = true
  obtain ⟨x, hx, hmin⟩ := exists_min_image V (fun x ↦ (S x).card)
    ⟨x₀, mem_filter.mpr ⟨mem_univ _, h₀, h⟩⟩
  obtain ⟨hD, hne⟩ := (mem_filter.mp hx).2
  have ht : dP < (S x).card := by
    by_contra! ht
    exact hne (hl x hD (by simpa [Set.ncard_eq_toFinset_card', S] using ht))
  let w (i : ι) (b : Bool) : ZMod q :=
    if b then 1 else if i ∈ S x then -1 else 0
  have van := densityOfNonzeroPoints_aux_cancel (RingHom.id (ZMod q)) (P - C c)
    (fun i b ↦ if i ∈ S x then w i b else if b then 0 else 1)
    (S x) ((totalDegree_sub_C_le _ _).trans_lt (hd.trans_lt ht)) (by
      intro i hi
      simp [w, hi])
  rw [sum_eq_single_of_mem x (mem_univ _)] at van
  · have eq (i) : (if i ∈ S x then w i (x i) else if x i then 0 else 1) = 1 := by
      cases he : x i <;> simp [w, S, he]
    apply hne
    simpa only [eq, prod_const_one, mul_one, RingHom.id_apply, cubeEval, map_sub, eval_C,
      sub_eq_zero] using van
  intro y _ hy
  by_cases sub : S y ⊆ S x
  · have hs : S y ⊂ S x := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨sub, fun e ↦ hy ?_⟩
      funext i
      exact Bool.eq_iff_iff.mpr (by simpa [S] using (show i ∈ S y ↔ i ∈ S x by rw [e]))
    have he : cubeEval P y = c := by
      by_contra he
      apply (card_lt_card hs).not_ge
      apply hmin y
      refine mem_filter.mpr ⟨mem_univ _, ?_, he⟩
      intro i hi
      apply Bool.eq_false_iff.mpr
      intro hiy
      have := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, hiy⟩))).2
      simp [hD i hi] at this
    simp only [cubeEval] at he ⊢
    simp [he]
  · obtain ⟨i, hi, hi'⟩ := not_subset.mp sub
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i)
      (by simp [hi', (mem_filter.mp hi).2]))

private theorem secondaryTestsOverSeveralPrimes_aux_pools (hs : s = m * b) :
    ∃ B : Fin m → Finset (Fin s), Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ i, (B i).card = b := by
  subst s
  let e (i : Fin m) (j : Fin b) := finProdFinEquiv (i, j)
  refine ⟨fun i ↦ univ.image (e i), ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ha
    obtain ⟨v, _, he⟩ := mem_image.mp ha'
    exact hij (congrArg Prod.fst (finProdFinEquiv.injective he.symm))
  intro i
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  exact fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Disjoint supports make each bit a single switch or a constant. -/
private theorem secondaryTestsOverSeveralPrimes_aux_unique
    {B : Fin m → Finset (Fin s)} (hb : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {y : Fin m → Input d s} (hy : ∀ i, SupportedOn (y i) (B i))
    {a a' : Fin m} {j : Fin d} {i : Fin s} (ha : y a j i = true)
    (ha' : y a' j i = true) : a = a' := by
  by_contra h
  exact disjoint_left.mp (hb h) (hy a j i ha) (hy a' j i ha')

private theorem secondaryTestsOverSeveralPrimes_aux_switch [Fact q.Prime]
    {B : Fin m → Finset (Fin s)} (hb : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {y : Fin m → Input d s} (hy : ∀ i, SupportedOn (y i) (B i))
    (P : TestPolynomial q d s) (hP : IsTest dP P) :
    ∃ Q : TestPolynomial q d m, IsTest dP Q ∧ ∀ x : Input d m,
      testValue Q x = testValue P (switchedInput y (fun a j ↦ x j a)) := by
  let F (x : Fin d × Fin m → Bool) :=
    Function.uncurry (switchedInput y (fun a j ↦ x (j, a)))
  obtain ⟨Q, hq, he⟩ := oneSecondaryTest_aux_pull P F (by
    rintro ⟨j, i⟩
    by_cases h : ∃ a, y a j i = true
    · obtain ⟨a, ha⟩ := h
      refine Or.inr ⟨(j, a), fun x ↦ Bool.eq_iff_iff.mpr ?_⟩
      simp only [F, Function.uncurry, switchedInput, decide_eq_true_eq]
      constructor
      · rintro ⟨a', ha', h⟩
        rwa [secondaryTestsOverSeveralPrimes_aux_unique hb hy ha h]
      exact fun h ↦ ⟨a, h, ha⟩
    push Not at h
    exact Or.inl ⟨false, by simp [F, switchedInput, h]⟩)
  refine ⟨Q, ⟨hq.trans hP.1, ?_⟩, fun x ↦ he (Function.uncurry x)⟩
  rw [← oneSecondaryTest_aux_zero, he, show F (fun _ ↦ false) = (fun _ ↦ false) by
    funext i; simp [F, Function.uncurry, switchedInput], oneSecondaryTest_aux_zero]
  exact hP.2

/-- Expand the product of sums in the slots of A. -/
private theorem secondaryTestsOverSeveralPrimes_aux_form
    {B : Fin m → Finset (Fin s)} (hb : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {y : Fin m → Input d s} (hy : ∀ i, SupportedOn (y i) (B i))
    (A : Form p d s) (ha : ∀ i, A.eval (y i) ≠ 0) :
    ∃ A' : Form p d m, A'.NonzeroDiagonal ∧ ∀ x : Input d m,
      A'.eval x = A.eval (switchedInput y (fun a j ↦ x j a)) := by
  refine ⟨fun u ↦ A.eval (fun j ↦ y (u j) j), ha, ?_⟩
  intro x
  have sumBit (j : Fin d) (i : Fin s) :
      bit (switchedInput y (fun a j ↦ x j a) j i) =
        ∑ a, (bit (y a j i) : ZMod p) * bit (x j a) := by
    by_cases h : ∃ a, y a j i = true
    · obtain ⟨a, ha⟩ := h
      have hbit : switchedInput y (fun a j ↦ x j a) j i = x j a := by
        apply Bool.eq_iff_iff.mpr
        simp only [switchedInput, decide_eq_true_eq]
        constructor
        · rintro ⟨b, hb', h⟩
          rwa [secondaryTestsOverSeveralPrimes_aux_unique hb hy ha h]
        exact fun h ↦ ⟨a, h, ha⟩
      rw [hbit, sum_eq_single_of_mem a (mem_univ _)]
      · simp [ha, bit]
      · intro b _ hba
        have h : y b j i ≠ true :=
          fun h ↦ hba (secondaryTestsOverSeveralPrimes_aux_unique hb hy h ha)
        simp [bit, h]
    push Not at h
    simp [bit, switchedInput, h]
  unfold Form.eval
  simp only [sumBit, Fintype.prod_sum, mul_sum, sum_mul, prod_mul_distrib, mul_assoc]
  rw [sum_comm]

private theorem secondaryTestsOverSeveralPrimes_aux_extend [Fact q.Prime]
    {B : Fin m → Finset (Fin s)} (hb : Pairwise fun i j ↦ Disjoint (B i) (B j))
    {y : Fin m → Input d s} (hy : ∀ i, SupportedOn (y i) (B i))
    (P : TestPolynomial q d s) (hP : IsTest dP P) (π : Fin m)
    (hsmall : ∀ θ : Fin m → Fin d → Bool, (∀ a > π, ∀ j, θ a j = false) →
      {c : Fin m × Fin d | θ c.1 c.2 = true}.ncard ≤ dP →
      testValue P (switchedInput y θ) = eval 0 P)
    (θ : Fin m → Fin d → Bool) (hθ : ∀ a > π, ∀ j, θ a j = false) :
    testValue P (switchedInput y θ) = eval 0 P := by
  obtain ⟨Q, hq, he⟩ := secondaryTestsOverSeveralPrimes_aux_switch hb hy P hP
  rw [← he (fun j a ↦ θ a j)]
  apply secondaryTestsOverSeveralPrimes_aux_low Q _ hq.1 (fun c ↦ π < c.2) _
    _ (fun c h ↦ hθ _ h _)
  intro x hx hw
  change testValue Q (Function.curry x) = _
  rw [he]
  apply hsmall
  · exact fun a ha j ↦ hx (j, a) ha
  refine le_trans (Set.ncard_le_ncard_of_injOn Prod.swap (fun _ h ↦ h)
    (Equiv.prodComm _ _).injective.injOn) hw

private theorem secondaryTestsOverSeveralPrimes_aux_recurrence (q : ℕ → ℕ)
    (d dP r : ℕ) (hr : 2 ≤ r) :
    S q d dP (r + 1) = S q d dP r * t d (barDegree (q (r + 1)) d dP (S q d dP r)) := by
  unfold S
  rw [show r + 1 - 2 = r - 2 + 1 by omega, List.range'_concat,
    show 3 + 1 * (r - 2) = r + 1 by omega, List.foldl_append]
  rfl

/-- Choose the rows in order. The switch invariant holds for every setting
supported on the rows chosen so far. -/
private theorem secondaryTestsOverSeveralPrimes_aux_build
    (hp : p.Prime) (hr : 2 ≤ r) (hd : 1 ≤ d) (q : ℕ → ℕ)
    (hq : ∀ j ∈ Set.Icc 2 (r + 1), (q j).Prime ∧ q j ≠ p)
    (hdist : Set.InjOn q (Set.Icc 2 (r + 1)))
    (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 (r + 1), IsTest dP (P j))
    (hs : s = S q d dP (r + 1)) :
    let m := S q d dP r
    ∃ (B : Fin m → Finset (Fin s)) (y : Fin m → Input d s),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ a, SupportedOn (y a) (B a)) ∧ (∀ a, A.eval (y a) ≠ 0) ∧
      ∀ θ, testValue (P (r + 1)) (switchedInput y θ) = eval 0 (P (r + 1)) := by
  intro m
  have hj : r + 1 ∈ Set.Icc 2 (r + 1) := ⟨by omega, le_rfl⟩
  let : Fact (q (r + 1)).Prime := ⟨(hq _ hj).1⟩
  let b := t d (barDegree (q (r + 1)) d dP m)
  have size : s = m * b := hs.trans (secondaryTestsOverSeveralPrimes_aux_recurrence q d dP r hr)
  obtain ⟨B, hb, hc⟩ := secondaryTestsOverSeveralPrimes_aux_pools size
  have step (u : ℕ) (hu : u ≤ m) :
      ∃ y : Fin m → Input d s, (∀ a, SupportedOn (y a) (B a)) ∧
        (∀ a : Fin m, a.val < u → A.eval (y a) ≠ 0) ∧
        ∀ θ : Fin m → Fin d → Bool, (∀ a : Fin m, u ≤ a.val → ∀ j, θ a j = false) →
          testValue (P (r + 1)) (switchedInput y θ) = eval 0 (P (r + 1)) := by
    induction u with
    | zero =>
      refine ⟨fun _ _ _ ↦ false, by simp [SupportedOn], by simp, ?_⟩
      intro θ _
      unfold testValue
      rw [show Function.uncurry (switchedInput (fun _ _ _ ↦ false) θ) = (fun _ ↦ false) by
        funext i; simp [Function.uncurry, switchedInput], oneSecondaryTest_aux_zero]
    | succ u ih =>
      obtain ⟨y, hy, ha, prev⟩ := ih (by omega)
      let π : Fin m := ⟨u, hu⟩
      obtain ⟨z, hz, haz, hsmall⟩ := nonzeroOnPool p (r + 1) d dP s hp (by omega) hd q
        hq hdist A hA P hP size B hb hc π y (fun a _ ↦ hy a) prev
      let y' := Function.update y π z
      have hy' (a) : SupportedOn (y' a) (B a) := by
        by_cases e : a = π
        · subst a
          simpa [y'] using hz
        simpa [y', e] using hy a
      refine ⟨y', hy', ?_, ?_⟩
      · intro a h
        by_cases e : a = π
        · subst a
          simpa [y'] using haz
        have hlt : a.val < u := by
          have : a.val ≠ u := fun he ↦ e (Fin.ext he)
          omega
        simpa [y', e] using ha a hlt
      intro θ hθ
      exact secondaryTestsOverSeveralPrimes_aux_extend hb hy' _ (hP _ hj) π hsmall θ hθ
  obtain ⟨y, hy, ha, he⟩ := step m le_rfl
  exact ⟨B, y, hb, hy, fun a ↦ ha a a.isLt, fun θ ↦ he θ (fun a h ↦ (a.isLt.not_ge h).elim)⟩

private theorem secondaryTestsOverSeveralPrimes_aux_exact
    (hp : p.Prime) (hr : 2 ≤ r) (hd : 1 ≤ d) (q : ℕ → ℕ)
    (hq : ∀ j ∈ Set.Icc 2 r, (q j).Prime ∧ q j ≠ p)
    (hdist : Set.InjOn q (Set.Icc 2 r)) (hs : s = S q d dP r)
    (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 r, IsTest dP (P j)) :
    ∃ x : Input d s, A.eval x ≠ 0 ∧ ∀ j ∈ Set.Icc 2 r, testValue (P j) x ≠ 0 := by
  classical
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    have hj : 2 ∈ Set.Icc 2 2 := ⟨le_rfl, le_rfl⟩
    obtain ⟨x, hx, he⟩ := (oneSecondaryTest p (q 2) d dP hp (hq _ hj).1 (hq _ hj).2.symm hd).1
      s hs.ge A (P 2) hA (hP _ hj)
    refine ⟨x, hx, ?_⟩
    rintro j ⟨hj, hj'⟩
    rwa [le_antisymm hj' hj]
  | succ r hr ih =>
    have sub : Set.Icc 2 r ⊆ Set.Icc 2 (r + 1) := Set.Icc_subset_Icc_right (Nat.le_succ _)
    obtain ⟨B, y, hb, hy, ha, he⟩ :=
      secondaryTestsOverSeveralPrimes_aux_build hp hr hd q hq hdist A hA P hP hs
    obtain ⟨A', ha', he'⟩ := secondaryTestsOverSeveralPrimes_aux_form hb hy A ha
    have test (j) (hj : j ∈ Set.Icc 2 r) := by
      let : Fact (q j).Prime := ⟨(hq j (sub hj)).1⟩
      exact secondaryTestsOverSeveralPrimes_aux_switch hb hy (P j) (hP j (sub hj))
    choose! Q hQ hval using test
    obtain ⟨x, hx, hx'⟩ := ih (fun j hj ↦ hq j (sub hj)) (hdist.mono sub) rfl A' ha' Q hQ
    refine ⟨switchedInput y (fun a j ↦ x j a), by rwa [← he'], ?_⟩
    intro j hj
    by_cases h : j = r + 1
    · subst j
      rw [he]
      exact (hP _ hj).2
    have hj' : j ∈ Set.Icc 2 r := ⟨hj.1, by have := hj.2; omega⟩
    rw [← hval j hj']
    exact hx' j hj'

end

/-- Lemma O.4 (Secondary tests over several primes). Let p, p₂, …, pᵣ be distinct primes
and A a d-linear form over 𝔽ₚ with nonzero diagonal. For 2 ≤ j ≤ r, let Pⱼ be a polynomial
over 𝔽_{pⱼ} of degree at most dP with Pⱼ(0) ≠ 0. At length s ≥ Sᵣ some Boolean input
passes A and every Pⱼ.
Only the indices 2 ≤ j ≤ r of q and P enter the statement, with q j = pⱼ. -/
theorem secondaryTestsOverSeveralPrimes (p r d dP s : ℕ) (hp : p.Prime)
    (hr : 2 ≤ r) (hd : 1 ≤ d) (q : ℕ → ℕ)
    (hq : ∀ j ∈ Set.Icc 2 r, (q j).Prime ∧ q j ≠ p) (hdist : Set.InjOn q (Set.Icc 2 r))
    (hs : S q d dP r ≤ s) (A : Form p d s) (hA : A.NonzeroDiagonal)
    (P : ∀ j, TestPolynomial (q j) d s) (hP : ∀ j ∈ Set.Icc 2 r, IsTest dP (P j)) :
    ∃ x : Input d s, A.eval x ≠ 0 ∧ ∀ j ∈ Set.Icc 2 r, testValue (P j) x ≠ 0 := by
  classical
  obtain ⟨I, _, hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin s))) (by simpa using hs :
    S q d dP r ≤ (univ : Finset (Fin s)).card)
  have test (j) (hj : j ∈ Set.Icc 2 r) := by
    let : Fact (q j).Prime := ⟨(hq j hj).1⟩
    exact oneSecondaryTest_aux_restrict_test I (P j) (hP j hj)
  choose! Q hQ hval using test
  obtain ⟨x, hx, he⟩ := secondaryTestsOverSeveralPrimes_aux_exact hp hr hd q hq hdist hc
    (oneSecondaryTest_aux_sub I A) (fun i ↦ hA _) Q hQ
  refine ⟨fun j ↦ oneSecondaryTest_aux_pad I (x j), by rwa [← oneSecondaryTest_aux_pad_eval], ?_⟩
  intro j hj
  rw [← hval j hj]
  exact he j hj

end GroupOptimization.DeltaModularIP
