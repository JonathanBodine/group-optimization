import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.OnePolynomialTest

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles
open private lowMembershipTest from GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube

private theorem groupEquationsAsPolynomialTests_aux_digits {p : ℕ} [Fact p.Prime] (n i : ℕ) :
    (↑(n.choose (p ^ i)) : ZMod p) = ↑(n / p ^ i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n) (k := p ^ (i+1)) (p := p)
    rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,
      Nat.choose_zero_right, one_mul] at h
    rw [pow_succ', (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, ih, Nat.div_div_eq_div_mul]

private theorem groupEquationsAsPolynomialTests_aux_sum {p : ℕ} [Fact p.Prime] (n e : ℕ) :
    (∑ i : Fin e, (↑(n.choose (p ^ i.val)) : ZMod p).val * p ^ i.val) =
      n % p ^ e := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (↑(n.choose (p ^ i)) : ZMod p).val * p ^ i)]
  induction e with
  | zero => simp [Nat.mod_one]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, groupEquationsAsPolynomialTests_aux_digits,
      ZMod.val_natCast, pow_succ, Nat.mod_mul, mul_comm _ (p ^ e)]

open MvPolynomial in
private theorem groupEquationsAsPolynomialTests_aux_choose {E : Type} [DecidableEq E]
    {p n t : ℕ} [Fact p.Prime] (P : Fin n → MvPolynomial E (ZMod p))
    (hd : ∀ j, (P j).totalDegree ≤ t) (k : ℕ) :
    ∃ Q : MvPolynomial E (ZMod p), Q.totalDegree ≤ t * k ∧
      ∀ (S : Finset E) (F : Finset (Fin n)), (∀ j, test (P j) S = if j ∈ F then 1 else 0) →
        test Q S = ↑(F.card.choose k) := by
  let U := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  refine ⟨∑ A ∈ U, ∏ j ∈ A, P j, totalDegree_finsetSum_le ?_, ?_⟩
  · intro A hA
    refine (totalDegree_finsetProd A P).trans ((Finset.sum_le_sum fun j _ ↦ hd j).trans ?_)
    simp [(Finset.mem_powersetCard.mp hA).2, mul_comm]
  · intro S F h
    have filt : U.filter (· ⊆ F) = Finset.powersetCard k F := by
      ext A
      simp [U, Finset.mem_powersetCard, and_comm]
    have he (A : Finset (Fin n)) : (∏ j ∈ A, test (P j) S) = if A ⊆ F then 1 else 0 := by
      split
      next ha => exact Finset.prod_eq_one fun j hj ↦ by rw [h, ite_eq_left (ha hj)]
      next ha =>
        obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp ha
        exact Finset.prod_eq_zero hj (by rw [h, ite_eq_right hj'])
    unfold test at *
    rw [map_sum]
    simp_rw [map_prod, he]
    rw [← Finset.sum_filter, filt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

open MvPolynomial in
private theorem groupEquationsAsPolynomialTests_aux_indicator {E G : Type} [DecidableEq E]
    [Fintype G] [AddCommGroup G] (L : Finset (Finset E)) (ρ : G) {n t : ℕ}
    (term : Fin n → Finset E → G) (p : ℕ) (hp : p.Prime)
    (hind : ∀ j θ, ∃ P : MvPolynomial E (ZMod p), P.totalDegree ≤ t ∧
      ∀ S ∈ L, test P S = if term j S = θ then 1 else 0)
    (e b : ℕ) (hb : p ^ e * b = Fintype.card G) :
    ∃ I : MvPolynomial E (ZMod p), I.totalDegree ≤ t * Fintype.card G * (p ^ e - 1) ∧
      ∀ S ∈ L, test I S = if b • ((∑ j, term j S) - ρ) = 0 then 1 else 0 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  choose P hd he using hind
  let F (S : Finset E) (θ : G) := Finset.univ.filter fun j ↦ term j S = θ
  let digits (S : Finset E) (θ : G) (i : Fin e) : ZMod p :=
    ↑((F S θ).card.choose (p ^ i.val))
  have pick (θ : G) (i : Fin e) : ∃ Q : MvPolynomial E (ZMod p),
      Q.totalDegree ≤ t * p ^ i.val ∧ ∀ S ∈ L, test Q S = digits S θ i := by
    obtain ⟨Q, hQ, hval⟩ := groupEquationsAsPolynomialTests_aux_choose
      (fun j ↦ P j θ) (fun j ↦ hd j θ) (p ^ i.val)
    exact ⟨Q, hQ, fun S hS ↦ hval S (F S θ) (fun j ↦ by simp [F, he j θ S hS])⟩
  choose Q hQ hval using pick
  let readDigits (a : G → Fin e → ZMod p) := ∑ θ : G, (∑ i, (a θ i).val * p ^ i.val) • θ
  have readS (S) : b • readDigits (digits S) = b • ∑ j, term j S := by
    have eq : ∑ j, term j S = ∑ θ : G, (F S θ).card • θ := by
      rw [← Finset.sum_fiberwise Finset.univ (fun j ↦ term j S) (fun j ↦ term j S)]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      exact (Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2).trans
        (Finset.sum_const _)
    unfold readDigits
    rw [eq, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    unfold digits
    rw [groupEquationsAsPolynomialTests_aux_sum]
    generalize (F S θ).card = a
    conv_rhs => rw [← Nat.mod_add_div a (p ^ e)]
    rw [add_smul, smul_add, mul_comm (p ^ e), mul_smul, smul_comm b (a / p ^ e),
      smul_comm b (p ^ e), ← mul_smul (p ^ e) b, hb, card_nsmul_eq_zero, smul_zero, add_zero]
  let good := Finset.univ.filter fun a : G → Fin e → ZMod p ↦ b • (readDigits a - ρ) = 0
  let fac (a : G → Fin e → ZMod p) θ i := 1 - (Q θ i - C (a θ i)) ^ (p-1)
  refine ⟨∑ a ∈ good, ∏ θ, ∏ i, fac a θ i, totalDegree_finsetSum_le ?_, ?_⟩
  · intro a _
    have row (θ : G) : (∏ i, fac a θ i).totalDegree ≤ t * (p^e - 1) := by
      refine (totalDegree_finsetProd _ _).trans (le_trans (b :=
        ∑ i : Fin e, (p-1) * (t * p ^ i.val)) ?_ ?_)
      · refine Finset.sum_le_sum fun i _ ↦ (totalDegree_sub _ _).trans (max_le (by simp) ?_)
        refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
        exact (totalDegree_sub _ _).trans (max_le (hQ θ i) (by simp))
      rw [← Finset.mul_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (p ^ ·)]
      have eg := geom_sum_mul_add (p-1) e
      rw [Nat.sub_add_cancel hp.one_lt.le] at eg
      rw [mul_left_comm, mul_comm (p-1), show (∑ i ∈ Finset.range e, p ^ i) * (p-1) =
        p ^ e - 1 by omega]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun θ _ ↦ row θ).trans ?_)
    simp [mul_assoc, mul_left_comm]
  · intro S hS
    have hf (a : G → Fin e → ZMod p) θ i :
        test (fac a θ i) S = if digits S θ i = a θ i then 1 else 0 := by
      have ev : test (fac a θ i) S = 1 - (test (Q θ i) S - a θ i) ^ (p-1) := by
        simp [test, fac]
      rw [ev, hval θ i S hS]
      split
      next h => rw [h, sub_self, zero_pow (by have := hp.one_lt; omega), sub_zero]
      next h => rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]
    have eval (a : G → Fin e → ZMod p) : test (∏ θ, ∏ i, fac a θ i) S =
        if digits S = a then 1 else 0 := by
      unfold test at hf ⊢
      simp only [map_prod, hf, Finset.prod_boole, Finset.mem_univ, forall_const, _root_.funext_iff]
    unfold test at eval ⊢
    rw [map_sum]
    simp_rw [eval]
    rw [Finset.sum_ite_eq]
    simp [good, smul_sub, readS]

/-- Lemma 14.3 (Group equations as polynomial tests). For each prime power pᵉ exactly dividing
|G| there is a Boolean test of degree at most t|G|(pᵉ−1). All tests pass exactly when γ = ρ.
The proof constructs each test by checking equality in the corresponding primary component.
If γ(∅) = ρ and 𝔉(S) ≤ 0 whenever γ(S) = ρ, then τ = 0 for |G| = 1 and
τ ≤ t|G|(pᵉ−1) for |G| = pᵉ. -/
theorem groupEquationsAsPolynomialTests {E G : Type} [Fintype E] [DecidableEq E]
    [Fintype G] [AddCommGroup G] (L : Finset (Finset E)) (𝔉 : Finset E → ℝ)
    (h : PositiveSets L 𝔉) (ρ : G) (n t : ℕ) (term : Fin n → Finset E → G)
    (hind : ∀ j θ, ∀ p : ℕ, p.Prime → p ∣ Fintype.card G →
      ∃ P : MvPolynomial E (ZMod p), P.totalDegree ≤ t ∧
        ∀ S ∈ L, test P S = if term j S = θ then 1 else 0) :
    let γ := fun S ↦ ∑ j, term j S
    let m := Fintype.card G
    GroupTests L γ ρ t ∧
    (γ ∅ = ρ → (∀ S ∈ L, γ S = ρ → 𝔉 S ≤ 0) →
      (m = 1 → τ L 𝔉 = 0) ∧
      ∀ p e : ℕ, p.Prime → 0 < e → m = p ^ e → τ L 𝔉 ≤ t * m * (p ^ e - 1)) := by
  classical
  intro γ m
  let primes := {p : ℕ // p.Prime ∧ p ∣ m}
  let b (p : ℕ) := m / p ^ m.factorization p
  have pick (p : primes) : ∃ I : MvPolynomial E (ZMod p.val),
      I.totalDegree ≤ t * m * (p.val ^ m.factorization p.val - 1) ∧
      ∀ S ∈ L, test I S = if b p.val • (γ S - ρ) = 0 then 1 else 0 :=
    groupEquationsAsPolynomialTests_aux_indicator L ρ term p.val p.property.1
      (fun j θ ↦ hind j θ _ p.property.1 p.property.2) _ _ (Nat.ordProj_mul_ordCompl_eq_self m p.val)
  choose I hd he using pick
  refine ⟨⟨I, fun p ↦ ⟨hd p, ?_⟩, ?_⟩, ?_⟩
  · intro S hS
    rw [he p S hS]
    split <;> simp
  · intro S hS
    constructor
    · intro h p
      rw [he p S hS, h, sub_self, smul_zero, ite_eq_left rfl]
    intro htest
    by_contra hne
    have ha : addOrderOf (γ S - ρ) ≠ 1 := by
      intro ha
      have hz := addOrderOf_nsmul_eq_zero (γ S - ρ)
      rw [ha, one_smul] at hz
      exact hne (sub_eq_zero.mp hz)
    obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd ha
    let q : primes := ⟨p, hp, hdiv.trans addOrderOf_dvd_card⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : b p • (γ S - ρ) = 0 := by
      by_contra ne
      have w := (he q S hS).symm.trans (htest q)
      exact (zero_ne_one : (0 : ZMod p) ≠ 1) ((ite_eq_right ne).symm.trans w)
    exact Nat.not_dvd_ordCompl hp Fintype.card_ne_zero
      (hdiv.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn))
  · intro h₀ hn
    constructor
    · intro hm
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      refine ⟨∅, rfl, ?_⟩
      intro S hS hpos
      have sub := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card G ≤ 1 from hm.le)
      exact (hpos.not_ge (hn S hS (sub.elim _ _))).elim
    intro p e hp hpos hm
    let _ : Fact p.Prime := ⟨hp⟩
    let q : primes := ⟨p, hp, hm.symm ▸ dvd_pow_self p hpos.ne'⟩
    have hb : b p = 1 := by
      unfold b
      rw [hm, Nat.ordCompl_self_pow hp]
    have dg := hd q
    change (I q).totalDegree ≤ t * m * (p ^ m.factorization p - 1) at dg
    rw [show m.factorization p = e by rw [hm, Nat.factorization_pow_self hp]] at dg
    refine ((onePolynomialTest L 𝔉 h).1 (K := ZMod p) (I q) ?_ ?_).trans dg
    · have emptyL : ∅ ∈ L := by
        obtain ⟨_,emptyL,_,_⟩ := h
        exact emptyL
      rw [he q ∅ emptyL, h₀, sub_self, smul_zero, ite_eq_left rfl]
      exact (one_ne_zero : (1 : ZMod p) ≠ 0)
    · intro S hS hs
      rw [he q S hS, ite_eq_right]
      change b p • (γ S - ρ) ≠ 0
      rw [hb, one_smul, sub_ne_zero]
      exact fun eq ↦ hs.not_ge (hn S hS eq)

end GroupOptimization.DeltaModularIP
end
