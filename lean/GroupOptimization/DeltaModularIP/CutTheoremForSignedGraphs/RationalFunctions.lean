import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RationalFunctionsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

section

open MvPolynomial IsFractionRing

variable [Field K] {M : Set I}

private theorem rationalFunctions_aux_lower {p : MvPolynomial I K} {i : I}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  rw [totalDegree_eq]
  apply (Finset.sup_lt_iff (by
    obtain ⟨m,hm⟩ := support_nonempty.mpr h
    have hm' := mem_support_iff.mp hm
    rw [coeff_pderiv] at hm'
    have hh := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm'))
    rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hh
    change 0 < _
    omega)).mpr
  intro m hm
  have hm' := mem_support_iff.mp hm
  rw [coeff_pderiv] at hm'
  have hh := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm'))
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hh
  rw [Finsupp.card_toMultiset]
  exact hh

private theorem rationalFunctions_aux_reduced {f : Functions I K} {i : I} (h : ¬ Involves f i) :
    pderiv i (num (MvPolynomial I K) f) = 0 ∧
    pderiv i (den (MvPolynomial I K) f).val = 0 := by
  let p := num (MvPolynomial I K) f
  let q := (den (MvPolynomial I K) f).val
  have hn : q ≠ 0 := nonZeroDivisors.ne_zero (den (MvPolynomial I K) f).property
  have he : pderiv i p * q = p * pderiv i q := by
    apply IsFractionRing.injective _ (Functions I K)
    rw [map_mul,map_mul,← sub_eq_zero]
    exact (div_eq_zero_iff.mp (not_not.mp h)).resolve_right
      (pow_ne_zero _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hn))
  have hq : pderiv i q = 0 := by
    have d : q ∣ pderiv i q := (num_den_reduced (MvPolynomial I K) f).symm.dvd_of_dvd_mul_left
      (show q ∣ p * pderiv i q by rw [← he]; exact dvd_mul_left _ _)
    by_contra ha
    exact (rationalFunctions_aux_lower ha).not_ge (totalDegree_le_of_dvd_of_isDomain d ha)
  rw [hq,mul_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_right hn,hq⟩

private theorem rationalFunctions_aux_fixed [CharZero K] {p : MvPolynomial I K}
    (h : ∀ i ∈ M, pderiv i p = 0) :
    atZero M p = algebraMap _ (Functions I K) p ∧
      algebraMap _ (Functions I K) p ∈ IntermediateField.adjoin K (z K '' Mᶜ) := by
  have hm (n : I →₀ ℕ) (hn : n ∈ p.support) (i : I) (hi : i ∈ n.support) : i ∉ M := by
    intro g
    have he := coeff_pderiv (i := i) p (n - Finsupp.single i 1)
    rw [h i g,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)] at he
    have inc (m : ℕ) : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_ne_zero (mem_support_iff.mp hn) (inc _)) he.symm
  let F := IntermediateField.adjoin K (z K '' Mᶜ)
  have hc (a : K) : algebraMap (MvPolynomial I K) (Functions I K) (C a) =
      algebraMap K (Functions I K) a := (IsScalarTower.algebraMap_apply K (MvPolynomial I K) _ a).symm
  nth_rw 1 2 3 [p.as_sum]
  simp only [map_sum,monomial_eq,Finsupp.prod,map_mul,map_prod,map_pow,hc]
  constructor
  · apply Finset.sum_congr rfl
    intro n hn
    rw [atZero,eval₂Hom_C]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [eval₂Hom_X',ite_eq_right (hm n hn i hi)]
    rfl
  apply F.sum_mem
  intro n hn
  refine F.mul_mem (F.algebraMap_mem _) (F.prod_mem fun i hi ↦ pow_mem ?_ _)
  exact IntermediateField.subset_adjoin K _ (Set.mem_image_of_mem _ (hm n hn i hi))

private theorem rationalFunctions_aux_deriv (i : M) (p : MvPolynomial I K) :
    MvPowerSeries.pderiv i (asSeries M p) = asSeries M (pderiv i.val p) := by
  have dx (j : I) : MvPowerSeries.pderiv i (asSeries M (X j : MvPolynomial I K)) =
      asSeries M (pderiv i.val (X j)) := by
    by_cases e : j = i.val
    · subst j
      simp [asSeries,i.property]
    rw [pderiv_X_of_ne e,map_zero,asSeries,eval₂Hom_X']
    split
    · exact MvPowerSeries.pderiv_X_of_ne (fun h ↦ e (congrArg Subtype.val h))
    exact MvPowerSeries.pderiv_C
  induction p using MvPolynomial.induction_on with
  | C a => simp [asSeries]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a j ha =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,ha,dx]

private theorem rationalFunctions_aux_inj [CharZero K] (M : Set I)
    (p : MvPolynomial I K) (h : asSeries M p = 0) : p = 0 := by
  have hd (i : I) (hi : i ∈ M) : pderiv i p = 0 := by
    by_contra hn
    apply hn
    apply rationalFunctions_aux_inj M (pderiv i p)
    rw [← rationalFunctions_aux_deriv (M := M) ⟨i,hi⟩,h,map_zero]
  exact IsFractionRing.to_map_eq_zero_iff.mp
    ((rationalFunctions_aux_fixed hd).1.symm.trans (rationalFunctions_aux_constant M (by rw [h,map_zero])))
termination_by p.totalDegree
decreasing_by exact rationalFunctions_aux_lower hn

private def rationalFunctions_aux_ring (M : Set I) (K : Type) [Field K] :
    Subring (Functions I K) where
  carrier := {f | RegularAt M f}
  zero_mem' := (rationalFunctions_aux_rel_spec (rationalFunctions_aux_zero _)).1
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' h k := (rationalFunctions_aux_rel_spec (rationalFunctions_aux_add
    (rationalFunctions_aux_toRel h) (rationalFunctions_aux_toRel k))).1
  mul_mem' h k := (rationalFunctions_aux_rel_spec (rationalFunctions_aux_mul
    (rationalFunctions_aux_toRel h) (rationalFunctions_aux_toRel k))).1
  neg_mem' h := (rationalFunctions_aux_rel_spec
    (rationalFunctions_aux_neg (rationalFunctions_aux_toRel h))).1

private theorem rationalFunctions_aux_nonzero {q : MvPolynomial I K} (hq : atZero M q ≠ 0) :
    asSeries M q ≠ 0 := fun e ↦ hq (rationalFunctions_aux_constant M (by rw [e,map_zero]))

private def rationalFunctions_aux_expand (M : Set I) (K : Type) [Field K] :
    rationalFunctions_aux_ring M K →+* Series M K where
  toFun f := expansion M f.val
  map_zero' := by
    simpa using rationalFunctions_aux_polynomial M (0 : MvPolynomial I K)
  map_one' := by
    simpa using rationalFunctions_aux_polynomial M (1 : MvPolynomial I K)
  map_add' x y := by
    change expansion M (x.val + y.val) = expansion M x.val + expansion M y.val
    obtain ⟨p,q,hq,hx⟩ := (show RegularAt M x.val from x.property)
    obtain ⟨a,b,hb,hy⟩ := (show RegularAt M y.val from y.property)
    have h : atZero M (q*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hb
    apply mul_right_cancel₀ (rationalFunctions_aux_nonzero h)
    rw [rationalFunctions_aux_cross (p := p*b+q*a) h (by
      rw [hx,hy,div_add_div _ _ (rationalFunctions_aux_ne hq) (rationalFunctions_aux_ne hb)]
      simp only [map_add,map_mul]),map_add,map_mul,map_mul,map_mul,add_mul,← mul_assoc,
      rationalFunctions_aux_cross hq hx,mul_left_comm (expansion M y.val),
      rationalFunctions_aux_cross hb hy]
  map_mul' x y := by
    change expansion M (x.val * y.val) = expansion M x.val * expansion M y.val
    obtain ⟨p,q,hq,hx⟩ := (show RegularAt M x.val from x.property)
    obtain ⟨a,b,hb,hy⟩ := (show RegularAt M y.val from y.property)
    have h : atZero M (q*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hb
    apply mul_right_cancel₀ (rationalFunctions_aux_nonzero h)
    rw [rationalFunctions_aux_cross (p := p*a) h (by rw [hx,hy,div_mul_div_comm,map_mul,map_mul]),
      map_mul,map_mul,mul_mul_mul_comm (expansion M x.val),rationalFunctions_aux_cross hq hx,
      rationalFunctions_aux_cross hb hy]

private theorem rationalFunctions_aux_injective [CharZero K] (M : Set I) :
    Function.Injective (rationalFunctions_aux_expand M K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  obtain ⟨p,q,hq,hf⟩ := (show RegularAt M f.val from f.property)
  have g := rationalFunctions_aux_cross hq hf
  change expansion M f.val = 0 at h
  rw [h,zero_mul] at g
  apply Subtype.ext
  rw [hf,rationalFunctions_aux_inj M p g.symm,map_zero,zero_div]
  rfl

private theorem rationalFunctions_aux_rule {f : Functions I K} (h : RegularAt M f) (i : M) :
    RegularAt M (diff i.val f) ∧
      expansion M (diff i.val f) = MvPowerSeries.pderiv i (expansion M f) := by
  let p := num (MvPolynomial I K) f
  let q := (den (MvPolynomial I K) f).val
  let d := pderiv i.val (R := K)
  let a := d p * q - p * d q
  have hq : atZero M q ≠ 0 := rationalFunctions_aux_den h
  have hp : atZero M (q^2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hq
  have e : diff i.val f = algebraMap _ (Functions I K) a / algebraMap _ (Functions I K) (q^2) := by
    unfold a
    rw [map_sub,map_mul,map_mul,map_pow]
    rfl
  refine ⟨⟨a,q^2,hp,e⟩,?_⟩
  have hf : expansion M f * asSeries M q = asSeries M p :=
    rationalFunctions_aux_cross hq (mk'_num_den' _ f).symm
  have he := congrArg (MvPowerSeries.pderiv i) hf
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,rationalFunctions_aux_deriv,
    rationalFunctions_aux_deriv] at he
  apply mul_right_cancel₀ (rationalFunctions_aux_nonzero hp)
  rw [rationalFunctions_aux_cross hp e,map_pow]
  dsimp only [a,d]
  rw [map_sub,map_mul,map_mul,← he,← hf]
  ring

private theorem rationalFunctions_aux_adjoin [CharZero K] (f : Functions I K)
    (h : ∀ i ∈ M, ¬ Involves f i) :
    f ∈ IntermediateField.adjoin K (z K '' Mᶜ) ∧ RegularAt M f ∧ ζ M f = f := by
  obtain ⟨hp,ap⟩ := rationalFunctions_aux_fixed fun i hi ↦ (rationalFunctions_aux_reduced (h i hi)).1
  obtain ⟨hq,aq⟩ := rationalFunctions_aux_fixed fun i hi ↦ (rationalFunctions_aux_reduced (h i hi)).2
  refine ⟨?_,⟨_,_,?_,(mk'_num_den' (MvPolynomial I K) f).symm⟩,?_⟩
  · simpa only [mk'_num_den'] using (IntermediateField.adjoin K (z K '' Mᶜ)).div_mem ap aq
  · rw [hq]
    exact IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero (den _ f).property)
  rw [ζ,hp,hq,mk'_num_den']

end

/-- Lemma I.6 (Rational functions). Vanishing partials leave exactly the
rational functions in the remaining variables, fixed by substitution. Regular
functions expand injectively as series, compatibly with partial derivatives. -/
theorem rationalFunctions [Field K] [CharZero K] [Fintype I] (M : Set I) :
    (∀ f : Functions I K, (∀ i ∈ M, ¬ Involves f i) →
      f ∈ IntermediateField.adjoin K (z K '' Mᶜ) ∧ RegularAt M f ∧ ζ M f = f) ∧
    (∀ f : Functions I K, (∀ i, ¬ Involves f i) → ∃ a : K, algebraMap K _ a = f) ∧
    (∃ L : Subfield (Functions I K), ∀ f, f ∈ L ↔ ∀ i ∈ M, ¬ Involves f i) ∧
    (∃ 𝔒 : Subring (Functions I K), (∀ f, f ∈ 𝔒 ↔ RegularAt M f) ∧
      ∃ expand : 𝔒 →+* Series M K, Function.Injective expand ∧
        (∀ f, expand f = expansion M f.val) ∧
        ∀ (f : 𝔒) (i : M), diff i.val f.val ∈ 𝔒 ∧
          expansion M (diff i.val f.val) = MvPowerSeries.pderiv i (expand f) ∧
          (¬ Occurs (expand f) i → ¬ Involves f.val i.val)) := by
  refine ⟨rationalFunctions_aux_adjoin,?_,?_,?_⟩
  · intro f hf
    have mem := (rationalFunctions_aux_adjoin (M := Set.univ) f (fun i _ ↦ hf i)).1
    rw [Set.compl_univ,Set.image_empty,IntermediateField.adjoin_empty] at mem
    exact IntermediateField.mem_bot.mp mem
  · choose d hd using fun i : I ↦ rationalFunctions_aux_diff (K := K) i
    let L : Subfield (Functions I K) := {
      carrier := {f | ∀ i ∈ M, d i f = 0}
      zero_mem' := fun i _ ↦ map_zero _
      one_mem' := fun i _ ↦ by simp
      add_mem' := fun ha hb i hi ↦ by rw [map_add,ha i hi,hb i hi,add_zero]
      neg_mem' := fun ha i hi ↦ by rw [map_neg,ha i hi,neg_zero]
      mul_mem' := fun ha hb i hi ↦ by rw [Derivation.leibniz,ha i hi,hb i hi,smul_zero,smul_zero,add_zero]
      inv_mem' := fun _ ha i hi ↦ by rw [Derivation.leibniz_inv,ha i hi,smul_zero] }
    refine ⟨L,fun f ↦ ?_⟩
    change (∀ i ∈ M, d i f = 0) ↔ _
    simp only [Involves,not_ne_iff,fun i ↦ (hd i).1]
  refine ⟨rationalFunctions_aux_ring M K,fun _ ↦ Iff.rfl,rationalFunctions_aux_expand M K,
    rationalFunctions_aux_injective M,fun _ ↦ rfl,?_⟩
  intro f i
  obtain ⟨reg,eq⟩ := rationalFunctions_aux_rule (show RegularAt M f.val from f.property) i
  refine ⟨reg,eq,fun hn ↦ ?_⟩
  have zero : MvPowerSeries.pderiv i (expansion M f.val) = 0 := by
    ext n
    rw [MvPowerSeries.coeff_pderiv,map_zero]
    have h : MvPowerSeries.coeff (n + Finsupp.single i 1) (expansion M f.val) = 0 := by
      by_contra he
      exact hn ⟨_,he,by simp⟩
    rw [h,zero_mul]
  have h := rationalFunctions_aux_injective (K := K) M
    (a₁ := ⟨diff i.val f.val,reg⟩) (a₂ := 0) (by rw [map_zero]; exact eq.trans zero)
  exact not_not.mpr (congrArg Subtype.val h)

end GroupOptimization.DeltaModularIP.Cut
end
