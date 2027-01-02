import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow

section

variable [Field K] {M : Set I}

open IsFractionRing

theorem rationalFunctions_aux_ne {p : MvPolynomial I K} (h : atZero M p ≠ 0) :
    algebraMap _ (Functions I K) p ≠ 0 :=
  fun e ↦ h (by rw [IsFractionRing.injective _ (Functions I K) (e.trans (map_zero _).symm),map_zero])

private theorem rationalFunctions_aux_fraction {p q : MvPolynomial I K} {f : Functions I K}
    (hq : atZero M q ≠ 0)
    (hf : f = algebraMap _ (Functions I K) p / algebraMap _ (Functions I K) q) :
    let A := MvPolynomial I K
    num A f * q = p * (den A f).val ∧ (den A f).val ∣ q ∧ atZero M (den A f).val ≠ 0 := by
  let A := MvPolynomial I K
  have hd : algebraMap A (Functions I K) (den A f).val ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero (den A f).property)
  have he : num A f * q = p * (den A f).val := by
    apply IsFractionRing.injective A (Functions I K)
    rw [map_mul,map_mul,← div_eq_div_iff hd (rationalFunctions_aux_ne hq),mk'_num_den',hf]
  have dvd := (num_den_reduced A f).symm.dvd_of_dvd_mul_left
    (show (den A f).val ∣ num A f * q by rw [he]; exact dvd_mul_left _ _)
  refine ⟨he,dvd,fun hz ↦ hq ?_⟩
  obtain ⟨a,rfl⟩ := dvd
  rw [map_mul,hz,zero_mul]

theorem rationalFunctions_aux_value {p q : MvPolynomial I K} {f : Functions I K}
    (hq : atZero M q ≠ 0)
    (hf : f = algebraMap _ (Functions I K) p / algebraMap _ (Functions I K) q) :
    ζ M f = atZero M p / atZero M q := by
  obtain ⟨he,_,hd⟩ := rationalFunctions_aux_fraction hq hf
  exact (div_eq_div_iff hd hq).mpr (by rw [← map_mul,← map_mul,he])

def rationalFunctions_aux_rel (M : Set I) (f g : Functions I K) : Prop :=
  ∃ p q : MvPolynomial I K, atZero M q ≠ 0 ∧
    f = algebraMap _ (Functions I K) p / algebraMap _ (Functions I K) q ∧
    g = atZero M p / atZero M q

theorem rationalFunctions_aux_rel_spec {f g : Functions I K}
    (h : rationalFunctions_aux_rel M f g) : RegularAt M f ∧ ζ M f = g := by
  obtain ⟨p,q,hq,hf,hg⟩ := h
  exact ⟨⟨p,q,hq,hf⟩,(rationalFunctions_aux_value hq hf).trans hg.symm⟩

theorem rationalFunctions_aux_poly (M : Set I) (p : MvPolynomial I K) :
    rationalFunctions_aux_rel M (algebraMap _ (Functions I K) p) (atZero M p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem rationalFunctions_aux_const (M : Set I) (a : K) :
    rationalFunctions_aux_rel M (algebraMap K _ a) (algebraMap K (Functions I K) a) := by
  have h := rationalFunctions_aux_poly M (MvPolynomial.C a)
  rw [show algebraMap (MvPolynomial I K) (Functions I K) (MvPolynomial.C a) =
    algebraMap K (Functions I K) a from (IsScalarTower.algebraMap_apply K (MvPolynomial I K) _ a).symm] at h
  simpa [atZero] using h

theorem rationalFunctions_aux_zero (M : Set I) :
    rationalFunctions_aux_rel M (0 : Functions I K) 0 := by
  simpa using rationalFunctions_aux_poly M (0 : MvPolynomial I K)

theorem rationalFunctions_aux_neg {f g : Functions I K}
    (h : rationalFunctions_aux_rel M f g) : rationalFunctions_aux_rel M (-f) (-g) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  exact ⟨-p,q,hq,by rw [map_neg,neg_div],by rw [map_neg,neg_div]⟩

theorem rationalFunctions_aux_mul {a b d e : Functions I K}
    (h : rationalFunctions_aux_rel M a b) (k : rationalFunctions_aux_rel M d e) :
    rationalFunctions_aux_rel M (a*d) (b*e) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  obtain ⟨r,t,ht,rfl,rfl⟩ := k
  exact ⟨p*r,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem rationalFunctions_aux_add {a b d e : Functions I K}
    (h : rationalFunctions_aux_rel M a b) (k : rationalFunctions_aux_rel M d e) :
    rationalFunctions_aux_rel M (a+d) (b+e) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  obtain ⟨r,t,ht,rfl,rfl⟩ := k
  refine ⟨p*t+q*r,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · rw [div_add_div _ _ (rationalFunctions_aux_ne hq) (rationalFunctions_aux_ne ht),map_add,
      map_mul,map_mul,map_mul]
  · rw [div_add_div _ _ hq ht,map_add,map_mul,map_mul,map_mul]

theorem rationalFunctions_aux_inv {a b : Functions I K}
    (h : rationalFunctions_aux_rel M a b) (hb : b ≠ 0) :
    rationalFunctions_aux_rel M a⁻¹ b⁻¹ := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := h
  exact ⟨q,p,fun e ↦ hb (by rw [e,zero_div]),inv_div ..,inv_div ..⟩

theorem rationalFunctions_aux_lift {a b : Functions I K}
    (h : rationalFunctions_aux_rel M a b) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hb ((rationalFunctions_aux_rel_spec h).2.symm.trans
    (rationalFunctions_aux_rel_spec (rationalFunctions_aux_zero M)).2)

def rationalFunctions_aux_graph (M : Set I) (K : Type) [Field K] :
    Subring (Functions I K × Functions I K) where
  carrier := {x | rationalFunctions_aux_rel M x.1 x.2}
  zero_mem' := rationalFunctions_aux_zero M
  one_mem' := by
    change rationalFunctions_aux_rel M (1 : Functions I K) 1
    simpa using rationalFunctions_aux_poly M (1 : MvPolynomial I K)
  add_mem' := rationalFunctions_aux_add
  neg_mem' := rationalFunctions_aux_neg
  mul_mem' := rationalFunctions_aux_mul

end
open private extendDerivation from GroupOptimization.EP.CharacterCut

section

open MvPolynomial IsFractionRing

variable [Field K] {M : Set I}

theorem rationalFunctions_aux_constant (M : Set I) {p : MvPolynomial I K}
    (h : MvPowerSeries.constantCoeff (asSeries M p) = 0) : atZero M p = 0 := by
  let j : ↥(Mᶜ) → I := Subtype.val
  let g := (algebraMap (MvPolynomial I K) (Functions I K)).comp
    (rename (R := K) j).toRingHom
  have inj : Function.Injective g := (IsFractionRing.injective _ _).comp
    (rename_injective j Subtype.val_injective)
  let l : Functions ↥(Mᶜ) K →+* Functions I K := IsFractionRing.lift inj
  have hg (a : MvPolynomial ↥(Mᶜ) K) :
      l (algebraMap _ _ a) = algebraMap (MvPolynomial I K) (Functions I K) (rename j a) :=
    IsFractionRing.lift_algebraMap inj _
  have e (a : MvPolynomial I K) :
      l (MvPowerSeries.constantCoeff (asSeries M a)) = atZero M a := by
    induction a using MvPolynomial.induction_on with
    | C a =>
      rw [asSeries,atZero,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply,
        MvPowerSeries.constantCoeff_C,IsScalarTower.algebraMap_apply K (MvPolynomial ↥(Mᶜ) K)
          (Functions ↥(Mᶜ) K),hg]
      change algebraMap _ _ (rename j (C a)) = _
      rw [rename_C]
      exact (IsScalarTower.algebraMap_apply K (MvPolynomial I K) _ a).symm
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
    | mul_X a i ha =>
      rw [map_mul,map_mul,map_mul,ha,map_mul]
      congr 1
      rw [asSeries,atZero,eval₂Hom_X',eval₂Hom_X']
      by_cases hi : i ∈ M
      · simp [hi]
      simp only [hi,dite_false,ite_false,MvPowerSeries.constantCoeff_C,z,hg,rename_X]
      rfl
  rw [← e,h,map_zero]

theorem rationalFunctions_aux_den {f : Functions I K} (h : RegularAt M f) :
    atZero M (den (MvPolynomial I K) f).val ≠ 0 := by
  obtain ⟨_,_,hq,hf⟩ := h
  exact (rationalFunctions_aux_fraction hq hf).2.2

theorem rationalFunctions_aux_toRel {f : Functions I K} (h : RegularAt M f) :
    rationalFunctions_aux_rel M f (ζ M f) :=
  ⟨_,_,rationalFunctions_aux_den h,(mk'_num_den' _ f).symm,rfl⟩

theorem rationalFunctions_aux_cross {f : Functions I K} {p q : MvPolynomial I K}
    (hq : atZero M q ≠ 0)
    (hf : f = algebraMap _ (Functions I K) p / algebraMap _ (Functions I K) q) :
    expansion M f * asSeries M q = asSeries M p := by
  obtain ⟨he,_,hd⟩ := rationalFunctions_aux_fraction hq hf
  have hu := mt (rationalFunctions_aux_constant M) hd
  unfold expansion
  rw [mul_right_comm,← map_mul,he,map_mul,mul_assoc,MvPowerSeries.mul_inv_cancel _ hu,mul_one]

theorem rationalFunctions_aux_polynomial (M : Set I) (p : MvPolynomial I K) :
    expansion M (algebraMap _ (Functions I K) p) = asSeries M p := by
  simpa using rationalFunctions_aux_cross (f := algebraMap _ (Functions I K) p)
    (p := p) (q := 1) (M := M) (by simp) (by simp)

theorem rationalFunctions_aux_diff (i : I) :
    ∃ d : Derivation K (Functions I K) (Functions I K), (∀ f, d f = diff i f) ∧
      ∀ j : I, d (z K j) = if i = j then 1 else 0 := by
  obtain ⟨d,hd⟩ := extendDerivation (F := Functions I K) (pderiv i (R := K))
  refine ⟨d,?_,fun j ↦ by simp [z,hd,MvPolynomial.pderiv_X,Pi.single_apply,eq_comm]⟩
  intro f
  nth_rw 1 [← mk'_num_den' (MvPolynomial I K) f]
  rw [Derivation.leibniz_div,hd,hd,diff]
  simp only [smul_eq_mul,div_eq_mul_inv,inv_pow]
  ring

end
end GroupOptimization.DeltaModularIP.Cut
end
