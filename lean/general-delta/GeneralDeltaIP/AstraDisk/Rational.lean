import GeneralDeltaChallenges.AstraDiskRational
import GeneralDeltaIP.AstraDisk.Sparse
import GeneralDeltaIP.DetourDeletion.Results
import GeneralDeltaIP.Display.Ratios
import GeneralDeltaIP.RationalWallComplete.Results

/-! # Rational cap and exact signed palette at the additive threshold -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Paper.S3.Sparse Binary Cap Saturation Replication Module
open scoped Classical

variable {E I : Type} [Fintype E] [Fintype I]
  {D p : ℕ} {L : Code ℚ E}


theorem rationalBounds : RationalBounds := by
  intro E I _ _ L D hd M V h
  exact ⟨h.rational.rho_le.trans hd,h.distance_le_log (rho_le_iff.mp hd)⟩

private lemma binary_full (s : Clique.Edge p → Bool) :
    turn s (full (ZMod 2) p) = Clique.gradient p := by
  have swap : ∀ a b : ZMod 2, a - b = b - a := by decide
  have neg : ∀ a : ZMod 2, -a = a := by decide
  ext x
  rw [mem_turn,show orient (ZMod 2) s x = x from by ext i; simp [neg]]
  have he : Subdivision.diff (ZMod 2) (fun e : Clique.Edge p ↦ e.val.1)
      (fun e ↦ e.val.2) = Clique.difference p := by
    ext u e
    exact swap _ _
  rw [full,Subdivision.tension,he]
  rfl

private lemma reduce_full (s : Clique.Edge p → Bool) :
    modTwo (turn s (full ℚ p)) = full (ZMod 2) p := by
  let a := fun i : Clique.Edge p ↦ if s i then i.val.2 else i.val.1
  let b := fun i : Clique.Edge p ↦ if s i then i.val.1 else i.val.2
  have he (K : Type) [Field K] : turn s (full K p) = Subdivision.tension K a b := by
    rw [turn,full,Subdivision.tension,← LinearMap.range_comp]
    apply congrArg LinearMap.range
    apply LinearMap.ext
    intro v
    funext i
    change (if s i then -(v i.val.2 - v i.val.1) else v i.val.2 - v i.val.1) = v (b i) - v (a i)
    cases h : s i <;> simp [a,b,h]
  rw [he,RationalWall.tensionReduction,← he,binary_full]
  exact ((binary_full (p := p) (fun _ ↦ false)).symm.trans (idle _))

private lemma pairMinor {M : Code ℚ I} (cap : rho L ≤ D) (h : HasMinor L M) :
    rho M ≤ D ∧ ∃ V, HasMinor (modTwo L) V ∧ distance (modTwo M) V ≤ Nat.log 2 D := by
  obtain ⟨J,X,hx,e,rfl⟩ := h
  let := Fintype.ofEquiv I e
  rw [rho_copies e.surjective,modTwo_copies e.surjective]
  obtain ⟨N,hn⟩ := hx.pair_rational
  exact ⟨hx.rho_le.trans cap,_,hn.binary.has.relabel e,
    (distance_map_le _ _ (read (ZMod 2) e)).trans (hn.distance_le_log (rho_le_iff.mp cap))⟩

theorem rationalExclusion : RationalExclusion := by
  intro E _ L D p cap no
  rw [show p + 8 * Nat.log 2 D = p + 4 * (2 * Nat.log 2 D) by omega]
  rintro ⟨s,h⟩
  obtain ⟨_,V,hV,dist⟩ := pairMinor cap h
  rw [reduce_full] at dist
  obtain ⟨t,ht⟩ := cliqueStability _ _ p (2 * Nat.log 2 D)
    (dist.trans (by omega)) (unsigned Minor.refl.has)
  rw [binary_full] at ht
  exact no (hV.trans ht)

private lemma ratio_of_line {M : Code ℚ I} (hm : rho M ≤ D) (hf : finrank ℚ M = 1)
    {x : I → ℚ} (hx : x ∈ M) (i j : I) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    |x i / x j| ∈ Display.ratio D := by
  let A : Matrix (Fin 1) I ℚ := Matrix.of (fun _ ↦ x)
  have hA : Display.space A = M := by
    rw [Display.space,show Set.range A.row = {x} from Set.range_const]
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      ((finrank_span_singleton (show x ≠ 0 from fun e ↦ hj (congrFun e j))).trans hf.symm)
  have hg (k) (hk : x k ≠ 0) : |x k| ∈ Schur.magnitudes A :=
    ⟨abs_ne_zero.mpr hk,fun _ ↦ k,by rw [Matrix.det_fin_one]; rfl⟩
  obtain ⟨a,ha,b,hb,he⟩ := Display.ratio_of_magnitudes (hg i hi) (hg j hj)
  have hbnd := atMost_iff_spectrum.mp (rho_le_iff.mp hm)
  rw [hA] at ha hb
  rw [abs_div]
  exact ⟨a,b,pos_of_mem_spectrum ha,hbnd _ ha,pos_of_mem_spectrum hb,hbnd _ hb,he⟩

open Finset in
theorem rationalRatios : RationalRatios := by
  intro E _ L D cap
  let S := Icc 1 D
  let R := (S ×ˢ S).image (fun x ↦ (x.1 : ℚ) / x.2)
  let C := insert (0 : ℚ) (R ∪ R.image Neg.neg)
  have hR : R.card ≤ D^2 := by
    apply card_image_le.trans
    rw [card_product,pow_two]
    simp [S]
  have hmem (x : ℚ) (hx : x ∈ Display.ratio D) : x ∈ C ∧ -x ∈ C := by
    obtain ⟨a,b,ha,ha',hb,hb',rfl⟩ := hx
    have hm : (a : ℚ) / b ∈ R := mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,ha'⟩,mem_Icc.mpr ⟨hb,hb'⟩⟩,rfl⟩
    exact ⟨mem_insert_of_mem (mem_union_left _ hm),mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ hm))⟩
  refine ⟨C,?_,?_⟩
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    have h := (card_union_le R (R.image Neg.neg)).trans (Nat.add_le_add hR (card_image_le.trans hR))
    simpa [two_mul] using h
  intro I _ M h hf x hx i j hj
  by_cases hi : x i = 0
  · simp [hi,C]
  have hh := hmem _ (ratio_of_line (pairMinor cap h).1 hf hx i j hi hj)
  rcases le_total 0 (x i / x j) with h | h
  · rwa [abs_of_nonneg h] at hh
  · rw [abs_of_nonpos h,neg_neg] at hh
    exact hh.symm

theorem rationalMinors : RationalMinors := ⟨rationalBounds,rationalExclusion,rationalRatios⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
