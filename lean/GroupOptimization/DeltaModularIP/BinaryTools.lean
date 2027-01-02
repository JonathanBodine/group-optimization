import Challenges.DeltaModularIP.Shared.SignedLifts
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.OddPivot.OddReduce
import GroupOptimization.DeltaModularIP.Shared.SignLift.Unit

/-!
# Appendix B. Proofs of the binary tools of Part II

As in Section 5.5, elements index rows of a lift and the columns give a basis modulo p.
In Appendix B.1 the entries may be any rationals whose reduced denominators are prime to p.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module

variable {E : Type} {n : ℕ}

open BinaryTools

section Reduction

variable {p : ℕ} [Fact p.Prime] {I : Type} {q r : ℚ} {a b : ZMod p}

/-- Keep the domain of reduction together with its value. -/
private abbrev liftsOfCycles_aux_red (q : ℚ) (a : ZMod p) : Prop :=
  q.den.Coprime p ∧ reduceRat p q = a

private theorem liftsOfCycles_aux_den (h : q.den.Coprime p) : (q.den : ZMod p) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime _ _).mpr h).ne_zero

private theorem liftsOfCycles_aux_add
    (h : liftsOfCycles_aux_red q a) (k : liftsOfCycles_aux_red r b) :
    liftsOfCycles_aux_red (q + r) (a + b) := by
  refine ⟨Nat.Coprime.of_dvd_left (Rat.add_den_dvd q r) (h.1.mul_left k.1), ?_⟩
  rw [← h.2, ← k.2]
  exact Rat.cast_add_of_ne_zero (liftsOfCycles_aux_den h.1) (liftsOfCycles_aux_den k.1)

private theorem liftsOfCycles_aux_mul
    (h : liftsOfCycles_aux_red q a) (k : liftsOfCycles_aux_red r b) :
    liftsOfCycles_aux_red (q * r) (a * b) := by
  refine ⟨Nat.Coprime.of_dvd_left (Rat.mul_den_dvd q r) (h.1.mul_left k.1), ?_⟩
  rw [← h.2, ← k.2]
  exact Rat.cast_mul_of_ne_zero (liftsOfCycles_aux_den h.1) (liftsOfCycles_aux_den k.1)

private theorem liftsOfCycles_aux_sum {f : I → ℚ} {g : I → ZMod p}
    (s : Finset I) (h : ∀ i, liftsOfCycles_aux_red (f i) (g i)) :
    liftsOfCycles_aux_red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftsOfCycles_aux_red, reduceRat]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact liftsOfCycles_aux_add (h i) ih

private theorem liftsOfCycles_aux_dot [Fintype I] {u v : I → ℚ} {x y : I → ZMod p}
    (hu : VectorLift u x) (hv : VectorLift v y) :
    liftsOfCycles_aux_red (u ⬝ᵥ v) (x ⬝ᵥ y) :=
  liftsOfCycles_aux_sum _ fun i ↦ liftsOfCycles_aux_mul (hu i) (hv i)

private theorem liftsOfCycles_aux_mulVec {A : Matrix E (Fin n) ℚ}
    (hA : PrimeToDenominators p A) {v : Fin n → ℚ} {y : Fin n → ZMod p}
    (hv : VectorLift v y) : VectorLift (A *ᵥ v) (A.map (reduceRat p) *ᵥ y) :=
  fun e ↦ liftsOfCycles_aux_dot (fun i ↦ ⟨hA e i, rfl⟩) hv

private theorem liftsOfCycles_aux_val (a : ZMod p) :
    liftsOfCycles_aux_red (a.val : ℚ) a := by
  simp only [liftsOfCycles_aux_red, reduceRat, Rat.den_natCast, Rat.num_natCast,
    Nat.coprime_one_left_iff, Int.cast_natCast, Nat.cast_one, div_one, ZMod.natCast_zmod_val,
    and_self]

private theorem liftsOfCycles_aux_std (x : I → ZMod p) :
    VectorLift (fun i ↦ ((x i).val : ℚ)) x :=
  fun i ↦ liftsOfCycles_aux_val (x i)

/-- A zero residue permits division by p inside the local ring. -/
private theorem liftsOfCycles_aux_div (h : liftsOfCycles_aux_red q (0 : ZMod p)) :
    (q / p).den.Coprime p := by
  have hn : (q.num : ZMod p) = 0 := by
    exact (div_eq_zero_iff.mp h.2).resolve_right (liftsOfCycles_aux_den h.1)
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hn
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : q / p = Rat.divInt z q.den := by
    calc
      q / p = (q.num : ℚ) / q.den / p := by rw [Rat.num_div_den]
      _ = _ := by
        rw [hz, Int.cast_mul, Int.cast_natCast, Rat.divInt_eq_div, Int.cast_natCast,
          div_right_comm, mul_div_cancel_left₀ _ hp]
  rw [he]
  exact Nat.Coprime.of_dvd_left (Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)) h.1

private theorem liftsOfCycles_aux_difference {u v : I → ℚ} {x : I → ZMod p}
    (hu : VectorLift u x) (hv : VectorLift v x) :
    ∃ (w : I → ℚ) (z : I → ZMod p), VectorLift w z ∧
      u = v + (p : ℚ) • w ∧ ∀ i, u i = 0 → v i = 0 → z i = 0 := by
  let w := fun i ↦ (u i - v i) / p
  refine ⟨w, fun i ↦ reduceRat p (w i), fun i ↦ ⟨?_, rfl⟩, ?_, ?_⟩
  · apply liftsOfCycles_aux_div
    refine ⟨Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _)
      ((hu i).1.mul_left (hv i).1), ?_⟩
    have he : reduceRat p (u i - v i) = reduceRat p (u i) - reduceRat p (v i) :=
      Rat.cast_sub_of_ne_zero (liftsOfCycles_aux_den (hu i).1) (liftsOfCycles_aux_den (hv i).1)
    rw [he, (hu i).2, (hv i).2, sub_self]
  · funext i
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simp [w, mul_div_cancel₀ _ hp]
  · intro i hi hj
    simp [w, hi, hj, reduceRat]

private theorem liftsOfCycles_aux_parameter {V : Submodule (ZMod p) (E → ZMod p)}
    {A : Matrix E (Fin n) ℚ} (hA : LocalLift A V) {y : E → ZMod p} (hy : y ∈ V) :
    A.map (reduceRat p) *ᵥ parameter A y = y := by
  rw [← hA.2.2] at hy
  exact invFun_eq hy

variable [Fintype E]

private theorem liftsOfCycles_aux_zero {V : Submodule (ZMod p) (E → ZMod p)}
    {A : Matrix E (Fin n) ℚ} (hA : LocalLift A V) {x : E → ZMod p} (hx : x ∈ dual V)
    {u : E → ℚ} (hu : VectorLift u x) {v : Fin n → ℚ} {t : Fin n → ZMod p}
    (hv : VectorLift v t) : liftsOfCycles_aux_red (u ⬝ᵥ (A *ᵥ v)) (0 : ZMod p) := by
  have h := liftsOfCycles_aux_dot hu (liftsOfCycles_aux_mulVec hA.1 hv)
  have ht : A.map (reduceRat p) *ᵥ t ∈ V := hA.2.2 ▸ (show
      A.map (reduceRat p) *ᵥ t ∈ cocycles p A from ⟨t, rfl⟩)
  rw [dotProduct_comm x, Shared.Binary.mem_dual.mp hx _ ht] at h
  exact h

end Reduction

variable [Fintype E]

/-- Claim B.A (Lifts of cycles). Under the standing assumptions of Appendix B.1 for
Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. Any lift of the cycle x
supported where the cocycle y vanishes, and any lift of its parameter, give the pairing. -/
theorem liftsOfCycles {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    (x y : E → ZMod p) (hx : x ∈ dual V) (hy : y ∈ V)
    (xHat : E → ℚ) (hxHat : VectorLift xHat x) (hd : Disjoint (support xHat) (support y))
    (tLift : Fin n → ℚ) (htLift : VectorLift tLift (parameter A y)) :
    lk A x y = reduceRat p ((xHat ⬝ᵥ (A *ᵥ tLift)) / p) := by
  let u := fun e ↦ ((x e).val : ℚ)
  let v := fun i ↦ (((parameter A y) i).val : ℚ)
  have hu : VectorLift u x := liftsOfCycles_aux_std x
  have hv : VectorLift v (parameter A y) := liftsOfCycles_aux_std _
  obtain ⟨r, r', hr, hxr, hr0⟩ := liftsOfCycles_aux_difference hxHat hu
  obtain ⟨s, s', hs, hts, _⟩ := liftsOfCycles_aux_difference htLift hv
  have horth : r' ⬝ᵥ y = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : y e = 0
    · exact mul_eq_zero_of_right _ he
    have he' : xHat e = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hd hne he
    have hx0 : x e = 0 := by rw [← (hxHat e).2, he']; simp [reduceRat]
    exact mul_eq_zero_of_left (hr0 e he' (by simp [u, hx0])) _
  have h₁ := liftsOfCycles_aux_dot hr (liftsOfCycles_aux_mulVec hA.1 htLift)
  rw [liftsOfCycles_aux_parameter hA hy, horth] at h₁
  have h₂ := liftsOfCycles_aux_zero hA hx hu hs
  have h₀ : liftsOfCycles_aux_red ((u ⬝ᵥ (A *ᵥ v)) / p) (lk A x y) :=
    ⟨liftsOfCycles_aux_div (liftsOfCycles_aux_zero hA hx hu hv), rfl⟩
  have h := liftsOfCycles_aux_add (liftsOfCycles_aux_add h₀ h₂) h₁
  rw [add_zero, add_zero] at h
  have he : (xHat ⬝ᵥ (A *ᵥ tLift)) / p =
      (u ⬝ᵥ (A *ᵥ v)) / p + u ⬝ᵥ (A *ᵥ s) + r ⬝ᵥ (A *ᵥ tLift) := by
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [hxr, add_dotProduct, smul_dotProduct, smul_eq_mul, add_div, mul_div_cancel_left₀ _ hp,
      hts, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hp]
  rw [he]
  exact h.2.symm

private theorem changesOfColumns_aux_prod {p : ℕ} [Fact p.Prime] {I : Type}
    {f : I → ℚ} {g : I → ZMod p} (s : Finset I)
    (h : ∀ i, liftsOfCycles_aux_red (f i) (g i)) :
    liftsOfCycles_aux_red (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftsOfCycles_aux_red, reduceRat]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact liftsOfCycles_aux_mul (h i) ih

private theorem changesOfColumns_aux_det {p : ℕ} [Fact p.Prime]
    {Q : Matrix (Fin n) (Fin n) ℚ} (hQ : PrimeToDenominators p Q) :
    reduceRat p Q.det = (Q.map (reduceRat p)).det := by
  suffices liftsOfCycles_aux_red Q.det (Q.map (reduceRat p)).det from this.2
  rw [det_apply', det_apply']
  apply liftsOfCycles_aux_sum
  intro σ
  apply liftsOfCycles_aux_mul
  · simp [liftsOfCycles_aux_red, reduceRat]
  · exact changesOfColumns_aux_prod _ fun i ↦ ⟨hQ _ _, rfl⟩

/-- Claim B.B (Changes of columns). Under the standing assumptions of Appendix B.1 for
Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. A column change Q over 𝒪
with unit determinant preserves the lift property, cycles, cocycles and linking pairing.
Each maximal minor, indexed by n distinct rows in order, is multiplied by det Q. -/
theorem changesOfColumns {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    (Q : Matrix (Fin n) (Fin n) ℚ) (hQ : PrimeToDenominators p Q)
    (hunit : reduceRat p Q.det ≠ 0) :
    LocalLift (A * Q) V ∧
      dual (cocycles p (A * Q)) = dual (cocycles p A) ∧
      cocycles p (A * Q) = cocycles p A ∧
      (∀ x ∈ dual V, ∀ y ∈ V, Disjoint (support x) (support y) → lk (A * Q) x y = lk A x y) ∧
      ∀ J : Fin n ↪ E, ((A * Q).submatrix J id).det = (A.submatrix J id).det * Q.det := by
  let B := A.map (reduceRat p)
  let R := Q.map (reduceRat p)
  have hmul (e : E) (j : Fin n) : liftsOfCycles_aux_red ((A * Q) e j) ((B * R) e j) :=
    liftsOfCycles_aux_dot (fun i ↦ ⟨hA.1 e i, rfl⟩) (fun i ↦ ⟨hQ i j, rfl⟩)
  have hmap : (A * Q).map (reduceRat p) = B * R := Matrix.ext fun e j ↦ (hmul e j).2
  have hR : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr
    (by rw [← changesOfColumns_aux_det hQ]; exact hunit))
  have hB : Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hA.2.1
  have hc : cocycles p (A * Q) = cocycles p A := by
    unfold cocycles
    rw [hmap]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨R *ᵥ t, mulVec_mulVec t B R⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨s, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hR t
      exact ⟨s, (mulVec_mulVec s B R).symm⟩
  have hAQ : LocalLift (A * Q) V := by
    refine ⟨fun e j ↦ (hmul e j).1, ?_, hc.trans hA.2.2⟩
    rw [hmap, ← Matrix.mulVec_injective_iff]
    intro s t he
    rw [← mulVec_mulVec, ← mulVec_mulVec] at he
    exact Matrix.mulVec_injective_iff_isUnit.mpr hR (hB he)
  refine ⟨hAQ, congrArg dual hc, hc, ?_, ?_⟩
  · intro x hx y hy hd
    let t := parameter (A * Q) y
    let v := fun i ↦ ((t i).val : ℚ)
    have ht : R *ᵥ t = parameter A y := by
      apply hB
      rw [mulVec_mulVec, ← hmap, liftsOfCycles_aux_parameter hA hy]
      exact liftsOfCycles_aux_parameter hAQ hy
    have hv : VectorLift (Q *ᵥ v) (parameter A y) := by
      rw [← ht]
      exact liftsOfCycles_aux_mulVec hQ (liftsOfCycles_aux_std t)
    have hd' : Disjoint (support (fun e ↦ ((x e).val : ℚ))) (support y) := by
      apply hd.mono_left
      intro e he
      change x e ≠ 0
      intro h
      exact he (by simp [h])
    rw [liftsOfCycles V A hA x y hx hy _ (liftsOfCycles_aux_std x) hd' _ hv, mulVec_mulVec]
    rfl
  · intro J
    rw [submatrix_mul _ _ _ id _ bijective_id, submatrix_id_id, det_mul]

private theorem bilinearityOnRectangles_aux_linear {p : ℕ} [Fact p.Prime]
    {I J : Type} [Fintype I] (c : I → ZMod p) (z : I → J → ZMod p) :
    VectorLift (∑ i, ((c i).val : ℚ) • (fun j ↦ ((z i j).val : ℚ))) (∑ i, c i • z i) := by
  intro j
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact liftsOfCycles_aux_sum _ fun i ↦
    liftsOfCycles_aux_mul (liftsOfCycles_aux_val _) (liftsOfCycles_aux_val _)

/-- Claim B.C (Bilinearity on rectangles). Under the standing assumptions of Appendix B.1
for Theorem 5.9, p is prime and A lifts the n-dimensional V over 𝒪. When every cycle in
the first list is disjoint from every cocycle in the second, the pairing of two linear
combinations expands as the double sum of their pairings. -/
theorem bilinearityOnRectangles {p : ℕ} [Fact p.Prime] (V : Submodule (ZMod p) (E → ZMod p))
    (A : Matrix E (Fin n) ℚ) (hA : LocalLift A V)
    {a b : ℕ} (x : Fin a → E → ZMod p) (y : Fin b → E → ZMod p)
    (hx : ∀ i, x i ∈ dual V) (hy : ∀ j, y j ∈ V)
    (hd : ∀ i j, Disjoint (support (x i)) (support (y j)))
    (α : Fin a → ZMod p) (ν : Fin b → ZMod p) :
    lk A (∑ i, α i • x i) (∑ j, ν j • y j) =
      ∑ i, ∑ j, α i * ν j * lk A (x i) (y j) := by
  let u := fun i e ↦ ((x i e).val : ℚ)
  let v := fun j k ↦ ((parameter A (y j) k).val : ℚ)
  let X := ∑ i, ((α i).val : ℚ) • u i
  let T := ∑ j, ((ν j).val : ℚ) • v j
  have hx' : (∑ i, α i • x i) ∈ dual V :=
    (dual V).sum_mem fun i _ ↦ (dual V).smul_mem (α i) (hx i)
  have hy' : (∑ j, ν j • y j) ∈ V := V.sum_mem fun j _ ↦ V.smul_mem (ν j) (hy j)
  have hX : VectorLift X (∑ i, α i • x i) := bilinearityOnRectangles_aux_linear α x
  have hT : VectorLift T (parameter A (∑ j, ν j • y j)) := by
    have ht : parameter A (∑ j, ν j • y j) = ∑ j, ν j • parameter A (y j) := by
      apply Matrix.mulVec_injective_iff.mpr hA.2.1
      rw [liftsOfCycles_aux_parameter hA hy', mulVec_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_smul, liftsOfCycles_aux_parameter hA (hy j)]
    rw [ht]
    exact bilinearityOnRectangles_aux_linear ν (fun j ↦ parameter A (y j))
  have hd' : Disjoint (support X) (support (∑ j, ν j • y j)) := by
    apply Set.disjoint_left.mpr
    intro e he he'
    apply he'
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hz : y j e = 0 := by
      by_contra hne
      apply he
      unfold X
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hi : x i e = 0 := by
        by_contra hi'
        exact Set.disjoint_left.mp (hd i j) hi' hne
      simp [u, hi]
    simp [hz]
  rw [liftsOfCycles V A hA _ _ hx' hy' X hX hd' T hT]
  have hterm (i : Fin a) (j : Fin b) :
      liftsOfCycles_aux_red ((u i ⬝ᵥ (A *ᵥ v j)) / p) (lk A (x i) (y j)) :=
    ⟨liftsOfCycles_aux_div (liftsOfCycles_aux_zero hA (hx i)
      (liftsOfCycles_aux_std (x i)) (liftsOfCycles_aux_std (parameter A (y j)))), rfl⟩
  have he : (X ⬝ᵥ (A *ᵥ T)) / p =
      ∑ i, ∑ j, ((α i).val : ℚ) * ((ν j).val : ℚ) * ((u i ⬝ᵥ (A *ᵥ v j)) / p) := by
    unfold X
    rw [sum_dotProduct]
    simp only [T, mulVec_sum, mulVec_smul, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.sum_div,
      mul_assoc, mul_div_assoc, mul_left_comm]
  rw [he]
  exact (liftsOfCycles_aux_sum _ fun i ↦ liftsOfCycles_aux_sum _ fun j ↦
    liftsOfCycles_aux_mul (liftsOfCycles_aux_mul (liftsOfCycles_aux_val (α i))
      (liftsOfCycles_aux_val (ν j))) (hterm i j)).2

open Shared

private theorem signedLifts_aux_tu {r : ℕ} (T : Matrix (Fin r) E ℤ) (hT : TU T) :
    SignedLift (row₂ T) (row T) ∧ ∀ X : Set E,
      finrank ℚ (proj (row T) X) = finrank (ZMod 2) (proj (row₂ T) X) := by
  classical
  obtain ⟨hcap, heq⟩ := Binary.tu_lift hT
  rw [row₂_eq, ← heq]
  change SignedLift (Saturation.modTwo (row T)) (row T) ∧ _
  refine ⟨⟨(Saturation.finrank_modTwo _).symm, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨h, hh, hsign⟩ := SignLift.unitLift (row T) (Cap.rho_le_iff.mpr hcap) a ha
    refine ⟨h, hh, ?_, ?_⟩
    · intro e
      have hs := hsign e
      split at hs
      · exact Or.inl hs
      · exact Or.inr hs
    · ext e
      have hs := hsign e
      split at hs
      · simp [*]
      · rcases hs with hs | hs <;> simp [*]
  · intro X
    rw [proj_eq, proj_eq, Saturation.project_modTwo_of_atMost_one hcap,
      Saturation.finrank_modTwo]
    rfl

section Charts

open GroupConstrainedIP.MinorBounds

variable {V : BinarySpace E} {U : RationalSpace E} {I : Fin n → E}

omit [Fintype E] in
private theorem signedLifts_aux_eval {K : Type} [Field K] {W : Submodule K (E → K)}
    {M : Matrix (Fin n) E K} (hW : Submodule.span K (Set.range M.row) = W)
    (hI : (M.submatrix id I).det ≠ 0) :
    Bijective (fun x : W ↦ x.val ∘ I) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hI)
  rw [← range_vecMulLinear] at hW
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    rw [← hW] at hx hy
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    have : c = d := Matrix.vecMul_injective_iff_isUnit.mpr hu he
    subst d
    rfl
  · intro x
    obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu x
    have hm : c ᵥ* M ∈ W := by rw [← hW]; exact ⟨c, rfl⟩
    exact ⟨⟨_, hm⟩, hc⟩

private theorem signedLifts_aux_basis (V : BinarySpace E) :
    ∃ I : Fin (finrank (ZMod 2) V) → E, Surjective (fun x : V ↦ x.val ∘ I) := by
  let b := finBasis (ZMod 2) V
  let M := Matrix.of fun i ↦ (b i).val
  have he : M.row = V.subtype ∘ b := rfl
  have hlin : LinearIndependent (ZMod 2) Mᵀ.col := by
    rw [col_transpose, he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hspan : Submodule.span (ZMod 2) (Set.range M.row) = V := by
    rw [he, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  obtain ⟨I, hi⟩ := (independent_iff_square _).mp hlin
  rw [← transpose_submatrix, det_transpose] at hi
  exact ⟨I, (signedLifts_aux_eval hspan hi).2⟩

omit [Fintype E] in
/-- Lift a binary chart row, choosing its sign to give a positive pivot. -/
private theorem signedLifts_aux_row (h : SignedLift V U)
    (hI : Surjective (fun x : V ↦ x.val ∘ I)) (i : Fin n) :
    ∃ u ∈ U, (∀ j, u (I j) = if i = j then 1 else 0) ∧
      (∀ e, u e ∈ ({0, 1, -1} : Set ℚ)) ∧
      ∃ z : E → ℤ, (fun e ↦ (z e : ℚ)) = u ∧ (fun e ↦ (z e : ZMod 2)) ∈ V := by
  obtain ⟨a, ha⟩ := hI (fun j ↦ if i = j then 1 else 0)
  obtain ⟨w, hw, hsign, hs⟩ := h.2 a a.property
  have hzero (e : E) : w e = 0 ↔ a.val e = 0 := by
    simpa using (show e ∉ support w ↔ e ∉ support a.val by rw [hs])
  have hw₀ : w (I i) ≠ 0 := (hzero _).not.mpr (by
    rw [show a.val (I i) = 1 by simpa using congrFun ha i]
    exact one_ne_zero)
  have hp : w (I i) = 1 ∨ w (I i) = -1 := (hsign _).resolve_left hw₀
  let u := w (I i) • w
  have hu (e : E) : u e ∈ ({0, 1, -1} : Set ℚ) := by
    have hw' : w e = 0 ∨ w e = 1 ∨ w e = -1 := hsign e
    rcases hw' with hz | hz | hz <;> rcases hp with he | he <;>
      simp [u, hz, he]
  refine ⟨u, U.smul_mem _ hw, ?_, hu, ?_⟩
  · intro j
    by_cases hij : i = j
    · subst j
      rcases hp with he | he <;> simp [u, he]
    · have hz : w (I j) = 0 := (hzero _).mpr (by
        simpa [hij] using congrFun ha j)
      simp [u, hz, hij]
  · have hex (e : E) : ∃ z : ℤ, (z : ℚ) = u e ∧ (z : ZMod 2) = a.val e := by
      have he : u e = 0 ↔ a.val e = 0 := by simp [u, hw₀, hzero e]
      by_cases h0 : u e = 0
      · exact ⟨0, by simp [h0], by simp [he.mp h0]⟩
      have ho := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (he.not.mp h0)
      have hne : u e = 1 ∨ u e = -1 := (hu e).resolve_left h0
      rcases hne with h1 | h1
      · exact ⟨1, by simp [h1], by simp [ho]⟩
      · exact ⟨-1, by simp [h1], by rw [ho]; decide⟩
    choose z hz hza using hex
    exact ⟨z, funext hz, (funext hza).symm ▸ a.property⟩

private theorem signedLifts_aux_span {K : Type} [Field K] {W : Submodule K (E → K)}
    {M : Matrix (Fin n) E K} (hd : finrank K W = n) (hM : M.submatrix id I = 1)
    (hm : ∀ i, M.row i ∈ W) :
    LinearIndependent K M.row ∧ Submodule.span K (Set.range M.row) = W := by
  have hi : LinearIndependent K Mᵀ.col := by
    apply (independent_iff_square _).mpr
    exact ⟨I, by rw [← transpose_submatrix, det_transpose, hM, det_one]; exact one_ne_zero⟩
  rw [col_transpose] at hi
  refine ⟨hi, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hm i
  · rw [finrank_span_eq_card hi, Fintype.card_fin, hd]

/-- The first signed chart is an integral presentation of both spaces. -/
private theorem signedLifts_aux_initial (h : SignedLift V U) :
    ∃ (n : ℕ) (T : Matrix (Fin n) E ℤ) (I : Fin n → E),
      T.submatrix id I = 1 ∧ Cap.Presents T U ∧ row₂ T = V := by
  obtain ⟨I, hI⟩ := signedLifts_aux_basis V
  choose u hu hp _ z hz hb using signedLifts_aux_row h hI
  let T := Matrix.of z
  have ht : T.submatrix id I = 1 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    change (z i (I j) : ℚ) = _
    rw [show (z i (I j) : ℚ) = u i (I j) from congrFun (hz i) _, hp, Matrix.one_apply]
    simp
  have he (K : Type) [Field K] : (T.map (Int.castRingHom K)).submatrix id I = 1 := by
    change (T.submatrix id I).map (Int.castRingHom K) = _
    rw [ht, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨_, T, I, ht, signedLifts_aux_span h.1 (he ℚ) ?_,
    (signedLifts_aux_span (W := V) rfl (he (ZMod 2)) hb).2⟩
  intro i
  change (fun e ↦ (z i e : ℚ)) ∈ U
  rw [hz]
  exact hu i

variable {T : Matrix (Fin n) E ℤ} {J : Fin n → E}

omit [Fintype E] in
private theorem signedLifts_aux_bijective (hT : Cap.Presents T U)
    (hI : Cap.magnitude T I ≠ 0) : Bijective (fun x : U ↦ x.val ∘ I) := by
  apply signedLifts_aux_eval (M := overQ T) hT.2
  have hd : ((T.submatrix id I).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI)
  rw [Int.cast_det] at hd
  exact hd

/-- Apply the absolute chart-entry formula of Lemma 2.4 after numbering the columns.
A pivot of either sign preserves the absolute determinant of the basis. -/
private theorem signedLifts_aux_ratio (hT : Cap.Presents T U)
    (hI : Cap.magnitude T I = 1) {i : Fin n} {u : E → ℚ} (hu : u ∈ U)
    (hp : ∀ k, u (I k) = if i = k then 1 else 0)
    {j : E} (hs : u j = 1 ∨ u j = -1) :
    Cap.magnitude T (update I i j) = 1 := by
  let e := Fintype.equivFin E
  let H := T.submatrix id e.symm
  let K := e ∘ I
  have hK : H.submatrix id K = T.submatrix id I := by
    ext a b
    simp [H, K]
  have hK' : H.submatrix id (update K i (e j)) = T.submatrix id (update I i j) := by
    ext a b
    by_cases hb : b = i <;> simp [H, K, hb]
  have hm : Cap.magnitude H K = 1 := by rw [Cap.magnitude, hK]; exact hI
  have hc : Cap.content H = 1 := Nat.eq_one_of_dvd_one (hm ▸ Cap.content_dvd H K)
  let P := (overQ T).submatrix id I
  have hP : (overQ H).submatrix id K = P :=
    congrArg (fun B ↦ overQ B) hK
  have hI' : Cap.magnitude T I ≠ 0 := by rw [hI]; exact one_ne_zero
  have hd : P.det ≠ 0 := by
    have hd' : ((T.submatrix id I).det : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hI')
    rw [Int.cast_det] at hd'
    exact hd'
  have hv : OddPivot.valid H K := by rw [OddPivot.valid, hP]; exact hd
  have hw : P⁻¹ i ᵥ* overQ T ∈ U := by
    rw [← hT.2]
    change _ ∈ Submodule.span ℚ (Set.range (overQ T).row)
    rw [← range_vecMulLinear]
    exact ⟨P⁻¹ i, rfl⟩
  have he : P⁻¹ i ᵥ* overQ T = u := by
    apply congrArg Subtype.val (α := U) (a₁ := ⟨_, hw⟩) (a₂ := ⟨_, hu⟩)
    apply (signedLifts_aux_bijective hT hI').1
    funext k
    change (P⁻¹ * P) i k = u (I k)
    rw [nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply, hp]
  have hq : OddPivot.chart H K i (e j) = u j := by
    rw [OddPivot.chart, hP, ← he]
    simp [Matrix.mul_apply, vecMul, dotProduct, H, overQ]
  have hr := (OddPivot.ratio H K hv).2 i (e j)
  simp only [hq, Cap.normalized, hc, Nat.div_one, hm, one_mul] at hr
  rcases hs with hs | hs <;> simpa [Cap.magnitude, hK', hs] using hr.symm

/-- Exchange a prescribed column of a unit minor for one from any nonsingular minor.
The signed lift identifies the corresponding rational chart row by its basis readings. -/
private theorem signedLifts_aux_exchange (h : SignedLift V U)
    (hT : Cap.Presents T U) (hV : row₂ T = V)
    (hI : Cap.magnitude T I = 1) (hJ : Cap.magnitude T J ≠ 0)
    (i : Fin n) : ∃ j, Cap.magnitude T (update I i (J j)) = 1 := by
  have hodd : ¬ 2 ∣ Cap.magnitude T I := by rw [hI]; decide
  have hb := signedLifts_aux_eval (M := T.map (Int.castRingHom (ZMod 2))) hV
    ((Saturation.odd_magnitude_iff T I).mp hodd)
  obtain ⟨u, hu, hp, hs, _⟩ := signedLifts_aux_row h hb.2 i
  have hex : ∃ j, u (J j) ≠ 0 := by
    by_contra! hn
    have h0 : (⟨u, hu⟩ : U) = 0 :=
      (signedLifts_aux_bijective hT hJ).1 (funext hn)
    have hz : u (I i) = 0 := congrArg (fun x : U ↦ x.val (I i)) h0
    simp [hp] at hz
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, signedLifts_aux_ratio hT hI hu hp ((hs _).resolve_left hj)⟩

/-- A unit minor closest to a fixed nonsingular one must use the same columns. -/
private theorem signedLifts_aux_maximal (hbase : ∃ B, Cap.magnitude T B = 1)
    (step : ∀ I, Cap.magnitude T I = 1 → ∀ i, ∃ j, Cap.magnitude T (update I i (J j)) = 1) :
    Cap.magnitude T J = 1 := by
  let good := {I | Cap.magnitude T I = 1}
  let missing := fun I : Fin n → E ↦ {i | I i ∉ Set.range J}
  obtain ⟨I, hI, least⟩ := Set.exists_min_image good (fun I ↦ (missing I).ncard)
    good.toFinite hbase
  change Cap.magnitude T I = 1 at hI
  have inside (i : Fin n) : ∃ j, J j = I i := by
    by_contra hn
    obtain ⟨j, hj⟩ := step I hI i
    apply (least (update I i (J j)) hj).not_gt
    refine Set.ncard_lt_ncard ?_ (missing I).toFinite
    constructor
    · intro k hk
      change update I i (J j) k ∉ Set.range J at hk
      by_cases he : k = i
      · subst k
        exact (hk (by rw [update_self]; exact Set.mem_range_self _)).elim
      · rwa [update_of_ne he] at hk
    · intro hsub
      have hi : update I i (J j) i ∉ Set.range J := hsub (show i ∈ missing I from hn)
      rw [update_self] at hi
      exact hi (Set.mem_range_self j)
  choose σ hσ using inside
  have hi : Injective I := Cap.injective_of_magnitude_ne_zero (by rw [hI]; exact one_ne_zero)
  have hσi : Injective σ := fun i k he ↦ hi (by rw [← hσ i, ← hσ k, he])
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσi)
  have he : I = J ∘ e := (funext hσ).symm
  calc
    Cap.magnitude T J = Cap.magnitude T I := by
      apply Nat.cast_injective (R := ℤ)
      rw [Cap.magnitude, Cap.magnitude, Int.natCast_natAbs, Int.natCast_natAbs, he]
      exact (abs_det_submatrix_equiv_equiv (Equiv.refl _) e (T.submatrix id J)).symm
    _ = 1 := hI

private theorem signedLifts_aux_total (h : SignedLift V U) (hT : Cap.Presents T U)
    (hV : row₂ T = V) (hB : T.submatrix id I = 1) :
    TU T := by
  have hI : Cap.magnitude T I = 1 := by simp [Cap.magnitude, hB]
  apply Saturation.isTotallyUnimodular_of_identity hB
  intro J
  by_cases hJ : Cap.magnitude T J = 0
  · exact ⟨0, (Int.natAbs_eq_zero.mp hJ).symm⟩
  have hone := signedLifts_aux_maximal (J := J) ⟨I, hI⟩ fun K hk ↦
    signedLifts_aux_exchange h hT hV hk hJ
  change (T.submatrix id J).det.natAbs = (1 : ℤ).natAbs at hone
  rcases Int.natAbs_eq_natAbs_iff.mp hone with he | he
  · exact ⟨1, he.symm⟩
  · exact ⟨-1, by rw [he]; simp⟩

end Charts

/-- Lemma B.1 (Signed lifts). The signed lifts of V are exactly the rational row spaces of
TU matrices giving V modulo two. Thus V is regular exactly when it has a signed lift.
Every signed lift has the same projection dimension as V on every set of coordinates. -/
theorem signedLifts (V : BinarySpace E) :
    (∀ U : RationalSpace E, SignedLift V U ↔
      ∃ (m : ℕ) (T : Matrix (Fin m) E ℤ), TU T ∧ row₂ T = V ∧ row T = U) ∧
    (Regular V ↔ ∃ U, SignedLift V U) ∧
    ∀ U : RationalSpace E, SignedLift V U →
      ∀ X : Set E, finrank ℚ (proj U X) = finrank (ZMod 2) (proj V X) := by
  have present {U : RationalSpace E} (hU : SignedLift V U) :
      ∃ (m : ℕ) (T : Matrix (Fin m) E ℤ), TU T ∧ row₂ T = V ∧ row T = U := by
    obtain ⟨m, T, I, hI, hT, hV⟩ := signedLifts_aux_initial hU
    exact ⟨m, T, signedLifts_aux_total hU hT hV hI, hV, hT.2⟩
  refine ⟨fun U ↦ ⟨present, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, T, hT, rfl, rfl⟩
    exact (signedLifts_aux_tu T hT).1
  · rintro ⟨_, T, hT, rfl⟩
    exact ⟨row T, (signedLifts_aux_tu T hT).1⟩
  · rintro ⟨U, hU⟩
    obtain ⟨m, T, hT, hV, _⟩ := present hU
    exact ⟨m, T, hT, hV⟩
  · intro U hU
    obtain ⟨_, T, hT, rfl, rfl⟩ := present hU
    exact (signedLifts_aux_tu T hT).2

end GroupOptimization.DeltaModularIP
