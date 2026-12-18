import GroupOptimization.GroupConstrainedIP.Programs.Answers
import Challenges.GroupConstrainedIP.RowIntervals
import GroupOptimization.GroupConstrainedIP.OrderedEquations
import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Bounds

/-!
# Corollary 1.2. Additional constraints bounded on circuits
-/

noncomputable section

namespace GroupOptimization

namespace Polyhedra

open Matrix

/-- Section 2.2 (Decomposing a displacement into circuits) and Corollary 1.2.
A circuit f of ker T is primitive and has minimal nonempty support.
Clearing denominators lets us test support minimality on integral vectors. -/
def Circuit {I J : Type} [Fintype J] (T : Matrix I J ℤ) (f : J → ℤ) : Prop :=
  GroupConstrainedIP.CircuitIn id {w | T *ᵥ w = 0} f

end Polyhedra

namespace IP.AdditionalRows

open Polyhedra Matrix

variable {p n : ℕ} (Q : AdditionalRows n)

/-- Each wᵢ in Corollary 1.2 has magnitude at most β on every circuit f of ker T. -/
def BoundedOnCircuits (T : Mat ℤ p n) (β : ℕ) : Prop :=
  ∀ i f, Circuit T f → |(Q.w *ᵥ f) i| ≤ (β : ℤ)

/-- Corollary 1.2 imposes the extra intervals on points and their homogeneous bounds
on improving directions in (1.1). -/
def Correct {G : Type} [AddCommGroup G] (P : Instance p n G) : Answer n → Prop :=
  Outcome (fun x ↦ P.Feasible x ∧ Q.Allows x)
    (fun d ↦ P.Recession d ∧ Q.Direction d ∧ evaluate P.γ d = 0) (evaluate P.c)

end IP.AdditionalRows

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP

open Matrix Circuits GroupSFM
open scoped Classical

section
variable {p n r k β : ℕ}

/-- Complete a column basis by unit rows. Its adjugate column at a unit row
is a primitive fundamental circuit after extension by zero. -/
private theorem constraintsBoundedOnCircuits_aux_fundamental
    {T : Mat ℤ p n} (ht : TotallyUnimodular T)
    {g : Fin r → Fin n} (hg : Function.Injective g)
    (B : Mat ℤ r r) (hb : B.det ≠ 0) (j : Fin r) (hj : Deleted.UnitRow (B j))
    (rows : ∀ i, (∃ t, B i = T t ∘ g) ∨ Deleted.UnitRow (B i))
    (span : ∀ v, (∀ i, i ≠ j → B i ⬝ᵥ v = 0) → ∀ t, (T t ∘ g) ⬝ᵥ v = 0)
    (w : Vec ℤ n) (hw : ∀ f, Polyhedra.Circuit T f → |w ⬝ᵥ f| ≤ (β : ℤ)) :
    (B.updateRow j (w ∘ g)).det.natAbs ≤ β := by
  let v := B.adjugate.col j
  have hv (i) : B i ⬝ᵥ v = if i = j then B.det else 0 := by
    change (B * B.adjugate) i j = _
    rw [mul_adjugate]
    simp [Matrix.one_apply]
  have hz (i) (hi : i ≠ j) : B i ⬝ᵥ v = 0 := by rw [hv, ite_eq_right hi]
  let f := Function.extend g v (0 : Vec ℤ n)
  have hf (i) : f (g i) = v i := hg.extend_apply _ _ _
  have off (i) (hi : i ∉ Set.range g) : f i = 0 := Function.extend_apply' _ _ _ hi
  have dot (u y : Vec ℤ n) (h : ∀ i, i ∉ Set.range g → y i = 0) :
      (u ∘ g) ⬝ᵥ (y ∘ g) = u ⬝ᵥ y :=
    Fintype.sum_of_injective g hg _ _ (fun i hi ↦ by rw [h i hi, mul_zero]) (fun _ ↦ rfl)
  have dotf (u : Vec ℤ n) : (u ∘ g) ⬝ᵥ v = u ⬝ᵥ f := by
    simpa only [show f ∘ g = v from funext hf] using dot u f off
  obtain ⟨a,ha⟩ := hj
  have hunit : (f (g a)).natAbs = 1 := by
    have h := hv j
    rw [ha, single_dotProduct, one_mul, ite_eq_left rfl] at h
    rw [hf, h]
    exact le_antisymm (Deleted.Extra.units_sub (Deleted.Extra.tu_all ht) rows)
      (Int.natAbs_pos.mpr hb)
  have hc : Polyhedra.Circuit T f := by
    refine ⟨fun he ↦ ?_, ?_, ?_, ?_⟩
    · simp [he] at hunit
    · exact funext fun i ↦ (dotf _).symm.trans (span v hz i)
    · apply Nat.eq_one_of_dvd_one
      exact hunit ▸ Finset.gcd_dvd (f := fun i ↦ (f i).natAbs) (Finset.mem_univ (g a))
    intro y hy ht' hs
    change T *ᵥ y = 0 at ht'
    have zy (i) (h : f i = 0) : y i = 0 := by
      by_contra h'
      exact hs (show i ∈ Function.support y from h') h
    have oy (i) (h : i ∉ Set.range g) : y i = 0 := zy i (off i h)
    have byz (i) (hi : i ≠ j) : B i ⬝ᵥ (y ∘ g) = 0 := by
      rcases rows i with ⟨t,h⟩ | ⟨t,h⟩
      · rw [h, dot _ _ oy]
        exact congrFun ht' t
      have h0 := hz i hi
      rw [h,single_dotProduct,one_mul] at h0 ⊢
      exact zy (g t) ((hf t).trans h0)
    let c := B j ⬝ᵥ (y ∘ g)
    have hn : c ≠ 0 := by
      intro he
      have hh : B *ᵥ (y ∘ g) = 0 := by
        ext i
        by_cases hi : i = j
        · subst i; exact he
        exact byz _ hi
      have hy' := mulVec_injective_of_det_ne_zero hb (hh.trans B.mulVec_zero.symm)
      apply hy
      ext i
      by_cases hi : i ∈ Set.range g
      · obtain ⟨t,rfl⟩ := hi
        exact congrFun hy' t
      exact oy _ hi
    have eq : B.det • (y ∘ g) = c • v := by
      apply mulVec_injective_of_det_ne_zero hb
      rw [mulVec_smul, mulVec_smul]
      ext i
      change B.det * (B i ⬝ᵥ (y ∘ g)) = c * (B i ⬝ᵥ v)
      rw [hv]
      split_ifs with hi
      · subst i; exact mul_comm _ _
      rw [byz _ hi, mul_zero, mul_zero]
    refine hs.antisymm ?_
    intro i hi
    by_cases h : i ∈ Set.range g
    · obtain ⟨a,rfl⟩ := h
      intro he
      have hx : B.det * y (g a) = c * v a := congrFun eq a
      rw [he, mul_zero] at hx
      exact hi ((hf a).trans ((mul_eq_zero.mp hx.symm).resolve_left hn))
    exact False.elim (hi (off _ h))
  have det : (B.updateRow j (w ∘ g)).det = (w ∘ g) ⬝ᵥ v := by
    have h : (B.updateRow j (w ∘ g))ᵀ = Bᵀ.updateCol j (w ∘ g) := by
      ext i l
      simp [updateRow_apply,updateCol_apply]
    rw [← det_transpose,h,← cramer_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
    exact dotProduct_comm _ _
  rw [det, dotf]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact hw f hc

/-- Expand along the marked rows against a completion of the initial basis.
Only marked positions contribute, and each exchange costs at most β. -/
private theorem constraintsBoundedOnCircuits_aux_minor
    {T : Mat ℤ p n} (ht : TotallyUnimodular T)
    {g : Fin r → Fin n} (hg : Function.Injective g)
    (s : Finset (Fin r)) (A : Mat ℤ r r)
    (hs : ∀ i ∈ s, ∃ w : Vec ℤ n, A i = w ∘ g ∧
      ∀ f, Polyhedra.Circuit T f → |w ⬝ᵥ f| ≤ (β : ℤ))
    (ho : ∀ i ∉ s, (∃ t, A i = T t ∘ g) ∨ Deleted.UnitRow (A i))
    (span : ∀ v, (∀ i ∉ s, A i ⬝ᵥ v = 0) → ∀ t, (T t ∘ g) ⬝ᵥ v = 0) :
    A.det.natAbs ≤ s.card.factorial * β^s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simpa using Deleted.Extra.units_sub (Deleted.Extra.tu_all ht) (g := g) (B := A)
      (fun i ↦ ho i (by simp))
  | @insert i s hi ih =>
    by_cases he : A.det = 0
    · simp [he]
    let S := insert i s
    obtain ⟨B,hb,hu,heq⟩ := Deleted.complete A he S
    have good (j) : (∃ t, B j = T t ∘ g) ∨ Deleted.UnitRow (B j) := by
      by_cases hj : j ∈ S
      · exact Or.inr (hu j hj)
      rw [heq j hj]
      exact ho j hj
    let z := fun j ↦ (B.updateRow j (A i)).det * (A.updateRow i (B j)).det
    have val : A.det * B.det = ∑ j ∈ S, z j := by
      rw [Deleted.exchange]
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hn : j ≠ i := fun e ↦ hj (e ▸ Finset.mem_insert_self ..)
      simp [z,heq j hj,det_updateRow_eq_zero hn]
    have bound (j) (hj : j ∈ S) : (z j).natAbs ≤ β * (s.card.factorial * β^s.card) := by
      unfold z
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul
      · obtain ⟨w,hw,hf⟩ := hs i (Finset.mem_insert_self ..)
        rw [hw]
        apply constraintsBoundedOnCircuits_aux_fundamental ht hg B hb j (hu j hj) good _ w hf
        intro v hv
        apply span
        intro a ha
        rw [← heq a ha]
        exact hv a (fun h ↦ ha (h ▸ hj))
      apply ih
      · intro a ha
        rw [updateRow_ne (show a ≠ i from fun e ↦ hi (e ▸ ha))]
        exact hs a (Finset.mem_insert_of_mem ha)
      · intro a ha
        by_cases h : a = i
        · subst a; rw [updateRow_self]; exact good _
        rw [updateRow_ne h]
        exact ho a (by simp [ha,h])
      intro v hv
      apply span
      intro a ha
      simp only [Finset.mem_insert, not_or] at ha
      simpa only [updateRow_ne ha.1] using hv a ha.2
    have le : A.det.natAbs ≤ (A.det * B.det).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)
    rw [val] at le
    have up : (∑ j ∈ S, z j).natAbs ≤ ∑ j ∈ S, (z j).natAbs := by
      apply Int.ofNat_le.mp
      simpa [Int.natCast_natAbs] using (Finset.abs_sum_le_sum_abs z S)
    refine (le.trans up).trans ((Finset.sum_le_sum bound).trans ?_)
    simp only [Finset.sum_const,smul_eq_mul,S,Finset.card_insert_of_notMem hi,
      Nat.factorial_succ,pow_succ]
    exact le_of_eq (by ring)

/-- Retain a basis of the initial rows before extending it with added rows. -/
private theorem constraintsBoundedOnCircuits_aux_height
    {T : Mat ℤ p n} (ht : TotallyUnimodular T) (hβ : 0 < β)
    (W : Mat ℤ k n) (hw : ∀ i f, Polyhedra.Circuit T f → |W i ⬝ᵥ f| ≤ (β : ℤ)) :
    μ (columns (T.fromRows W)ᵀ) ≤ k.factorial * β^k := by
  let H := T.fromRows W
  let Y := (realMat Hᵀ).col
  let U := Set.range (Sum.inl : Fin p → Fin p ⊕ Fin k)
  obtain ⟨a,ha,_,hs,hl⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ Y) (Set.empty_subset U)
  obtain ⟨b,hb,hab,hspan,hli⟩ := exists_linearIndepOn_extension hl (Set.subset_univ a)
  let r := Fintype.card b
  let e := (Fintype.equivFin b).symm
  let f : Fin r → Fin p ⊕ Fin k := Subtype.val ∘ e
  let C := Hᵀ.submatrix id f
  have full : MinorBounds.Full C := hli.comp e e.injective
  have col : columns C = columns Hᵀ := by
    have eq : Set.range (realMat C).col = Y '' b := by
      change Set.range ((Y ∘ (Subtype.val : b → _)) ∘ e) = _
      rw [e.surjective.range_comp, Set.range_comp, Subtype.range_coe]
    rw [columns,columns,range_mulVecLin,range_mulVecLin,eq]
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr (by rw [← Set.image_univ]; exact hspan))
  change μ (columns Hᵀ) ≤ _
  rw [← col,full.mu_eq]
  apply (Nat.div_le_self ..).trans
  apply Finset.sup_le
  intro g _
  by_cases hn : MinorBounds.orderedDet C g = 0
  · simp [MinorBounds.magn,hn]
  have hg := MinorBounds.injective_of_det hn
  let s := Finset.univ.filter fun i ↦ (f i).isRight
  have size : s.card ≤ k := by
    have hsub : s.image f ⊆ Finset.univ.image (Sum.inr : Fin k → Fin p ⊕ Fin k) := by
      intro t ht'
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht'
      have hi' := (Finset.mem_filter.mp hi).2
      cases h : f i with
      | inl l => simp [h] at hi'
      | inr l => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
    rw [← Finset.card_image_of_injective _ hinj]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have det : MinorBounds.orderedDet C g = (H.submatrix f g).det :=
    det_transpose (H.submatrix f g)
  rw [MinorBounds.magn,det]
  refine (constraintsBoundedOnCircuits_aux_minor (β := β) ht hg s _ ?_ ?_ ?_).trans
    (Nat.mul_le_mul (Nat.factorial_le size) (Nat.pow_le_pow_right hβ size))
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    cases h : f i with
    | inl j => simp [h] at hi'
    | inr j => exact ⟨W j,funext fun l ↦ by rw [submatrix_apply,h]; rfl,hw j⟩
  · intro i hi
    cases h : f i with
    | inl j => exact Or.inl ⟨j,funext fun l ↦ by rw [submatrix_apply,h]; rfl⟩
    | inr j => simp [s,h] at hi
  intro v hv t
  let L : Vec ℝ n →ₗ[ℝ] ℝ := (dotProductEquiv ℝ (Fin r) (MinorBounds.realVec v)).comp
    (LinearMap.funLeft ℝ ℝ g)
  have cast (i) : L (Y i) = ((H i ∘ g ⬝ᵥ v : ℤ) : ℝ) := by
    change MinorBounds.realVec v ⬝ᵥ (Y i ∘ g) = _
    rw [dotProduct_comm]
    simp [dotProduct,Y,realMat,col_apply,H]
  have le : Submodule.span ℝ (Y '' a) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨u,rfl⟩ := ha hi
    obtain ⟨j,hj⟩ := e.surjective ⟨.inl u,hab hi⟩
    have h : f j = .inl u := congrArg Subtype.val hj
    have he := hv j (by simp [s,h])
    change (H (f j) ∘ g) ⬝ᵥ v = 0 at he
    rw [h] at he
    change L (Y (.inl u)) = 0
    rw [cast,he,Int.cast_zero]
  have hu : Y (.inl t) ∈ Submodule.span ℝ (Y '' a) := hs ⟨_,⟨t,rfl⟩,rfl⟩
  have h := LinearMap.mem_ker.mp (le hu)
  rw [cast,Int.cast_eq_zero] at h
  exact h

private def constraintsBoundedOnCircuits_aux_pad (T : Mat ℤ p n) (k : ℕ) :
    Mat ℤ p (n+k) := Matrix.of fun i ↦ Fin.append (T i) (0 : Vec ℤ k)

private def constraintsBoundedOnCircuits_aux_front {α : Type}
    (y : Vec α (n+k)) : Vec α n := fun i ↦ y (i.castAdd k)

private def constraintsBoundedOnCircuits_aux_tail {α : Type}
    (y : Vec α (n+k)) : Vec α k := fun i ↦ y (i.natAdd n)

local notation "padT" => constraintsBoundedOnCircuits_aux_pad
local notation "front" => constraintsBoundedOnCircuits_aux_front
local notation "back" => constraintsBoundedOnCircuits_aux_tail

private theorem constraintsBoundedOnCircuits_aux_tu {T : Mat ℤ p n}
    (ht : TotallyUnimodular T) (k : ℕ) : TotallyUnimodular (padT T k) := by
  have eq : padT T k = (T.fromCols (0 : Mat ℤ p k)).submatrix id finSumFinEquiv.symm := by
    ext i j
    induction j using Fin.addCases <;>
      simp [constraintsBoundedOnCircuits_aux_pad]
  rw [eq]
  exact ((fromCols_replicateCol0_isTotallyUnimodular_iff (n' := Fin k) T).mpr ht).submatrix
    id finSumFinEquiv.symm

private theorem constraintsBoundedOnCircuits_aux_dot (a : Vec ℤ n) (b : Vec ℤ k)
    (y : Vec ℤ (n+k)) : Fin.append a b ⬝ᵥ y = a ⬝ᵥ front y + b ⬝ᵥ back y := by
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

private theorem constraintsBoundedOnCircuits_aux_mul (T : Mat ℤ p n) (y : Vec ℤ (n+k)) :
    padT T k *ᵥ y = T *ᵥ front y := by
  ext i
  change Fin.append (T i) (0 : Vec ℤ k) ⬝ᵥ y = _
  rw [constraintsBoundedOnCircuits_aux_dot, zero_dotProduct,add_zero]
  rfl

private theorem constraintsBoundedOnCircuits_aux_eval {G : Type} [AddCommGroup G]
    (a : Vec G n) (y : Vec ℤ (n+k)) :
    evaluate (Fin.append a (0 : Vec G k)) y = evaluate a (front y) := by
  simp only [evaluate,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Pi.zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
  rfl

private theorem constraintsBoundedOnCircuits_aux_circuit {T : Mat ℤ p n}
    {y : Vec ℤ (n+k)} (hy : Polyhedra.Circuit (padT T k) y) :
    (Polyhedra.Circuit T (front y) ∧ back y = 0) ∨
      (front y = 0 ∧ ∀ i, (back y i).natAbs ≤ 1) := by
  obtain ⟨hn,hz,hg,hs⟩ := hy
  change padT T k *ᵥ y = 0 at hz
  rw [constraintsBoundedOnCircuits_aux_mul] at hz
  by_cases h : back y = 0
  · left
    refine ⟨⟨?_,hz,?_,?_⟩, h⟩
    · intro he
      apply hn
      ext i
      induction i using Fin.addCases with
      | left i => exact congrFun he i
      | right i => exact congrFun h i
    · apply Nat.eq_one_of_dvd_one
      rw [← hg]
      apply Finset.dvd_gcd
      intro i _
      induction i using Fin.addCases with
      | left i => exact Finset.gcd_dvd (f := fun j ↦ (front y j).natAbs) (Finset.mem_univ i)
      | right i =>
        change _ ∣ (back y i).natAbs
        simp [h]
    intro z hne hk hsub
    let v := Fin.append z (0 : Vec ℤ k)
    have hv (i) : v (i.castAdd k) = z i := Fin.append_left ..
    have he := hs v (fun he ↦ hne (funext fun i ↦ (hv i).symm.trans (congrFun he _)))
    have hkv : padT T k *ᵥ v = 0 := by
      rw [constraintsBoundedOnCircuits_aux_mul,show front v = z from funext hv]
      exact hk
    have hvs : Function.support v ⊆ Function.support y := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        rw [Function.mem_support,hv]
        exact fun hi ↦ hsub (show i ∈ Function.support z from hi)
      | right i => simp [Function.mem_support,v]
    refine hsub.antisymm (fun i hi ↦ ?_)
    have hm : i.castAdd k ∈ Function.support y := hi
    rw [← he hkv hvs,Function.mem_support,hv] at hm
    exact hm
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let a := i.natAdd n
  let v : Vec ℤ (n+k) := Pi.single a 1
  have vo (j) (hj : j ≠ a) : v j = 0 := Pi.single_eq_of_ne hj _
  have hf : front v = 0 := by
    ext j
    exact vo (j.castAdd k) (by intro he; have : j.val = n+i.val := congrArg Fin.val he; omega)
  have hkv : padT T k *ᵥ v = 0 := by rw [constraintsBoundedOnCircuits_aux_mul,hf,mulVec_zero]
  have he := hs v (by intro he; simpa [v] using congrFun he a) hkv (by
    intro j hj
    by_cases hja : j = a
    · subst j; exact hi
    exact False.elim (hj (vo j hja)))
  have off (j) (hj : j ≠ a) : y j = 0 := by
    by_contra hy
    have hm : j ∈ Function.support y := hy
    rw [← he] at hm
    exact hm (vo j hj)
  refine ⟨funext fun j ↦ off (j.castAdd k) (by intro he; have : j.val = n+i.val := congrArg Fin.val he; omega), fun j ↦ ?_⟩
  by_cases hj : j.natAdd n = a
  · apply le_of_eq
    apply Nat.eq_one_of_dvd_one
    rw [← hg]
    apply Finset.dvd_gcd
    intro l _
    by_cases hl : l = a
    · rw [hl,← hj]; exact dvd_refl _
    simp [off _ hl]
  change (y _).natAbs ≤ 1
  simp [off _ hj]

private def constraintsBoundedOnCircuits_aux_lift (I : Center.Data) (Q : AdditionalRows I.n) :
    Center.Data where
  p := I.p
  n := I.n + Q.count
  L := ⟨I.L.m,I.L.G,I.L.add,I.L.e,Fin.append I.L.γ 0,I.L.r⟩
  sys := ⟨padT I.sys.T Q.count,I.sys.b,Fin.append I.sys.lower Q.lower,
    Fin.append I.sys.upper Q.upper⟩
  c := ⟨Fin.append I.c.num 0,Fin.append I.c.den (fun _ ↦ 1),by
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right]
    exact ⟨I.c.pos,fun _ ↦ Nat.one_pos⟩⟩

/-- Unused slots in the ordered list impose the equation 0 = 0. -/
private def constraintsBoundedOnCircuits_aux_rows (Q : AdditionalRows n) (j : Fin k) :
    OrderedRow (n+Q.count) :=
  ⟨if h : j.val < Q.count then
    Fin.append (Q.w ⟨j.val,h⟩) (-Pi.single ⟨j.val,h⟩ 1) else 0,0,1,Nat.one_pos⟩

local notation "expandIP" => constraintsBoundedOnCircuits_aux_lift
local notation "eqRows" => constraintsBoundedOnCircuits_aux_rows

private theorem constraintsBoundedOnCircuits_aux_read (Q : AdditionalRows n)
    (j : Fin k) (h : j.val < Q.count) (y : Vec ℤ (n+Q.count)) :
    (eqRows Q j).w ⬝ᵥ y = (Q.w *ᵥ front y) ⟨j.val,h⟩ - back y ⟨j.val,h⟩ := by
  simp only [constraintsBoundedOnCircuits_aux_rows,dite_eq_left h,
    constraintsBoundedOnCircuits_aux_dot,neg_dotProduct,single_dotProduct,one_mul,sub_eq_add_neg]
  rfl

private theorem constraintsBoundedOnCircuits_aux_prefix
    (I : Center.Data) (Q : AdditionalRows I.n) (ht : TotallyUnimodular I.sys.T)
    (hw : Q.BoundedOnCircuits I.sys.T β) (k : ℕ) :
    OrderedRow.PrefixBounds (expandIP I Q).sys.T (k := k) (eqRows Q)
      (k.factorial * (max 1 β)^k) := by
  intro i hi
  have hp : 0 < max 1 β := by omega
  let W : Mat ℤ i (I.n+Q.count) := Matrix.of fun j ↦ (eqRows Q (j.castLE hi)).w
  apply le_trans (constraintsBoundedOnCircuits_aux_height
    (constraintsBoundedOnCircuits_aux_tu ht Q.count) hp W ?_)
  · exact Nat.mul_le_mul (Nat.factorial_le hi) (Nat.pow_le_pow_right hp hi)
  intro j f hf
  let a := j.castLE hi
  change |(eqRows Q a).w ⬝ᵥ f| ≤ _
  by_cases h : a.val < Q.count
  · rw [constraintsBoundedOnCircuits_aux_read Q a h]
    rcases constraintsBoundedOnCircuits_aux_circuit hf with ⟨hc,hz⟩|⟨hz,hc⟩
    · rw [hz,Pi.zero_apply,sub_zero]
      exact (hw _ _ hc).trans (by omega)
    rw [hz,mulVec_zero,Pi.zero_apply,zero_sub,abs_neg,← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr ((hc _).trans (le_max_left _ _))
  simp [constraintsBoundedOnCircuits_aux_rows,h]

private theorem constraintsBoundedOnCircuits_aux_readings (Q : AdditionalRows n) (hk : Q.count ≤ k)
    (y : Vec ℤ (n+Q.count)) :
    (∀ j : Fin k, (eqRows Q j).w ⬝ᵥ y = 0) ↔ back y = Q.w *ᵥ front y := by
  constructor
  · intro h
    ext i
    have he := h (i.castLE hk)
    rw [constraintsBoundedOnCircuits_aux_read Q (i.castLE hk) i.isLt] at he
    exact (sub_eq_zero.mp he).symm
  intro h j
  by_cases hj : j.val < Q.count
  · rw [constraintsBoundedOnCircuits_aux_read Q j hj,h,sub_self]
  simp [constraintsBoundedOnCircuits_aux_rows,hj]

local notation "projAns" => AnswerProjection.project

private theorem constraintsBoundedOnCircuits_aux_correct (I : Center.Data) (Q : AdditionalRows I.n)
    (hk : Q.count ≤ k) (a : Answer (I.n + Q.count))
    (ha : OrderedRow.Correct (expandIP I Q) (k := k) (eqRows Q) a) :
    Q.Correct I.problem (projAns a) := by
  let J := expandIP I Q
  have feas (y : Vec ℤ (I.n+Q.count)) :
      (J.problem.Feasible y ∧ ∀ j : Fin k,
        ((eqRows Q j).den : ℤ) * ((eqRows Q j).w ⬝ᵥ y) = (eqRows Q j).num) ↔
      (I.problem.Feasible (front y) ∧ Q.Allows (front y)) ∧ back y = Q.w *ᵥ front y := by
    change (((padT I.sys.T Q.count *ᵥ y = I.sys.b ∧
      Within (Fin.append I.sys.lower Q.lower) (Fin.append I.sys.upper Q.upper) y) ∧
      evaluate (Fin.append I.L.γ (0 : Vec I.L.G Q.count)) y = I.L.r) ∧
      ∀ j : Fin k, ((1 : ℕ) : ℤ) * ((eqRows Q j).w ⬝ᵥ y) = 0) ↔ _
    simp only [Nat.cast_one,one_mul,constraintsBoundedOnCircuits_aux_readings Q hk,
      constraintsBoundedOnCircuits_aux_eval,constraintsBoundedOnCircuits_aux_mul,
      Within,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    constructor
    · rintro ⟨⟨⟨ht,⟨hl,hl'⟩,hu,hu'⟩,hg⟩,he⟩
      refine ⟨⟨⟨⟨ht,hl,hu⟩,hg⟩,?_⟩,he⟩
      rw [AdditionalRows.Allows,← he]
      exact ⟨hl',hu'⟩
    rintro ⟨⟨⟨⟨ht,hl,hu⟩,hg⟩,hq⟩,he⟩
    rw [AdditionalRows.Allows,← he] at hq
    exact ⟨⟨⟨ht,⟨hl,hq.1⟩,hu,hq.2⟩,hg⟩,he⟩
  let ext := fun x ↦ Fin.append x (Q.w *ᵥ x)
  have ex (x) : front (ext x) = x := funext fun _ ↦ Fin.append_left ..
  have ey (x) : back (ext x) = Q.w *ᵥ x := funext fun _ ↦ Fin.append_right ..
  have cost (y : Vec ℤ (I.n+Q.count)) : evaluate J.c.val y = evaluate I.c.val (front y) := by
    have eq : J.c.val = Fin.append I.c.val (0 : Vec ℚ Q.count) := by
      dsimp only [J,constraintsBoundedOnCircuits_aux_lift]
      rw [funext_iff,Fin.forall_fin_add]
      simp [Fractions.val]
    rw [eq]
    exact constraintsBoundedOnCircuits_aux_eval I.c.val y
  cases a with
  | infeasible =>
    intro x hx
    apply ha (ext x)
    exact (feas _).mpr (by rw [ex,ey]; exact ⟨hx,rfl⟩)
  | optimal y =>
    refine ⟨((feas y).mp ha.1).1, fun x hx ↦ ?_⟩
    have le : evaluate J.c.val y ≤ evaluate J.c.val (ext x) :=
      ha.2 _ ((feas _).mpr (by rw [ex,ey]; exact ⟨hx,rfl⟩))
    rw [cost,cost,ex] at le
    exact le
  | unbounded y d =>
    obtain ⟨hy,⟨⟨ht,hl,hu⟩,hg,hw⟩,hc⟩ := ha
    have he := (constraintsBoundedOnCircuits_aux_readings Q hk d).mp hw
    simp only [constraintsBoundedOnCircuits_aux_lift,Fin.forall_fin_add,
      Fin.append_left,Fin.append_right] at hl hu
    have ht' := (constraintsBoundedOnCircuits_aux_mul I.sys.T d).symm.trans ht
    have hg' := (constraintsBoundedOnCircuits_aux_eval I.L.γ d).symm.trans hg
    refine ⟨((feas y).mp hy).1,⟨⟨ht',hl.1,hu.1⟩,?_,hg'⟩,(cost d).symm.trans_lt hc⟩
    change AdditionalRows.Direction Q (front d)
    rw [AdditionalRows.Direction,← he]
    exact ⟨hl.2,hu.2⟩

open Certificates

private def constraintsBoundedOnCircuits_aux_query (k : ℕ)
    (I : Center.Data) (Q : AdditionalRows I.n) : Value :=
  .pair (expandIP I Q).input (.vec k fun j ↦ (eqRows Q j).input)

local notation "queryIP" => constraintsBoundedOnCircuits_aux_query

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Center.Data} {Q : ∀ u, AdditionalRows (I u).n}

private theorem constraintsBoundedOnCircuits_aux_rowsProgram (k : ℕ)
    (h : SP E (fun u ↦ (Q u).input (I u).input)) :
    SP E (fun u ↦ .vec k fun j ↦ (eqRows (Q u) j).input) := by
  have hw := h.snd.fst
  have hn := h.fst.fst.snd.fst.len
  refine (Run.const E k).vec fun D l hj ↦ ?_
  have w : SP D (fun j ↦ .integerVector (eqRows (Q j.1) j.2).w) := by
    apply (hj.lt (hw.len.pull l)).branchOn
    · intro F r
      let a := fun i : {j : Steps (fun _ : Ω ↦ k) // j.2.val < (Q j.1).count} ↦
        (⟨i.1.2.val,i.2⟩ : Fin (Q i.1.1).count)
      have x := (hw.pull (r.trans l)).get (i := a) (hj.pull r)
      have y : SP F (fun i ↦ .integerVector (-Pi.single (a i) (1 : ℤ))) := by
        refine (hw.len.pull (r.trans l)).vector fun G s hb ↦ ?_
        have eq := hb.eqFin (E := G) (i := fun i ↦ i.2) (j := fun i ↦ a i.1) ((hj.pull r).pull s)
        exact (eq.iteQ (.oneQ G) (.zeroQ G)).negQ.congr fun i ↦ by simp [Pi.single_apply]
      exact (appendProgram (E := F) (b := fun i ↦ (Q i.1.1).w (a i))
        (d := fun i ↦ -Pi.single (a i) 1) x y).congr fun i ↦ by
          simp only [constraintsBoundedOnCircuits_aux_rows,dite_eq_left i.2,a]
    intro F r
    exact (zeroProgram ((hn.add hw.len).pull (r.trans l))).congr fun i ↦ by
      simp only [constraintsBoundedOnCircuits_aux_rows,dite_eq_right i.2]
  exact w.both (((Run.zeroQ D).both (Run.oneQ D)).congr fun i ↦ by
    simp [constraintsBoundedOnCircuits_aux_rows])

private theorem constraintsBoundedOnCircuits_aux_prepare (k : ℕ)
    (h : SP E (fun u ↦ (Q u).input (I u).input)) :
    SP E (fun u ↦ queryIP k (I u) (Q u)) := by
  have hk := h.snd.fst.len
  have ht := h.fst.fst
  have hz : SP E (fun u ↦ .labels (I u).L.e (0 : Vec (I u).L.G (Q u).count)) :=
    hk.vec fun _ l _ ↦ (Run.labellingGroup (L := fun u ↦ (I u).L) ht).fst.pull l
  have labels := Run.concat (U := fun u ↦ (I u).L.G)
    (encode := fun u ↦ Value.groupIndex (I u).L.e)
    (x := fun u ↦ (I u).L.γ) (y := fun u ↦ (0 : Vec (I u).L.G (Q u).count)) ht.snd.fst hz
  have lab := ht.fst.both (labels.both ht.snd.snd)
  have ha := h.fst.snd.fst
  have mat : SP E (fun u ↦ .integerMatrix (padT (I u).sys.T (Q u).count)) := by
    refine ha.len.vec fun D l hi ↦ ?_
    exact appendProgram (E := D) (b := fun i ↦ (I i.1).sys.T i.2)
      (d := fun i ↦ (0 : Vec ℤ (Q i.1).count)) ((ha.pull l).get (i := fun i ↦ i.2) hi)
      ((zeroProgram hk).pull l)
  have hb := h.fst.snd.snd
  have lo := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).sys.lower) (y := fun u ↦ (Q u).lower) hb.snd.fst h.snd.snd.fst
  have up := Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
    (x := fun u ↦ (I u).sys.upper) (y := fun u ↦ (Q u).upper) hb.snd.snd.fst h.snd.snd.snd
  have hc := hb.snd.snd.snd
  have num := appendProgram (b := fun u ↦ (I u).c.num)
    (d := fun u ↦ (0 : Vec ℤ (Q u).count)) hc.fst (zeroProgram hk)
  have den := Run.concat (U := fun _ ↦ ℕ) (encode := fun _ i ↦ .rat i)
    (x := fun u ↦ (I u).c.den) (y := fun u _ ↦ 1) (n := fun u ↦ (Q u).count) hc.snd
    (hk.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp)
  have sys := mat.both (hb.fst.both (lo.both (up.both (num.both den))))
  exact (lab.both sys).both (constraintsBoundedOnCircuits_aux_rowsProgram (I := I) (Q := Q) k h)

end

/-- With no original variables the unique candidate is zero. Each missing
endpoint is encoded with the harmless comparison value zero. -/
private def constraintsBoundedOnCircuits_aux_empty (I : Center.Data) (Q : AdditionalRows I.n) :
    Answer I.n :=
  if (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ (∀ i, I.sys.b i = 0) ∧
      (∀ i, (Q.lower i).getD 0 ≤ 0) ∧ (∀ i, 0 ≤ (Q.upper i).getD 0)
  then .optimal I.c.num else .infeasible

local notation "emptyAns" => constraintsBoundedOnCircuits_aux_empty

private theorem constraintsBoundedOnCircuits_aux_emptyCorrect
    (I : Center.Data) (Q : AdditionalRows I.n) (h : I.n = 0) :
    Q.Correct I.problem (emptyAns I Q) := by
  have unique (x y : Vec ℤ I.n) : x = y := funext fun j ↦ by have := j.isLt; omega
  have iff (x : Vec ℤ I.n) : (I.problem.Feasible x ∧ Q.Allows x) ↔
      (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ (∀ i, I.sys.b i = 0) ∧
      (∀ i, (Q.lower i).getD 0 ≤ 0) ∧ (∀ i, 0 ≤ (Q.upper i).getD 0) := by
    have box : Within I.sys.lower I.sys.upper (0 : Vec ℤ I.n) := by
      constructor <;> intro i <;> have := i.isLt <;> omega
    have lo (u : Option ℤ) : (∀ b, u = some b → b ≤ 0) ↔ u.getD 0 ≤ 0 := by
      cases u <;> simp
    have up (u : Option ℤ) : (∀ b, u = some b → 0 ≤ b) ↔ 0 ≤ u.getD 0 := by
      cases u <;> simp
    have eq : ((0 : Vec ℤ I.p) = I.sys.b) ↔ ∀ i, I.sys.b i = 0 := by
      simp [funext_iff,eq_comm]
    rw [unique x 0]
    simp only [Instance.Feasible,Center.Data.problem,System.Contains,AdditionalRows.Allows,
      mulVec_zero,box,eq,evaluate,Pi.zero_apply,zero_smul,Finset.sum_const_zero,
      ← Fin.ext_iff,Equiv.apply_eq_iff_eq]
    simp only [Within, Pi.zero_apply,lo,up]
    tauto
  unfold constraintsBoundedOnCircuits_aux_empty
  split
  · rename_i ok
    refine ⟨(iff _).mpr ok,fun y _ ↦ ?_⟩
    rw [unique y I.c.num]
  rename_i hn
  exact fun x hx ↦ hn ((iff x).mp hx)

private theorem constraintsBoundedOnCircuits_aux_emptyProgram
    {Ω : Type*} {E : Env Ω} {I : Ω → Center.Data} {Q : ∀ u, AdditionalRows (I u).n}
    (hs : ∀ u, E.oracle u = silent)
    (he : E.src = fun u ↦ (Q u).input (I u).input) :
    Act E (fun u ↦ .ipAnswer (emptyAns (I u) (Q u))) := by
  have arg : Act E (fun u ↦ (Q u).input (I u).input) := Act.arg E he
  have h : Seed.SP E (fun u ↦ (Q u).input (I u).input) :=
    (Seed.Run.arg E).congr (congrFun he)
  have l := h.fst.fst
  have group := (Seed.labellingGroup (L := fun u ↦ (I u).L) l).fst.eq l.snd.snd
  have b := h.fst.snd.snd.fst
  have rhs : Seed.SP E (fun u ↦ .bit (decide (∀ i, (I u).sys.b i = 0))) := by
    refine b.len.all (R := fun u i ↦ (I u).sys.b i = 0) fun _ r hi ↦ ?_
    have t := (b.pull r).get (i := fun i ↦ i.2) hi
    exact (t.eqQ (t.subQ t)).iff fun _ ↦ by simp
  have low := h.snd.snd.fst
  have high := h.snd.snd.snd
  have lo : Seed.SP E (fun u ↦ .bit (decide (∀ i, ((Q u).lower i).getD 0 ≤ 0))) := by
    refine low.len.all (R := fun u i ↦ ((Q u).lower i).getD 0 ≤ 0) fun _ r hi ↦ ?_
    have t := ((low.pull r).get (i := fun i ↦ i.2) hi).snd
    exact (t.leQ (t.subQ t)).iff fun _ ↦ by simp
  have up : Seed.SP E (fun u ↦ .bit (decide (∀ i, 0 ≤ ((Q u).upper i).getD 0))) := by
    refine high.len.all (R := fun u i ↦ 0 ≤ ((Q u).upper i).getD 0) fun _ r hi ↦ ?_
    have t := ((high.pull r).get (i := fun i ↦ i.2) hi).snd
    exact ((t.subQ t).leQ t).iff fun _ ↦ by simp
  have test := group.conj (rhs.conj (lo.conj up))
  have yes := (Seed.Run.yes E).both ((Seed.Run.no E).both h.fst.snd.snd.snd.snd.snd.fst)
  have no := (Seed.Run.no E).both (Seed.Run.no E)
  have out : Seed.SP E (fun u ↦ .ipAnswer (emptyAns (I u) (Q u))) := by
    refine (test.ite yes no).congr fun u ↦ ?_
    unfold constraintsBoundedOnCircuits_aux_empty
    split <;> rfl
  obtain ⟨_,tab⟩ := arg.fst.fst.fst
  obtain ⟨_,same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  obtain ⟨_,run⟩ := Seed.Integral.discrete hs out
  rw [he] at run
  exact ⟨_,((init.comp init.out.first).pair same).comp run⟩

private theorem constraintsBoundedOnCircuits_aux_words {Ω : Type*}
    (I : Ω → Center.Data) (Q : ∀ u, AdditionalRows (I u).n)
    {size : Ω → ℕ} (hs : ∀ u, (I u).size + (Q u).count ≤ size u) :
    Time size (fun u ↦ ((Q u).input (I u).input).words) := by
  have le (u) : (I u).p + (I u).n + (I u).L.m + (Q u).count ≤ size u := hs u
  have hp : Time size (fun u ↦ (I u).p) := Small.base.mono fun u ↦ by have := le u; omega
  have hn : Time size (fun u ↦ (I u).n) := Small.base.mono fun u ↦ by have := le u; omega
  have hm : Time size (fun u ↦ (I u).L.m) := Small.base.mono fun u ↦ by have := le u; omega
  have hk : Time size (fun u ↦ (Q u).count) := Small.base.mono fun u ↦ by have := le u; omega
  let pair := fun {x y : Ω → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  let ends := fun {x : Ω → ℕ} (a : Time size x) ↦ pair (a.mul (.const 3)) a
  let mat := fun {x : Ω → ℕ} (a : Time size x) ↦ pair (a.mul (pair hn hn)) a
  have lab := pair (pair (hm.mul (pair (hm.mul hm) hm)) hm) (pair (pair (hn.mul hm) hn) hm)
  have cost := pair (pair hn hn) (pair hn hn)
  have base := pair lab (pair (mat hp) (pair (pair hp hp) (pair (ends hn) (pair (ends hn) cost))))
  refine (pair base (pair (mat hk) (pair (ends hk) (ends hk)))).mono fun u ↦ ?_
  have ew {n : ℕ} (v : Vec (Option ℤ) n) : (Value.ends v).words = n*3+n+1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have mw {m n : ℕ} (A : Mat ℤ m n) :
      (Value.integerMatrix A).words = m*(n+n+1)+m+1 := Value.mat_words (overQ A)
  simp only [AdditionalRows.input,Center.Data.input,Value.words,Value.fractions,
    Value.integerVector,ew,mw,Value.rats_words]
  have := labelWords (I u).L
  omega

/-- Bound the displayed query before charging any work of the equation solver. -/
private theorem constraintsBoundedOnCircuits_aux_width (k : ℕ) :
    ∃ b : ℕ, ∀ (I : Center.Data) (Q : AdditionalRows I.n),
      (queryIP k I Q).width ≤ (I.size + Q.count + (Q.input I.input).width + 2)^b := by
  let Ω := (I : Center.Data) × AdditionalRows I.n
  let src := fun u : Ω ↦ u.2.input u.1.input
  let s := fun u : Ω ↦ u.1.size + u.2.count
  let E := make s src (constraintsBoundedOnCircuits_aux_words (Ω := Ω) (size := s)
    (fun u ↦ u.1) (fun u ↦ u.2) (fun _ ↦ le_rfl))
  have h : SP E src := Run.arg E
  obtain ⟨b,p,t,he,_,hw⟩ := (constraintsBoundedOnCircuits_aux_prepare
    (E := E) (I := fun u ↦ u.1) (Q := fun u ↦ u.2) k h).width
  refine ⟨b,fun I Q ↦ ?_⟩
  let u : Ω := ⟨I,Q⟩
  exact (hw u (src u).width ⟨le_rfl,(WithLiterals.Exec.silent (he u)).2.le.trans (Nat.zero_le _)⟩).2

/-- Index executions by a possible reply to the single ordered-equations call.
The time and register allowances include this call only in the analysis. -/
private structure constraintsBoundedOnCircuits_aux_Trace (k : ℕ) (p : ICode) where
  I : Center.Data
  Q : AdditionalRows I.n
  t : Cost
  a : Answer (I.n + Q.count)
  run : I.n ≠ 0 → IExec p (queryIP k I Q) t (.ipAnswer a)

local notation "QueryTrace" => constraintsBoundedOnCircuits_aux_Trace

private def constraintsBoundedOnCircuits_aux_env (k : ℕ) (p : ICode) : Env (QueryTrace k p) where
  oracle := fun _ ↦ silent
  N := fun u ↦ u.I.size + u.Q.count + u.t.time
  src := fun u ↦ u.Q.input u.I.input
  pre := fun u B ↦ (u.Q.input u.I.input).width + u.t.bits ≤ B
  words := constraintsBoundedOnCircuits_aux_words (Ω := QueryTrace k p)
    (size := fun u ↦ u.I.size + u.Q.count + u.t.time) (fun u ↦ u.I) (fun u ↦ u.Q)
    (fun u ↦ Nat.le_add_right _ u.t.time)
  width := Small.budget fun _ _ h ↦ (Nat.le_add_right ..).trans h

private def constraintsBoundedOnCircuits_aux_output {k : ℕ} {p : ICode}
    (u : QueryTrace k p) : Answer u.I.n :=
  if u.I.n = 0 then emptyAns u.I u.Q else projAns u.a

local notation "rowEnv" => constraintsBoundedOnCircuits_aux_env
local notation "rowOut" => constraintsBoundedOnCircuits_aux_output

private theorem constraintsBoundedOnCircuits_aux_assemble (k : ℕ) (p : ICode) :
    Act (rowEnv k p) (fun u ↦ .ipAnswer (rowOut u)) := by
  let E := rowEnv k p
  let C := fun u : QueryTrace k p ↦ u.I.n = 0
  have h : Act E (fun u ↦ u.Q.input u.I.input) := Act.arg _ rfl
  apply h.fst.fst.snd.fst.len.byZero
  · have he (u : {u // C u}) : rowOut u.1 = emptyAns u.1.I u.1.Q := ite_eq_left u.2
    simp only [he]
    exact constraintsBoundedOnCircuits_aux_emptyProgram
      (E := E.on C) (I := fun u ↦ u.val.I) (Q := fun u ↦ u.val.Q) (fun _ ↦ rfl) rfl
  let D := E.on fun u ↦ ¬ C u
  let I := fun u : {u // ¬ C u} ↦ u.val.I
  let Q := fun u : {u // ¬ C u} ↦ u.val.Q
  have pos (u) : 0 < (I u).n := Nat.pos_of_ne_zero u.property
  have arg : Act D (fun u ↦ (Q u).input (I u).input) := Act.arg _ rfl
  have pre : Act D (fun u ↦ queryIP k (I u) (Q u)) := by
    apply Act.begin (E := D) (fun _ ↦ rfl) arg arg.fst.snd.snd.snd.snd.snd pos
    exact constraintsBoundedOnCircuits_aux_prepare (I := I) (Q := Q) k (Run.arg D)
  have call : Seed.Integral.Runs D.N D.pre (fun u ↦ queryIP k (I u) (Q u)) p
      (fun u ↦ .ipAnswer u.val.a) :=
    ⟨fun u ↦ u.val.t,fun u ↦ u.val.run u.property,Small.base.mono (fun _ ↦ Nat.le_add_left ..),
      Small.budget fun _ _ ht ↦ (Nat.le_add_left ..).trans ht⟩
  obtain ⟨_,prep⟩ := pre
  obtain ⟨_,same⟩ := arg
  have save := same.pair (prep.comp call)
  let src := fun u : {u // ¬ C u} ↦
    Value.pair ((Q u).input (I u).input) (.ipAnswer u.val.a)
  let F : Env {u // ¬ C u} := ⟨fun _ ↦ silent,D.N,src,D.pre,save.out.1,save.out.2⟩
  have post : Act F (fun u ↦ .ipAnswer (rowOut u.val)) := by
    have a : Act F src := Act.arg _ rfl
    apply Act.begin (E := F) (fun _ ↦ rfl) a a.fst.fst.snd.snd.snd.snd.snd pos
    have b : SP F src := Run.arg F
    have ans := AnswerProjection.restore (E := F) (n := fun u ↦ (I u).n)
      (r := fun u ↦ (Q u).count) (a := fun u ↦ u.val.a) b.fst.fst.fst.snd.fst.len b.snd
    exact ans.congr fun u ↦ by rw [constraintsBoundedOnCircuits_aux_output,ite_eq_right u.2]
  obtain ⟨_,restore⟩ := post
  exact ⟨_,save.comp restore⟩

private theorem constraintsBoundedOnCircuits_aux_wrapper (k : ℕ) (p : ICode) :
    ∃ (q : ICode) (d e : ℕ), ∀ (I : Center.Data) (Q : AdditionalRows I.n) (t : Cost)
      (a : Answer (I.n+Q.count)), (I.n ≠ 0 → IExec p (queryIP k I Q) t (.ipAnswer a)) →
      ∃ v, IExec q (Q.input I.input) v
        (.ipAnswer (if I.n = 0 then emptyAns I Q else projAns a)) ∧
        v.calls = 0 ∧ v.time ≤ (I.size + Q.count + t.time + 2)^d ∧
        v.bits ≤ (I.size + Q.count + t.time + ((Q.input I.input).width + t.bits) + 2)^e := by
  obtain ⟨q,c,hc,ht,e,hb⟩ := constraintsBoundedOnCircuits_aux_assemble k p
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,fun I Q t a ha ↦ ?_⟩
  let u : QueryTrace k p := ⟨I,Q,t,a,ha⟩
  exact ⟨c u,hc u,(Seed.Integral.noCalls (hc u)).1,hd u,hb u _ le_rfl⟩

/-- Charge the preprocessing, the single call and the output projection. Use
w = v = 0 for the time estimate, so large input registers affect only bits. -/
private theorem constraintsBoundedOnCircuits_aux_budget
    {x w t v b k d e C : ℕ} (hx : 2 ≤ x) (hw : w ≤ x^b)
    (ht : t ≤ C * (x+k)^d) (hv : v ≤ C * (x+k+w)^e) :
    x + t + v ≤ (1 + C * (k+2)^d + C * (k+2)^e) * x^((b+1)*(d+e+1)) := by
  have xp : 0 < x := by omega
  have xb : x ≤ x^(b+1) := Nat.le_self_pow (by omega) _
  have wb : w ≤ x^(b+1) := hw.trans (Nat.pow_le_pow_right xp (Nat.le_succ b))
  have kb := Nat.le_mul_of_pos_right k (pow_pos xp (b+1))
  have le : x + k + w ≤ (k+2) * x^(b+1) := by rw [Nat.add_mul]; omega
  have ex : x ≤ x^((b+1)*(d+e+1)) := Nat.le_self_pow (by positivity) _
  have bound (m : ℕ) (hm : m ≤ d + e + 1) :
      C * (x + k + w)^m ≤ C * (k+2)^m * x^((b+1)*(d+e+1)) := by
    apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left le m)).trans
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (Nat.mul_le_mul_left _ hm))
  rw [add_mul,add_mul,one_mul]
  have tt := ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_add_right (x+k) w) d))
  exact Nat.add_le_add (Nat.add_le_add ex (tt.trans (bound d (by omega))))
    (hv.trans (bound e (by omega)))

private theorem constraintsBoundedOnCircuits_aux_degrees {d e : ℕ → ℕ}
    (hd : Computable d) (he : Computable e) (b a : ℕ) :
    Computable (fun m ↦ ((b+1)*(d m+e m+1))*a) := by
  have add := Primrec₂.to_comp Primrec.nat_add
  have mul := Primrec₂.to_comp Primrec.nat_mul
  exact mul.comp (mul.comp (Computable.const (b+1))
    (add.comp (add.comp hd he) (Computable.const 1))) (Computable.const a)

/-- Corollary 1.2 (Additional constraints bounded on circuits).
For fixed k and β, one program extends Theorem 1.1 to at most k integral forms with interval
bounds, provided each form has magnitude at most β on every circuit of ker T.
For each fixed G the program runs in strongly polynomial time. The degrees for time and
register size are computable functions of |G|. -/
theorem constraintsBoundedOnCircuits (k β : ℕ) :
    ∃ (q : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : Center.Data) (Q : AdditionalRows I.n),
        (I.L.G ≃+ G) → Q.count ≤ k → TotallyUnimodular I.sys.T →
        Q.BoundedOnCircuits I.sys.T β →
        Solves q (d I.L.m) (e I.L.m) (I.size + Q.count) (Q.input I.input)
          (Q.Correct I.problem) C := by
  have hp : 0 < max 1 β := by omega
  obtain ⟨p,d,e,hd,he,solve⟩ := orderedEquations k (k.factorial * (max 1 β)^k)
    (Nat.mul_pos (Nat.factorial_pos _) (pow_pos hp _))
  obtain ⟨q,a,b,wrap⟩ := constraintsBoundedOnCircuits_aux_wrapper k p
  obtain ⟨r,hr⟩ := constraintsBoundedOnCircuits_aux_width k
  refine ⟨q,_,_,constraintsBoundedOnCircuits_aux_degrees hd he r a,
    constraintsBoundedOnCircuits_aux_degrees hd he r b,?_⟩
  intro G inst fin
  obtain ⟨C,hC⟩ := solve G
  let A := fun m ↦ 1 + C * (k+2)^(d m) + C * (k+2)^(e m)
  refine ⟨(A (Fintype.card G))^(a+b),?_⟩
  intro I Q iso hk ht hw
  let s := I.size + Q.count
  let w := (Q.input I.input).width
  let m := I.L.m
  have hm : Fintype.card G = m :=
    (Fintype.card_congr (I.L.e.trans iso.toEquiv)).symm.trans (Fintype.card_fin _)
  have main : ∃ (t : Cost) (y : Answer (I.n+Q.count)),
      (I.n ≠ 0 → IExec p (queryIP k I Q) t (.ipAnswer y)) ∧
      t.time ≤ C * (s+2+k)^(d m) ∧
      t.bits ≤ C * (s+w+2+k+(queryIP k I Q).width)^(e m) ∧
      Q.Correct I.problem (if I.n = 0 then emptyAns I Q else projAns y) := by
    by_cases hn : I.n = 0
    · refine ⟨⟨0,0,0,0⟩,.infeasible,fun h ↦ (h hn).elim,Nat.zero_le _,Nat.zero_le _,?_⟩
      rw [ite_eq_left hn]
      exact constraintsBoundedOnCircuits_aux_emptyCorrect I Q hn
    have run := hC (expandIP I Q) (eqRows Q) iso
      (constraintsBoundedOnCircuits_aux_tu ht Q.count)
      (constraintsBoundedOnCircuits_aux_prefix I Q ht hw k)
    change Solves p (d m) (e m) ((expandIP I Q).size + k) (queryIP k I Q)
      (OrderedRow.Correct (expandIP I Q) (k := k) (eqRows Q)) C at run
    obtain ⟨t,_,hex,_,htime,hbits,y,rfl,hy⟩ := run
    have sz : (expandIP I Q).size = s := by
      simp only [s,Center.Data.size,constraintsBoundedOnCircuits_aux_lift]
      omega
    rw [sz] at htime hbits
    refine ⟨t,y,fun _ ↦ hex,?_,?_,?_⟩
    · rw [show s+2+k = s+k+2 by omega]
      exact htime
    · exact hbits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [ite_eq_right hn]
    exact constraintsBoundedOnCircuits_aux_correct I Q hk y hy
  obtain ⟨t,y,hex,htime,hbits,hy⟩ := main
  obtain ⟨v,hv,hcall,hvt,hvb⟩ := wrap I Q t y hex
  have ha : 0 < A m := by unfold A; omega
  have time : s + t.time + 2 ≤ A m * (s+2)^((r+1)*(d m+e m+1)) := by
    have h := constraintsBoundedOnCircuits_aux_budget (b := r) (w := 0) (v := 0)
      (e := e m) (by omega) (Nat.zero_le _) htime (Nat.zero_le _)
    simpa only [A,add_zero,zero_add,add_assoc,add_comm,add_left_comm] using h
  have bits : s + t.time + (w+t.bits) + 2 ≤ A m * (s+w+2)^((r+1)*(d m+e m+1)) := by
    have ht' : t.time ≤ C * (s+w+2+k)^(d m) :=
      htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h := constraintsBoundedOnCircuits_aux_budget (by omega) (hr I Q) ht' hbits
    simpa only [A,s,w,add_assoc,add_comm,add_left_comm] using h
  refine ⟨v,_,hv,hcall,?_,?_,_,rfl,hy⟩
  · rw [hm]
    apply hvt.trans
    apply (Nat.pow_le_pow_left time a).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (Nat.le_add_right ..))
  rw [hm]
  apply hvb.trans
  apply (Nat.pow_le_pow_left bits b).trans
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (Nat.le_add_left ..))

end

end GroupConstrainedIP

end GroupOptimization
