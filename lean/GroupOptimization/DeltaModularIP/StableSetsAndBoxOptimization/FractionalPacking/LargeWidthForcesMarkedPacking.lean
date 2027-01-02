import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.Definitions
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.IntegerPointsInWidePolytopesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

namespace largeWidthForcesMarkedPacking_aux_Proof

open Shared Shared.Gain Finset
open Shared.integerPointsInWidePolytopes_aux_Proof

variable {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ}

private theorem largeWidthForcesMarkedPacking_aux_poly (full : LinearIndependent ℚ (overQ T).row)
    (F : Matrix (Fin k) (Fin n) ℤ) :
    ∃ R : Set (Fin k → ℝ), R.Finite ∧ (0 : Fin k → ℝ) ∈ R ∧ RationalPoints R ∧
      levelPolytope T F = convexHull ℝ R := by
  let d := (rankMinorMax T).factorial
  have dp : 0 < d := Nat.factorial_pos _
  have dr : (0 : ℝ) < d := by exact_mod_cast dp
  let H := {z : Fin n → ℤ | (∀ i, 0 ≤ z i ∧ z i ≤ d) ∧ T *ᵥ z = 0}
  let f (z : Fin n → ℤ) := (d : ℝ)⁻¹ • realGain (F *ᵥ z)
  have zero : 0 ∈ H := ⟨by simp, mulVec_zero _⟩
  have fin : H.Finite := by
    apply (Set.finite_Icc (0 : Fin n → ℤ) (fun _ ↦ (d : ℤ))).subset
    exact fun z hz ↦ ⟨fun i ↦ (hz.1 i).1, fun i ↦ (hz.1 i).2⟩
  have cast {h : ℕ} (A : Matrix (Fin h) (Fin n) ℤ) (z : Fin n → ℤ) :
      realMat A *ᵥ realGain z = realGain (A *ᵥ z) :=
    (funext ((Int.castRingHom ℝ).map_mulVec A z)).symm
  refine ⟨f '' H, fin.image _, ⟨0, zero, by ext; simp [f, realGain]⟩, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩ i
    exact ⟨(d : ℚ)⁻¹ * (F *ᵥ z) i, by simp [f, realGain]⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨ker, lo, hi⟩, rfl⟩
    apply Hull.support (fin.image _)
    intro c
    obtain ⟨y, box, hy, le, _, ind⟩ := WordVertex.face (T := T) (x := x)
      (c ᵥ* realMat F) (fun i ↦ ⟨lo i, hi i⟩) ker
    choose z hz using vertex_denominators (largeWidthForcesMarkedPacking_aux_max full)
      y 0 box (by rw [hy]; ext; simp) ind
    have eq : realGain z = (d : ℝ) • y := funext fun i ↦ (hz i).symm
    have mem : z ∈ H := by
      constructor
      · intro i
        have he : (z i : ℝ) = d * y i := congrFun eq i
        have hi : 0 ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ d := by
          rw [he]
          exact ⟨mul_nonneg dr.le (box i).1, mul_le_of_le_one_right dr.le (box i).2⟩
        exact_mod_cast hi
      · have h := cast T z
        rw [eq, mulVec_smul, show realMat T *ᵥ y = 0 from hy, smul_zero] at h
        simpa [realGain, funext_iff] using h.symm
    refine ⟨f z, ⟨z, mem, rfl⟩, ?_⟩
    unfold f
    rw [← cast, eq, mulVec_smul, inv_smul_smul₀ dr.ne', dotProduct_mulVec, dotProduct_mulVec]
    exact le
  · have cv : Convex ℝ (levelPolytope T F) := by
      change Convex ℝ ((realMat F).mulVecLin ''
        ((LinearMap.ker (realMat T).mulVecLin : Set (Fin n → ℝ)) ∩ Set.Icc 0 1))
      exact ((LinearMap.ker (realMat T).mulVecLin).convex.inter (convex_Icc _ _)).linear_image _
    apply convexHull_min _ cv
    rintro _ ⟨z, ⟨box, ker⟩, rfl⟩
    refine ⟨(d : ℝ)⁻¹ • realGain z, ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · rw [mulVec_smul, cast, ker]
      ext; simp [realGain]
    · change 0 ≤ (d : ℝ)⁻¹ * (z i : ℝ)
      exact mul_nonneg (by positivity) (by exact_mod_cast (box i).1)
    · change (d : ℝ)⁻¹ * (z i : ℝ) ≤ 1
      rw [inv_mul_le_iff₀ dr, mul_one]
      exact_mod_cast (box i).2
    · rw [mulVec_smul, cast]

private theorem largeWidthForcesMarkedPacking_aux_scale {R : Set (Fin k → ℝ)} {w : ℝ}
    (fin : R.Finite) (rat : RationalPoints R) (hk : 1 ≤ k)
    (hw : 0 < w) (wide : Wide R w) :
    ∃ c : ℚ, 0 < (c : ℝ) ∧ (c : ℝ) * w ≤ flatConstant k ∧ Wide R (flatConstant k / c) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨D, le, wd, a, b, prim, short⟩ :=
      integerPointsInWidePolytopes_aux_shortest fin rat hw wide
    have hn : a ≠ 0 := by rintro rfl; simp at prim
    obtain ⟨x, hx, y, hy, h⟩ := wd a hn
    obtain ⟨d, hd, den⟩ := integerPointsInWidePolytopes_aux_denominator fin rat
    obtain ⟨i, hi⟩ := integerPointsInWidePolytopes_aux_reading (den x hx) a
    obtain ⟨j, hj⟩ := integerPointsInWidePolytopes_aux_reading (den y hy) a
    let r : ℚ := (i - j : ℚ) / d
    have hr : (r : ℝ) = D := by
      simp only [r, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, hi, hj]
      rw [← mul_sub, ← dotProduct_sub, h.antisymm (short _ hx _ hy) |>.symm]
      field_simp
    have pos : 0 < D := hw.trans_le le
    have hp : 0 < flatConstant (k+1) :=
      div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))) (by norm_num)
    let c : ℚ := ((4:ℚ)^(k+1)-1)/3/r
    have hc : (c : ℝ) = flatConstant (k+1) / D := by simp [c, flatConstant, hr]
    refine ⟨c, by rw [hc]; positivity, ?_, ?_⟩
    · rw [hc, div_mul_eq_mul_div, div_le_iff₀ pos]
      exact mul_le_mul_of_nonneg_left le hp.le
    · rw [hc, div_div_cancel₀ hp.ne']
      exact wd

private theorem largeWidthForcesMarkedPacking_aux_closed
    {P : Set (Fin k → ℝ)} (hp : IsCompact P) (e : Fin k → ℝ) (A : Set (Fin k → ℤ)) :
    IsClosed {t : ℝ | ∃ z ∈ A, realGain z - t • e ∈ P} := by
  have emb : Topology.IsClosedEmbedding (@realGain k) :=
    Topology.IsClosedEmbedding.piMap (f := fun _ : Fin k ↦ ((↑) : ℤ → ℝ))
      fun _ ↦ Real.isClosedEmbedding_intCast
  have ha := emb.isClosedMap A (isClosed_discrete _)
  have eq : {t : ℝ | ∃ z ∈ A, realGain z - t • e ∈ P} =
      (fun t : ℝ ↦ t • e) ⁻¹' ((realGain '' A) + ((- ·) '' P)) := by
    ext t
    constructor
    · rintro ⟨z, hz, hm⟩
      exact ⟨_, ⟨z, hz, rfl⟩, _, ⟨_, hm, rfl⟩, by
        change realGain z + -(realGain z - t • e) = t • e
        rw [← sub_eq_add_neg, sub_sub_cancel]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, _, ⟨y, hy, rfl⟩, eq⟩
      refine ⟨z, hz, ?_⟩
      change realGain z + -y = t • e at eq
      rw [← eq, show realGain z - (realGain z + -y) = y by abel]
      exact hy
  rw [eq]
  exact (ha.add_right_of_isCompact (hp.image continuous_neg)).preimage (by fun_prop)

private theorem largeWidthForcesMarkedPacking_aux_overlap
    {P : Set (Fin k → ℝ)} (hp : IsCompact P) (zero : 0 ∈ P)
    (e : Fin k → ℤ) (hit : ∀ t : ℚ, ∃ z, realGain z - (t : ℝ) • realGain e ∈ P)
    {p : ℕ} {a : Fin k → ℤ} (mark : ¬ (p : ℤ) ∣ a ⬝ᵥ e) :
    ∃ (z : Fin k → ℤ) (u : Fin k → ℝ), ¬ (p : ℤ) ∣ a ⬝ᵥ z ∧
      u ∈ P ∧ realGain z - u ∈ P := by
  let A := {z : Fin k → ℤ | (p : ℤ) ∣ a ⬝ᵥ z}
  let meets (U : Set (Fin k → ℤ)) := {t : ℝ | ∃ z ∈ U, realGain z - t • realGain e ∈ P}
  have closed (U) : IsClosed (meets U) := largeWidthForcesMarkedPacking_aux_closed hp _ _
  have all (t : ℝ) : t ∈ meets A ∪ meets Aᶜ := by
    refine Rat.denseRange_cast.induction_on t ((closed A).union (closed Aᶜ)) ?_
    intro r
    obtain ⟨z, hz⟩ := hit r
    by_cases h : z ∈ A
    · exact .inl ⟨z, h, hz⟩
    · exact .inr ⟨z, h, hz⟩
  have left : 0 ∈ meets A :=
    ⟨0, show (p : ℤ) ∣ a ⬝ᵥ 0 by simp, by
      rw [zero_smul, sub_zero, show realGain (0 : Fin k → ℤ) = 0 by ext; simp [realGain]]
      exact zero⟩
  have right : 1 ∈ meets Aᶜ := ⟨e, mark, by simpa using zero⟩
  obtain ⟨t, _, ⟨i, hi, ui⟩, ⟨j, hj, uj⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_univ (α := ℝ)) _ _
      (closed A) (closed Aᶜ) (fun t _ ↦ all t)
      ⟨_, Set.mem_univ _, left⟩ ⟨_, Set.mem_univ _, right⟩
  obtain ⟨z, hz⟩ : ∃ z, realGain z - -t • realGain e ∈ P := by
    rcases all (-t) with ⟨z, _, h⟩ | ⟨z, _, h⟩ <;> exact ⟨z, h⟩
  have add (v) (h : realGain v - t • realGain e ∈ P) :
      realGain (v + z) - (realGain z - -t • realGain e) ∈ P := by
    have eq : realGain (v + z) = realGain v + realGain z := by ext; simp [realGain]
    rw [eq, neg_smul, show realGain v + realGain z - (realGain z - -(t • realGain e)) =
      realGain v - t • realGain e by abel]
    exact h
  by_cases h : (p : ℤ) ∣ a ⬝ᵥ z
  · refine ⟨j + z, _, ?_, hz, add j uj⟩
    rw [dotProduct_add]
    exact fun hd ↦ hj ((dvd_add_left h).mp hd)
  · refine ⟨i + z, _, ?_, hz, add i ui⟩
    rw [dotProduct_add]
    exact fun hd ↦ h ((dvd_add_right hi).mp hd)

open private image_hull wide_image from GroupOptimization.DeltaModularIP.Shared.Gain.ScaledFace

private theorem largeWidthForcesMarkedPacking_aux_slide
    (full : LinearIndependent ℚ (overQ T).row) (hk : 1 ≤ k)
    {p : ℕ} {a : Fin k → ℤ} (ha : ∃ i, ¬ (p : ℤ) ∣ a i)
    (hw : 0 < width (levelPolytope T F)) :
    ∃ (η : ℝ) (z : Fin k → ℤ) (x : Fin n → ℝ),
      0 < η ∧ η * width (levelPolytope T F) ≤ 2 * flatConstant k ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ η) ∧ realMat T *ᵥ x = 0 ∧ realMat F *ᵥ x = realGain z ∧
      ¬ (p : ℤ) ∣ a ⬝ᵥ z := by
  obtain ⟨R, fin, zero, rat, eq⟩ := largeWidthForcesMarkedPacking_aux_poly full F
  have ne : R.Nonempty := ⟨_, zero⟩
  have wd := integerPointsInWidePolytopes_aux_wide fin ne (le_of_eq (congrArg width eq))
  obtain ⟨c, pos, small, wide⟩ := largeWidthForcesMarkedPacking_aux_scale fin rat hk hw wd
  obtain ⟨i, mark⟩ := ha
  let e : Fin k → ℤ := Pi.single i 1
  have he : ¬ (p : ℤ) ∣ a ⬝ᵥ e := by simpa [e, dotProduct, Pi.single_apply] using mark
  let P := (fun x ↦ (c : ℝ) • x) '' levelPolytope T F
  have comp : IsCompact P := by
    unfold P
    rw [eq]
    exact (fin.isCompact_convexHull ℝ).image (by fun_prop)
  have origin : 0 ∈ P := ⟨0, eq.symm ▸ subset_convexHull ℝ R zero, smul_zero _⟩
  have hit (t : ℚ) : ∃ z, realGain z - (t : ℝ) • realGain e ∈ P := by
    let b := (t : ℝ) • realGain e
    let g := fun x ↦ b + (c : ℝ) • x
    have rq : RationalPoints (g '' R) := by
      rintro _ ⟨x, hx, rfl⟩ j
      obtain ⟨r, hr⟩ := rat x hx j
      exact ⟨t * e j + c * r, by simp [g, b, realGain, hr]⟩
    obtain ⟨z, hz⟩ := integerPointsInWidePolytopes_aux_elementaryFlat k _ (fin.image g)
      (ne.image g) rq (wide_image pos wide b)
    obtain ⟨u, hu, heq⟩ := image_hull R b c hz
    exact ⟨z, _, eq.symm ▸ hu, by rw [← heq]; exact (add_sub_cancel_left _ _).symm⟩
  obtain ⟨z, u, mark, ⟨_, ⟨x, ⟨tx, lx, ux⟩, rfl⟩, hx⟩, ⟨_, ⟨y, ⟨ty, ly, uy⟩, rfl⟩, hy⟩⟩ :=
    largeWidthForcesMarkedPacking_aux_overlap comp origin e hit he
  refine ⟨2*c, z, (c : ℝ) • x + (c : ℝ) • y, by positivity,
    by rw [mul_assoc]; gcongr, ?_, ?_, ?_, mark⟩
  · intro j
    have h1 : 0 ≤ x j ∧ x j ≤ 1 := ⟨lx j, ux j⟩
    have h2 : 0 ≤ y j ∧ y j ≤ 1 := ⟨ly j, uy j⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · rw [mulVec_add, mulVec_smul, mulVec_smul, tx, ty, smul_zero, add_zero]
  · dsimp only at hx hy
    rw [mulVec_add, mulVec_smul, mulVec_smul, hx, hy, add_sub_cancel]

open private aligned_circuit Agrees from GroupOptimization.GroupConstrainedIP.Lemmas.ConformalExpansion

private theorem largeWidthForcesMarkedPacking_aux_positive {z : Fin n → ℤ}
    (ker : T *ᵥ z = 0) (pos : 0 ≤ z) (nz : z ≠ 0) :
    ∃ y : Fin n → ℤ, Circuit (kernel T) y ∧ 0 ≤ y ∧ T *ᵥ y = 0 ∧
      ∀ j, z j = 0 → y j = 0 := by
  have ker' : realMat T *ᵥ intVec ℝ z = 0 := by
    have eq : intVec ℝ (T *ᵥ z) = realMat T *ᵥ intVec ℝ z :=
      funext ((Int.castRingHom ℝ).map_mulVec T z)
    rw [← eq, ker]
    ext; simp [intVec]
  obtain ⟨y, ⟨ny, ty, gcd, minimal⟩, sg⟩ :=
    aligned_circuit (GroupConstrainedIP.Decomposition.of_kernel T)
      (x := intVec ℝ z) ker' (by simpa [intVec, funext_iff] using nz)
  have ky : T *ᵥ y = 0 := by
    have eq : intVec ℝ (T *ᵥ y) = realMat T *ᵥ intVec ℝ y :=
      funext ((Int.castRingHom ℝ).map_mulVec T y)
    have h := eq.trans (show realMat T *ᵥ intVec ℝ y = 0 from ty)
    simpa [intVec, funext_iff] using h
  have sub (j) (hj : z j = 0) : y j = 0 := Int.cast_eq_zero.mp
    ((sg j).1 (by simp [intVec, hj]) : (y j : ℝ) = 0)
  refine ⟨y, ⟨ny, ?_, gcd, ?_⟩, ?_, ky, sub⟩
  · change overQ T *ᵥ intVec ℚ y = 0
    have eq : intVec ℚ (T *ᵥ y) = overQ T *ᵥ intVec ℚ y :=
      funext ((Int.castRingHom ℚ).map_mulVec T y)
    rw [← eq, ky]
    ext; simp [intVec]
  · intro v nv hv sv
    let u := fun j ↦ (v j : ℝ)
    have nu : u ≠ 0 := by simpa [u, funext_iff] using nv
    have hu : realMat T *ᵥ u = 0 := by
      change overQ T *ᵥ v = 0 at hv
      funext j
      have h := congrArg (fun a : ℚ ↦ (a : ℝ)) (congrFun hv j)
      simpa [u, overQ, realMat, mulVec, dotProduct] using h
    have su : Function.support u = Function.support v := by
      ext; simp [u]
    rw [← su] at sv ⊢
    exact minimal u nu hu sv
  · intro j
    have hj : 0 ≤ z j := pos j
    rcases hj.eq_or_lt with h|h
    · exact le_of_eq (sub j h.symm).symm
    have le : (0 : ℝ) ≤ z j * (y j : ℝ) := (sg j).2
    exact_mod_cast (nonneg_of_mul_nonneg_right le (by exact_mod_cast h) : (0 : ℝ) ≤ y j)

private theorem largeWidthForcesMarkedPacking_aux_cap (full : LinearIndependent ℚ (overQ T).row) :
    μ (kernel T) ≤ rankMinorMax T / content T := by
  have pr : Cap.Presents T (row T) := ⟨full, rfl⟩
  have duality : dual (row T) = kernel T := Cap.dual_rowSpace T
  rw [← duality, (latticeBasesAndDuality _).2.2.1, μ_eq_rho, pr.rho_eq]
  exact Nat.div_le_div_right (Finset.sup_le fun i _ ↦ (largeWidthForcesMarkedPacking_aux_max full).bound i)

private theorem largeWidthForcesMarkedPacking_aux_peel {p : ℕ}
    (full : LinearIndependent ℚ (overQ T).row) (hp : p.Prime)
    (big : rankMinorMax T / content T < p) (a : Fin n → ℤ)
    (z : Fin n → ℤ) (ker : T *ᵥ z = 0) (pos : 0 ≤ z) (mark : ¬ (p : ℤ) ∣ a ⬝ᵥ z) :
    ∃ y : Fin n → ℤ, Circuit (kernel T) y ∧ 0 ≤ y ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ y ∧
      ∀ j, z j = 0 → y j = 0 := by
  obtain ⟨y, cy, py, ky, sub⟩ := largeWidthForcesMarkedPacking_aux_positive ker pos
    (by rintro rfl; simp at mark)
  by_cases my : (p : ℤ) ∣ a ⬝ᵥ y
  · let S := univ.filter fun j ↦ 0 < y j
    have ne : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp cy.1
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (py i) (Ne.symm hi)⟩⟩
    obtain ⟨i, hi, low⟩ := S.exists_min_image (fun j ↦ (z j : ℚ) / y j) ne
    have pi : 0 < y i := (mem_filter.mp hi).2
    have lim : (y i).natAbs < p := lt_of_le_of_lt
      (((latticeBasesAndDuality _).2.2.2.1 _ cy i).trans (largeWidthForcesMarkedPacking_aux_cap full)) big
    have np : ¬ (p : ℤ) ∣ y i := by
      intro d
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at d
      exact lim.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr pi.ne') d)
    let v := y i • z - z i • y
    have vanish (j) (hj : z j = 0) : v j = 0 := by simp [v, hj, sub j hj]
    have nv : 0 ≤ v := by
      intro j
      have pj : 0 ≤ y j := py j
      change 0 ≤ y i * z j - z i * y j
      rw [sub_nonneg]
      rcases pj.eq_or_lt with h|h
      · rw [← h, mul_zero]
        exact mul_nonneg pi.le (pos j)
      have e := (div_le_div_iff₀ (by exact_mod_cast pi : (0:ℚ) < y i)
        (by exact_mod_cast h : (0:ℚ) < y j)).mp (low j (mem_filter.mpr ⟨mem_univ _, h⟩))
      rw [mul_comm (y i)]
      exact_mod_cast e
    have kv : T *ᵥ v = 0 := by
      rw [show v = y i • z - z i • y from rfl, mulVec_sub, mulVec_smul, mulVec_smul, ker, ky,
        smul_zero, smul_zero, sub_zero]
    have mv : ¬ (p : ℤ) ∣ a ⬝ᵥ v := by
      unfold v
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      intro h
      exact mark (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
        ((dvd_sub_left (dvd_mul_of_dvd_right my (z i))).mp h)).resolve_left np)
    have smaller : (univ.filter fun j ↦ v j ≠ 0).card < (univ.filter fun j ↦ z j ≠ 0).card := by
      apply card_lt_card
      refine ⟨fun j hj ↦ mem_filter.mpr ⟨mem_univ _, mt (vanish j) (mem_filter.mp hj).2⟩, ?_⟩
      intro h
      have vi : v i ≠ 0 := (mem_filter.mp (h (mem_filter.mpr
        ⟨mem_univ i, mt (sub i) pi.ne'⟩))).2
      exact vi (by simp [v, mul_comm])
    obtain ⟨u, circ, nonneg, marked, su⟩ :=
      largeWidthForcesMarkedPacking_aux_peel full hp big a v kv nv mv
    exact ⟨u, circ, nonneg, marked, fun j hj ↦ su j (vanish j hj)⟩
  exact ⟨y, cy, py, my, sub⟩
termination_by (univ.filter fun j ↦ z j ≠ 0).card
decreasing_by exact smaller

open private off_support from GroupOptimization.DeltaModularIP.Shared.Gain.SiteConvexity

private theorem largeWidthForcesMarkedPacking_aux_lift {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I (Fin n) ℤ} {D : ℕ} (minor : MaxMinors A D) (x : Fin n → ℝ)
    (b : I → ℤ) (he : realMatrix A *ᵥ x = fun j ↦ (b j : ℝ))
    (ind : ∀ w : Fin n → ℝ, (∀ i, x i = 0 → w i = 0) → realMatrix A *ᵥ w = 0 → w = 0) :
    ∃ (d : ℕ) (z : Fin n → ℤ), 0 < d ∧ d ≤ D ∧ realGain z = (d : ℝ) • x ∧
      A *ᵥ z = (d : ℤ) • b := by
  let S := univ.filter fun i ↦ x i ≠ 0
  have hx : On S x := by
    intro i hi
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _, ne⟩)
  obtain ⟨J, hJ, outside⟩ := BasicLift.pivot minor S
  let B := A.submatrix id J
  let d := B.det.natAbs
  have dvd : B.det ∣ (d : ℤ) := Int.dvd_natCast.mpr (dvd_refl _)
  obtain ⟨l, hl⟩ := dvd
  let v := l • (B.adjugate *ᵥ b)
  have hv : B *ᵥ v = (d : ℤ) • b := by
    unfold v
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, hl, mul_comm, mul_smul]
  let z : Fin n → ℤ := ∑ i, Pi.single (J i) (v i)
  have hz (i) (hi : x i = 0) : z i = 0 := by
    unfold z
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro j _
    by_cases hij : i = J j
    · subst i
      have nz : J j ∉ S := by simp [S, hi]
      have h : (B.adjugate *ᵥ b) j = 0 := off_support hx he (outside j nz)
      simp [v, h]
    · exact Pi.single_eq_of_ne hij _
  have eq : A *ᵥ z = (d : ℤ) • b := by
    unfold z
    rw [← hv, mulVec_sum]
    simp_rw [mulVec_single]
    funext i
    rw [Finset.sum_apply]
    rfl
  refine ⟨d, z, Int.natAbs_pos.mpr hJ, minor.bound J, sub_eq_zero.mp (ind _ ?_ ?_), eq⟩
  · intro i hi
    simp [realGain, hz i hi, hi]
  · have ez : realMatrix A *ᵥ realGain z = (d : ℝ) • (fun j ↦ (b j : ℝ)) := by
      funext i
      refine ((Int.castRingHom ℝ).map_mulVec A z i).symm.trans ?_
      simp [eq]
    rw [mulVec_sub, mulVec_smul, ez, he, sub_self]

private def largeWidthForcesMarkedPacking_aux_indicator (u : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ if u i = 0 then 0 else 1

private theorem largeWidthForcesMarkedPacking_aux_cheap {D p : ℕ} {a ω : Fin k → ℤ}
    (minor : MaxMinors (T.fromRows F) D) (full : LinearIndependent ℚ (overQ T).row)
    (hp : p.Prime) (big : max D (rankMinorMax T / content T) < p)
    {x : Fin n → ℝ} (pos : 0 ≤ x) (tx : realMat T *ᵥ x = 0)
    (fx : realMat F *ᵥ x = realGain ω) (marked : ¬ (p : ℤ) ∣ a ⬝ᵥ ω)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ u : Fin n → ℤ, (Circuit (kernel T) u ∧ 0 ≤ u ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ (F *ᵥ u)) ∧
      c ⬝ᵥ largeWidthForcesMarkedPacking_aux_indicator u ≤ c ⬝ᵥ ((D : ℝ) • x) := by
  obtain ⟨y, same, sign, price, ind⟩ := abs_basic (T.fromRows F) x c hc
  have py (i) : 0 ≤ y i := (sign i).1 (pos i)
  have px (i) : 0 ≤ x i := pos i
  simp_rw [abs_of_nonneg (py _), abs_of_nonneg (px _)] at price
  let b : Fin m ⊕ Fin k → ℤ := Sum.elim (fun _ ↦ 0) ω
  have eq : realMatrix (T.fromRows F) *ᵥ y = fun j ↦ (b j : ℝ) := by
    rw [same]
    funext j
    cases j with
    | inl j =>
      change (realMat T *ᵥ x) j = ((0 : ℤ) : ℝ)
      simp [tx]
    | inr j => exact congrFun fx j
  obtain ⟨d, z, dp, db, dz, az⟩ := largeWidthForcesMarkedPacking_aux_lift minor y b eq ind
  have pz : 0 ≤ z := by
    intro i
    have h : 0 ≤ realGain z i := by
      rw [dz, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (py i)
    change (0 : ℝ) ≤ (z i : ℝ) at h
    exact_mod_cast h
  have tz : T *ᵥ z = 0 := by
    funext i
    change (T.fromRows F *ᵥ z) (Sum.inl i) = 0
    simp [az, b]
  have fz : F *ᵥ z = (d : ℤ) • ω := funext fun i ↦ congrFun az (Sum.inr i)
  have mark : ¬ (p : ℤ) ∣ (a ᵥ* F) ⬝ᵥ z := by
    rw [← dotProduct_mulVec, fz, dotProduct_smul, smul_eq_mul]
    intro h
    have dv := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_right marked
    exact (lt_of_le_of_lt db (max_lt_iff.mp big).1).not_ge
      (Nat.le_of_dvd dp (by exact_mod_cast dv))
  obtain ⟨u, cu, pu, mu, sub⟩ :=
    largeWidthForcesMarkedPacking_aux_peel full hp (max_lt_iff.mp big).2 _ z tz pz mark
  rw [← dotProduct_mulVec] at mu
  refine ⟨u, ⟨cu, pu, mu⟩, ?_⟩
  calc
    _ ≤ c ⬝ᵥ realGain z := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hc i)
      simp only [largeWidthForcesMarkedPacking_aux_indicator, realGain]
      split
      · exact_mod_cast (show (0 : ℤ) ≤ z i from pz i)
      · rename_i hi
        have h : 0 < z i := lt_of_le_of_ne (pz i) (Ne.symm (mt (sub i) hi))
        exact_mod_cast (show (1 : ℤ) ≤ z i by omega)
    _ ≤ _ := by
      rw [dz, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul (by exact_mod_cast db) price (sum_nonneg fun i _ ↦
        mul_nonneg (hc i) (py i)) (by positivity)

open scoped Pointwise

private theorem largeWidthForcesMarkedPacking_aux_dominated {R : Set (Fin n → ℝ)}
    (fin : R.Finite) (x : Fin n → ℝ)
    (cheap : ∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) → ∃ u ∈ R, c ⬝ᵥ u ≤ c ⬝ᵥ x) :
    ∃ y ∈ convexHull ℝ R, y ≤ x := by
  let L := convexHull ℝ R + Set.Ici (0 : Fin n → ℝ)
  have mem (u) (hu : u ∈ R) : u ∈ L :=
    ⟨u, subset_convexHull ℝ R hu, 0, Set.mem_Ici.mpr le_rfl, add_zero u⟩
  have hx : x ∈ L := by
    by_contra bad
    have cv : Convex ℝ L := (convex_convexHull ℝ R).add (convex_Ici _)
    have cl : IsClosed L := isClosed_Ici.add_left_of_isCompact (fin.isCompact_convexHull ℝ)
    obtain ⟨f, t, below, above⟩ := geometric_hahn_banach_point_closed cv cl bad
    let b := Pi.basisFun ℝ (Fin n)
    let c := fun i ↦ f (b i)
    have lin (v : Fin n → ℝ) : c ⬝ᵥ v = f v := by
      have he := congrArg f (b.sum_repr v)
      simp only [map_sum, map_smul, smul_eq_mul] at he
      rw [← he, dotProduct]
      exact sum_congr rfl fun i _ ↦ by rw [show (b.repr v) i = v i from rfl, mul_comm]
    have hc (i) : 0 ≤ c i := by
      by_contra! neg
      obtain ⟨u, hu, _⟩ := cheap 0 (by simp)
      let r := (t - f u) / c i
      have hr : 0 ≤ r := div_nonneg_of_nonpos (sub_nonpos.mpr (above u (mem u hu)).le) neg.le
      have nz : 0 ≤ r • b i := by
        intro j
        simp only [b, Pi.basisFun_apply, Pi.single_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
        split <;> simp [hr]
      have bad' := above (u + r • b i) ⟨u, subset_convexHull ℝ R hu, _, nz, rfl⟩
      rw [map_add, map_smul, smul_eq_mul, show f (b i) = c i from rfl,
        show r * c i = t - f u from div_mul_cancel₀ _ neg.ne] at bad'
      linarith
    obtain ⟨u, hu, cost⟩ := cheap c hc
    rw [lin, lin] at cost
    exact (below.trans (above u (mem u hu))).not_ge cost
  obtain ⟨y, hy, z, hz, eq⟩ := hx
  exact ⟨y, hy, (le_add_of_nonneg_right (show 0 ≤ z from hz)).trans_eq eq⟩

end largeWidthForcesMarkedPacking_aux_Proof
open largeWidthForcesMarkedPacking_aux_Proof Shared.Gain Finset in
/-- Lemma 17.5 (Large width forces a marked packing). For general integral T,
a row nonzero modulo a prime larger than both minor bounds marks circuits
carrying fractional mass at least 3w/(2(4ᵏ − 1)D). -/
theorem largeWidthForcesMarkedPacking {n m k : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) (hk : 1 ≤ k)
    (hfull : LinearIndependent ℚ (overQ (T.fromRows F)).row)
    (p : ℕ) (hp : p.Prime) (a : Fin k → ℤ) (ha : ∃ i, ¬ (p : ℤ) ∣ a i) :
    let D := rankMinorMax (T.fromRows F)
    let D_T := rankMinorMax T / content T
    let w := finiteWidth (levelPolytope T F)
    max D D_T < p → MarkedPacking T F p a (3 * w / (2 * (4^k - 1) * D)) := by
  intro D D_T w big
  have pk : (0 : ℝ) < 4 ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  by_cases hw : 0 < w
  · have full : LinearIndependent ℚ (overQ T).row := hfull.comp Sum.inl Sum.inl_injective
    have minor : MaxMinors (T.fromRows F) D := largeWidthForcesMarkedPacking_aux_max hfull
    obtain ⟨I, nz⟩ := minor.pivot
    have dp : 0 < D := (Int.natAbs_pos.mpr nz).trans_le (minor.bound I)
    obtain ⟨η, ω, x, ep, size, box, tx, fx, mark⟩ :=
      largeWidthForcesMarkedPacking_aux_slide full hk ha hw
    let U := {u : Fin n → ℤ | Circuit (kernel T) u ∧ 0 ≤ u ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ (F *ᵥ u)}
    let R := largeWidthForcesMarkedPacking_aux_indicator '' U
    have fin : R.Finite := by
      refine (Set.finite_range (fun v : Fin n → Bool ↦ fun i ↦ if v i then (1 : ℝ) else 0)).subset ?_
      rintro _ ⟨u, _, rfl⟩
      refine ⟨fun i ↦ decide (u i ≠ 0), ?_⟩
      ext i
      simp [largeWidthForcesMarkedPacking_aux_indicator, ite_not]
    have cheap (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
        ∃ v ∈ R, c ⬝ᵥ v ≤ c ⬝ᵥ ((D : ℝ) • x) := by
      obtain ⟨u, hu, low⟩ := largeWidthForcesMarkedPacking_aux_cheap minor full hp big
        (fun i ↦ (box i).1) tx fx mark c hc
      exact ⟨_, ⟨u, hu, rfl⟩, low⟩
    obtain ⟨y, hy, le⟩ := largeWidthForcesMarkedPacking_aux_dominated fin _ cheap
    obtain ⟨ι, inst, wts, v, pos, total, mem, he⟩ := mem_convexHull_iff_exists_fintype.mp hy
    have exists_u (i : ι) : ∃ u ∈ U, largeWidthForcesMarkedPacking_aux_indicator u = v i := mem i
    choose u hu eq using exists_u
    let e := (Fintype.equivFin ι).symm
    have scale : 0 < D * η := by positivity
    refine ⟨Fintype.card ι, u ∘ e, fun i ↦ wts (e i) / (D * η), fun i ↦ hu (e i),
      fun i ↦ div_nonneg (pos _) scale.le, ?_, ?_⟩
    · intro j
      have sum : ∑ i, wts (e i) * v (e i) j = y j := by
        rw [Equiv.sum_comp e (fun i ↦ wts i * v i j), ← he]
        simp [Finset.sum_apply]
      calc
        _ = ∑ i, wts (e i) * v (e i) j / (D * η) := by
          apply sum_congr rfl
          intro i _
          rw [← eq (e i)]
          simp [Function.comp, largeWidthForcesMarkedPacking_aux_indicator, mul_ite, ite_div]
        _ ≤ 1 := by
          rw [← Finset.sum_div, sum, div_le_iff₀ scale, one_mul]
          exact (le j).trans (mul_le_mul_of_nonneg_left (box j).2 (by positivity))
    · rw [← Finset.sum_div, Equiv.sum_comp e wts, total]
      apply (div_le_div_iff₀ (by positivity) scale).mpr
      unfold Shared.integerPointsInWidePolytopes_aux_Proof.flatConstant at size
      change η * w ≤ 2 * ((4 ^ k - 1) / 3) at size
      calc
        _ = (3 * (η * w)) * D := by ring
        _ ≤ 2 * (4 ^ k - 1) * D := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp, ?_⟩
    rw [Fintype.sum_empty]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hw)) (by positivity)

end GroupOptimization.DeltaModularIP.StableBox
end
