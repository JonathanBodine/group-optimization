import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.FractionalPackingOfWords
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.FractionalPacking.LargeWidthForcesMarkedPacking

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

open private largeWidthForcesMarkedPacking_aux_max
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

open Shared.splittingFromLongestPartitions_aux_Proof
open private splittingFromLongestPartitions_aux_primitive splittingFromLongestPartitions_aux_parts
  splittingFromLongestPartitions_aux_bound splittingAndRounding_aux_kernel
  from GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.Common

theorem splittingAndRounding_aux_stack {D : ℕ}
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ} (h : Admissible D T F) :
    Shared.Gain.BoundedStack T F D := by
  let U := T.fromRows F
  have full : LinearIndependent ℚ (overQ U).row := h.2.1
  refine ⟨h.1, full.comp Sum.inl Sum.inl_injective, ?_, ?_⟩
  · obtain ⟨I, hI⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ U)ᵀ).mp full
    rw [← transpose_submatrix, det_transpose] at hI
    refine ⟨I, Int.cast_ne_zero (α := ℚ) |>.mp ?_⟩
    rw [Int.cast_det]
    exact hI
  · intro I
    have hr : Fintype.card (Fin m ⊕ Fin k) = (overQ U).rank := by
      rw [rank_eq_finrank_span_row, finrank_span_eq_card full]
    rw [← det_submatrix_equiv_self (Fintype.equivFin (Fin m ⊕ Fin k)).symm]
    exact h.2.2 _ hr _ _

private theorem splittingAndRounding_aux_split {T : Matrix (Fin m) (Fin n) ℤ}
    {F : Matrix (Fin k) (Fin n) ℤ} {B : ℕ} (hB : 1 ≤ B) (sp : Shared.Gain.Splits T F B) :
    SplittingBound (kerZ T) F B := by
  refine splittingFromLongestPartitions_aux_bound.mpr ⟨hB, ?_⟩
  apply LatticeCuts.splittingFromLongestPartitions_aux_splits
  intro x hx p q a hp hg ha
  exact sp.properCuts x p q a hx hp hg ha

theorem splittingAndRounding_aux_round (k D : ℕ) (hD : 1 ≤ D) :
    UniformRounding k D := by
  obtain ⟨ρ, s, hp, hs, lift⟩ := Shared.Gain.generalLift k D hD
  refine ⟨ρ, s, hp, hs, ?_⟩
  intro r n m T F _ hr h x ht hx v hv
  have eq : Shared.Gain.realMatrix F *ᵥ x =
      (s : ℝ) • Shared.Gain.realGain v := by
    rw [show Shared.Gain.realMatrix F = realMat F from rfl, hv]
    ext
    simp [intVec, Shared.Gain.realGain]
  obtain ⟨y, bin, ker, val⟩ := lift T F hr (splittingAndRounding_aux_stack h) x v hx ht eq
  have ey : F *ᵥ y = s • v := by simpa using val
  by_cases hz : y = 0
  · exact .inl (by rw [← ey, hz, mulVec_zero])
  · exact .inr ⟨y, ⟨bin, ker, hz⟩, ey⟩

private theorem splittingAndRounding_aux_binary {D : ℕ}
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ} (h : Admissible D T F)
    {z : Fin n → ℤ} (hz : Circuit (kernel T) z) (pos : 0 ≤ z) : PositiveCircuit T z := by
  have st := splittingAndRounding_aux_stack h
  obtain ⟨nz, ker, gcd, minimal⟩ := hz
  have ht := splittingAndRounding_aux_kernel.mp ker
  have minZ (y : Fin n → ℤ) (hy : T *ᵥ y = 0) (sub : ∀ i, z i = 0 → y i = 0)
      (i : Fin n) (hi : y i = 0) (hz : z i ≠ 0) : y = 0 := by
    by_contra ne
    have ne' : intVec ℚ y ≠ 0 := by simpa [funext_iff, intVec] using ne
    have hs : Function.support (intVec ℚ y) ⊆ Function.support z := by
      intro j hj hj'
      exact hj (by simp [intVec, sub j hj'])
    have eq := minimal _ ne' (splittingAndRounding_aux_kernel.mpr hy) hs
    have hi' : i ∈ Function.support (intVec ℚ y) := eq.symm ▸ (show i ∈ Function.support z from hz)
    exact hi' (by simp [intVec, hi])
  have ht' : realMat T *ᵥ intVec ℝ z = 0 := by
    have eq : intVec ℝ (T *ᵥ z) = realMat T *ᵥ intVec ℝ z :=
      funext ((Int.castRingHom ℝ).map_mulVec T z)
    rw [← eq, ht]
    ext; simp [intVec]
  obtain ⟨y, bin, hy, ne, sub⟩ := Shared.Gain.positive_subword st.tu st.full (intVec ℝ z)
    (fun i ↦ by change 0 ≤ (z i : ℝ); exact_mod_cast (show 0 ≤ z i from pos i)) (by simpa [intVec, funext_iff] using nz) ht'
  have sub' (j) (hj : z j = 0) : y j = 0 := sub _ (by simp [intVec, hj])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have yi : y i = 1 := (bin i).resolve_left hi
  have zi : z i ≠ 0 := mt (sub' i) hi
  have he : z = z i • y := sub_eq_zero.mp (minZ (z - z i • y)
    (by rw [mulVec_sub, mulVec_smul, ht, hy, smul_zero, sub_zero])
    (fun j hj ↦ by simp [hj, sub' j hj]) i (by simp [yi]) zi)
  have dvd : (z i).natAbs ∣ Finset.univ.gcd (fun j ↦ (z j).natAbs) := by
    apply Finset.dvd_gcd
    intro j _
    have ej := congrFun he j
    rw [Pi.smul_apply, smul_eq_mul] at ej
    rw [ej, Int.natAbs_mul]
    exact dvd_mul_right _ _
  rw [gcd] at dvd
  have one : z i = 1 := by have := Nat.eq_one_of_dvd_one dvd; have hzi : 0 ≤ z i := pos i; omega
  rw [one, one_smul] at he
  refine ⟨⟨he.symm ▸ bin, ht, nz⟩, ?_⟩
  intro x hx nx tx sx j hj
  obtain ⟨u, _, hu, nu, su⟩ := Shared.Gain.positive_subword st.tu st.full x hx nx tx
  exact by_contra fun hn ↦ nu (minZ u hu (fun e h ↦ su e (sx e h)) j (su j hj) hn)

private theorem splittingAndRounding_aux_minor {D : ℕ}
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ} (h : Admissible D T F) :
    0 < rankMinorMax (T.fromRows F) ∧ rankMinorMax (T.fromRows F) ≤ D ∧
      rankMinorMax T / content T ≤ 1 := by
  have st := splittingAndRounding_aux_stack h
  refine ⟨?_, (rankMinorMax_le_iff _ _).mpr h.2.2, (Nat.div_le_self ..).trans ?_⟩
  · obtain ⟨I, hi⟩ := st.pivot
    have st' := splittingAndRounding_aux_stack
      (show Admissible (rankMinorMax (T.fromRows F)) T F from
        ⟨h.1, h.2.1, (rankMinorMax_le_iff _ _).mp le_rfl⟩)
    exact (Int.natAbs_pos.mpr hi).trans_le (st'.bound I)
  · apply (rankMinorMax_le_iff _ _).mpr
    intro r _ i j
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff T).mp h.1 r i j
    rw [← hs]
    cases s <;> decide

private theorem splittingAndRounding_aux_mod {Q : ℕ} (F : Matrix (Fin k) (Fin n) ℤ)
    (x : Fin n → ℤ)
    (h : IP.evaluate (fun j i ↦ (F i j : ZMod Q)) x = 0) :
    ∃ y : Fin k → ℤ, F *ᵥ x = Q • y := by
  have hd (i : Fin k) : (Q : ℤ) ∣ (F *ᵥ x) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hi := congrFun h i
    simp only [IP.evaluate, Finset.sum_apply, zsmul_eq_mul, Pi.zero_apply] at hi
    simpa [mulVec, dotProduct, mul_comm] using hi
  choose y hy using hd
  exact ⟨y, funext fun i ↦ by simpa using hy i⟩

theorem splittingAndRounding_aux_finite (T : Matrix (Fin m) (Fin n) ℤ)
    (F : Matrix (Fin k) (Fin n) ℤ) : (wordLevels T F).Finite := by
  have fin : {x | Word T x}.Finite := by
    apply (Set.finite_Icc (0 : Fin n → ℤ) 1).subset
    intro x hx
    exact ⟨fun i ↦ by rcases hx.1 i with h|h <;> simp [h],
      fun i ↦ by rcases hx.1 i with h|h <;> simp [h]⟩
  exact (fin.image _).insert _

private theorem splittingAndRounding_aux_range {A : Set (Fin k → ℤ)}
    (fin : A.Finite) (zero : 0 ∈ A) (a : Fin k → ℤ) {z : Fin k → ℤ}
    (hz : z ∈ A) :
    |((a ⬝ᵥ z : ℤ) : ℝ)| ≤ sSup ((fun x ↦ intVec ℝ a ⬝ᵥ x) '' levelHull A) -
      sInf ((fun x ↦ intVec ℝ a ⬝ᵥ x) '' levelHull A) := by
  let f := fun x ↦ intVec ℝ a ⬝ᵥ x
  have comp : IsCompact (f '' levelHull A) :=
    ((fin.image (intVec ℝ)).isCompact_convexHull ℝ).image (by unfold f; fun_prop)
  have mem (v) (hv : v ∈ A) : ((a ⬝ᵥ v : ℤ) : ℝ) ∈ f '' levelHull A := by
    refine ⟨_, subset_convexHull ℝ _ (Set.mem_image_of_mem _ hv), ?_⟩
    simp [f, dotProduct, intVec]
  have mem0 : (0 : ℝ) ∈ f '' levelHull A := by simpa using mem 0 zero
  apply abs_le.mpr
  constructor
  · exact (neg_sub ..).trans_le ((sub_le_self _ (le_csSup comp.bddAbove mem0)).trans
      (csInf_le comp.bddBelow (mem z hz)))
  · exact (le_csSup comp.bddAbove (mem z hz)).trans
      (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (csInf_le comp.bddBelow mem0)))

private theorem splittingAndRounding_aux_vanish {Q L : ℕ} (dvd : Q ∣ L)
    {T : Matrix (Fin m) (Fin n) ℤ} {F : Matrix (Fin k) (Fin n) ℤ}
    {a u : Fin k → ℤ} {b : ℕ} (hb : 0 < b) (ha : a = (b : ℤ) • u)
    (small : sSup ((fun x ↦ intVec ℝ a ⬝ᵥ x) '' levelHull (wordLevels T F ∩ residue 0 Q)) -
      sInf ((fun x ↦ intVec ℝ a ⬝ᵥ x) '' levelHull (wordLevels T F ∩ residue 0 Q)) < L)
    (x : Fin n → ℤ) (hx : Word T x)
    (hzero : IP.evaluate (fun j i ↦ (F i j : ZMod L)) x = 0) :
    (u ᵥ* F) ⬝ᵥ x = 0 := by
  obtain ⟨y, he⟩ := splittingAndRounding_aux_mod F x hzero
  have hz : F *ᵥ x ∈ wordLevels T F ∩ residue 0 Q := by
    refine ⟨.inr ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨j, hj⟩ := dvd
    exact ⟨j • y, by rw [he, hj, mul_smul, zero_add]⟩
  have zero : 0 ∈ wordLevels T F ∩ residue 0 Q := ⟨.inl rfl, 0, by simp⟩
  have bound := (splittingAndRounding_aux_range
    ((splittingAndRounding_aux_finite T F).inter_of_left _) zero a hz).trans_lt small
  have le : |a ⬝ᵥ (F *ᵥ x)| < (L : ℤ) := by exact_mod_cast bound
  have eq : a ⬝ᵥ (F *ᵥ x) = 0 := by
    rw [he, dotProduct_smul, nsmul_eq_mul] at le ⊢
    by_contra hn
    exact le.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (dvd_mul_right _ _)))
  rw [ha, smul_dotProduct, smul_eq_mul] at eq
  rw [← dotProduct_mulVec]
  exact (mul_eq_zero.mp eq).resolve_left (by omega)

theorem splittingAndRounding_aux_transfer (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    WidthTransfer k D := by
  intro Q hQ m n T F adm tend
  apply Filter.tendsto_atTop.2
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let L := Q * (N + 1)
  have hL : 0 < L := Nat.mul_pos hQ (Nat.succ_pos _)
  have hNL : N ≤ L := (Nat.le_succ N).trans (Nat.le_mul_of_pos_left (N+1) hQ)
  have lC : C < L := hN.trans_le (by exact_mod_cast hNL)
  let _ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨p, big, hp⟩ := Nat.exists_infinite_primes (max L D + 1)
  have cop : ¬ p ∣ Fintype.card (Fin k → ZMod L) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact fun hd ↦ (show L < p by omega).not_ge (Nat.le_of_dvd hL (hp.dvd_of_dvd_pow hd))
  obtain ⟨c, bound⟩ := (fractionalPackingOfWords (Fin k → ZMod L)).2 p hp.two_le
    (hp.coprime_iff_not_dvd.mpr cop)
  let factor := 2 * ((4 : ℝ)^k - 1)
  have fac : 0 < factor := mul_pos (by norm_num) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  filter_upwards [tend.eventually (Filter.eventually_ge_atTop (|c| * (factor * D) + 1))]
    with i wide
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : Nonempty {a : Fin k → ℤ // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  apply le_ciInf
  rintro ⟨a, ha⟩
  by_contra! bad
  obtain ⟨u, v, b, hb, hv, hu⟩ := Shared.Gain.primitive_gain a ha
  have marked : ∃ j, ¬ (p : ℤ) ∣ u j := by
    by_contra! div
    have hd : (p : ℤ) ∣ 1 := hv ▸ (show (p : ℤ) ∣ v ⬝ᵥ u from
      Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (div j) _)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))
  have vanish := splittingAndRounding_aux_vanish (T := T i) (F := F i)
    (dvd_mul_right Q (N+1)) hb hu (bad.trans lC)
  obtain ⟨pos, upper, tu⟩ := splittingAndRounding_aux_minor (adm i)
  obtain ⟨r, z, w, good, nn, load, mass⟩ :=
    largeWidthForcesMarkedPacking (T i) (F i) hk (adm i).2.1 p hp u marked (by omega)
  have pc (j) := splittingAndRounding_aux_binary (adm i) (good j).1 (good j).2.1
  have hw : ∑ j, w j ≤ c := by
    refine bound (T i) (fun j t ↦ (F i t j : ZMod L)) (u ᵥ* F i) (adm i).1
      (fun y hy hz ↦ by rw [vanish y hy hz]; exact dvd_zero _) z w
      (fun j ↦ ⟨(pc j).1, ?_⟩) nn (fun e ↦ ?_)
    · rw [← dotProduct_mulVec]
      exact (good j).2.2
    · refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (load e)
      rcases (pc j).1.1 e with h|h <;> simp [h]
  have hp' : (0 : ℝ) < rankMinorMax ((T i).fromRows (F i)) := by exact_mod_cast pos
  have le := (div_le_iff₀ (mul_pos fac hp')).mp (mass.trans hw)
  have step : c * (factor * (rankMinorMax ((T i).fromRows (F i)) : ℝ)) ≤ |c| * (factor * D) :=
    mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left (by exact_mod_cast upper) fac.le)
      (mul_pos fac hp').le (abs_nonneg _)
  have nn' : 0 ≤ |c| * (factor * D) := by positivity
  change |c| * (factor * D) + 1 ≤ width (levelPolytope (T i) (F i)) at wide
  linarith only [le, step, nn', wide]

theorem splittingAndRounding_aux_uniform (k D : ℕ) (hD : 1 ≤ D) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ)
      (F : Matrix (Fin k) (Fin n) ℤ), Admissible D T F → SplittingBound (kerZ T) F B := by
  obtain ⟨B, hB, split⟩ := Shared.Gain.generalSplitting k D hD
  refine ⟨B, hB, ?_⟩
  intro n m T F h
  have st := splittingAndRounding_aux_stack h
  exact splittingAndRounding_aux_split hB (split T F le_rfl st.tu st.full st.pivot st.bound)

end GroupOptimization.DeltaModularIP.StableBox
end
