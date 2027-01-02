import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Terrain.SortedScore
import GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization.Pricing

/-!
# Pricing stable sets, signed thresholds and coupling on arms (Appendix Q)

Equation (Q.1) occurs in the proof of Theorem 15.3. The proof of Theorem 15.4
numbers its two claims locally in Appendix Q.2. Appendix Q.6 combines menu
requests on one side of a separator in a signed sum tree.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix
open Polyhedra (intVec)
open Circuits (realMat)
open scoped Classical symmDiff
open StableBox (AritySum SupermodularOn Piece OddPackingAtMost weight Readings Placement Link
  IsLink linkGraph ComponentPacking IsReading)

open StableBoxApp

section

open Shared.Stable Finset

/-- Minimize the remaining gain per unused pin. The supporting inequality
extends to sets of size at least K because their remaining gain is nonnegative. -/
private theorem stableSetPrices_aux_ratio {V : Type} [DecidableEq V] [Fintype V]
    (M : Market V) (K : ℕ) (hK : 0 < K) :
    ∃ (J : Finset V) (η : ℚ), J.card < K ∧ 0 ≤ η ∧
      (M.left J : ℚ) = η * (K - (J.card : ℚ)) ∧
      ∀ P : Finset V, η * (K - (P.card : ℚ)) ≤ M.left P := by
  let ratio (P : Finset V) : ℚ := (M.left P : ℚ) / (K - (P.card : ℚ))
  let pins := univ.filter fun P : Finset V ↦ P.card < K
  obtain ⟨J, hJ, hmin⟩ := exists_min_image pins ratio ⟨∅, by simp [pins, hK]⟩
  have small : J.card < K := (mem_filter.mp hJ).2
  have pos : 0 < (K : ℚ) - J.card := sub_pos.mpr (by exact_mod_cast small)
  have nn : 0 ≤ ratio J := div_nonneg (Int.cast_nonneg (M.left_nonneg J)) pos.le
  refine ⟨J, ratio J, small, nn, (div_mul_cancel₀ _ pos.ne').symm, fun P ↦ ?_⟩
  by_cases hp : P.card < K
  · exact (le_div_iff₀ (sub_pos.mpr (show (P.card : ℚ) < K by exact_mod_cast hp))).mp
      (hmin P (mem_filter.mpr ⟨mem_univ _, hp⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hp))).trans
    (Int.cast_nonneg (M.left_nonneg P))

/-- Charge each pin its marginal drop less the common ratio. Replacing the
pins met by a feasible flip with a local transversal bounds its net gain. -/
private theorem stableSetPrices_aux_prices {V : Type} [DecidableEq V] [Fintype V]
    {M : Market V} {b : ℕ} {W : ℤ} (hb : 1 ≤ b) (rules : M.Rules b W) :
    ∃ (J : Finset V) (π : V → ℚ), J.card < 4 * b ∧
      0 ≤ π ∧ (∀ i ∉ J, π i = 0) ∧ ∀ D, M.F D →
      (∑ i ∈ J, π i) + 4 * ((M.gain D : ℚ) - ∑ i ∈ D, π i) ≤ M.left ∅ := by
  obtain ⟨J, η, small, nn, eq, low⟩ := stableSetPrices_aux_ratio M (4 * b) (by omega)
  obtain ⟨d, _, drop, total⟩ := rules.chain J
  let π (i : V) : ℚ := if i ∈ J then d i - η else 0
  have charge (D : Finset V) :
      ∑ i ∈ D, π i = ((∑ i ∈ D ∩ J, d i : ℤ) : ℚ) - (D ∩ J).card * η := by
    unfold π
    rw [← sum_filter, filter_mem_eq_inter, sum_sub_distrib, sum_const, nsmul_eq_mul,
      Int.cast_sum]
  refine ⟨J, π, small, ?_, fun i hi ↦ ite_eq_right hi, fun D hD ↦ ?_⟩
  · intro i
    change 0 ≤ π i
    by_cases hi : i ∈ J
    · rw [show π i = d i - η from ite_eq_left hi, sub_nonneg]
      have cap := drop {i}
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi), sum_singleton] at cap
      have size : ((J \ {i}).card : ℚ) + 1 = J.card := by
        exact_mod_cast (show (J \ {i}).card + 1 = J.card by
          rw [← erase_eq, card_erase_add_one hi])
      have bound := Int.cast_le (R := ℚ) |>.mpr cap
      rw [Int.cast_add] at bound
      linarith only [low (J \ {i}), eq, bound, congrArg (η * ·) size]
    · exact le_of_eq (ite_eq_right hi).symm
  obtain ⟨P, few, replaced⟩ := Market.replace rules J hD
  have size : (P.card : ℚ) + (D ∩ J).card ≤ (J.card : ℚ) + b := by
    have split : (J \ D).card + (D ∩ J).card = J.card := by
      rw [inter_comm, card_sdiff_add_card_inter]
    exact_mod_cast (show P.card + (D ∩ J).card ≤ J.card + b by omega)
  have cap := Int.cast_le (R := ℚ) |>.mpr (replaced.trans (drop D))
  have sum := congrArg (Int.cast : ℤ → ℚ) total
  rw [Int.cast_add, Int.cast_add] at cap
  rw [Int.cast_add] at sum
  rw [charge J, inter_self, charge D]
  have lower := low P
  push_cast at lower eq
  linarith only [cap, sum, lower, eq, mul_le_mul_of_nonneg_left size nn]

/-- The bits read by a term suffice also after complementing at Y. -/
private theorem stableSetPrices_aux_arity {ν : ℕ} {V G : Type} [DecidableEq V] [AddCommGroup G]
    {ψ : Finset V → G} (hψ : AritySum ν (fun i X ↦ i ∈ X) ψ) (Y : Finset V) :
    AritySum ν (fun i X ↦ i ∈ X) (fun X ↦ ψ (Shared.Stable.flip Y X)) := by
  obtain ⟨l, f, hf, localTerm⟩ := hψ
  refine ⟨l, fun j X ↦ f j (Shared.Stable.flip Y X), fun _ ↦ hf _, fun j ↦ ?_⟩
  obtain ⟨J, size, reads⟩ := localTerm j
  refine ⟨J, size, fun X Z agree ↦ reads _ _ fun i hi ↦ ?_⟩
  simp only [Shared.Stable.flip, mem_union, mem_sdiff, agree i hi]

/-- Apply the blocking bound on the lattice of closed subsets of each
feasible change. Only optimality in the label class is used. -/
private theorem stableSetPrices_aux_rules {g ν b : ℕ} {V G : Type}
    [d : DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
    (hc : BlockingBound g ν b) (H : Graph V) (w : V → ℤ)
    (ψ : Finset V → G) (hG : Fintype.card G ≤ g) (hψ : AritySum ν (fun i X ↦ i ∈ X) ψ)
    (Y : Finset V) (ind : Independent H Y)
    (best : ∀ S, Independent H S → ψ S = ψ Y → (∑ i ∈ S, w i) ≤ ∑ i ∈ Y, w i) :
    ∃ W, (market H univ w Y).Rules b W := by
  -- Use the same equality test as in the blocking bound.
  have dec : d = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst d
  let M := market H univ w Y
  refine ⟨univ.sup' univ_nonempty M.gain, by simp [market, closed],
    fun a b ↦ closed.union a b, fun a b ↦ closed.inter a b,
    fun h ↦ closed_of_flip h.1 h.2, fun _ ↦ le_sup' M.gain (mem_univ _), ?_⟩
  intro D real
  let L : Set (Finset V) := {U | U ⊆ D ∧ closed H univ Y U}
  let F := fun U ↦ (M.gain U : ℝ)
  have law : SupermodularOn L F := by
    refine Transversal.Reward.mk ?_ (by simp [L, closed]) ?_ (by simp [F, Market.gain])
    · rw [Positive.RingFamily, Set.coe_toFinset]
      constructor <;> rintro U ⟨u, cu⟩ T ⟨t, ct⟩
      · exact ⟨union_subset u t, cu.union ct⟩
      · exact ⟨inter_subset_left.trans u, cu.inter ct⟩
    · intro U T _ _
      simp only [Pi.neg_apply, F, Market.gain, ← neg_add, ← Int.cast_add]
      rw [add_comm (∑ i ∈ U ∩ T, M.g i), sum_union_inter]
  have changes : ∀ U ∈ L, 0 < F U →
      ψ (Shared.Stable.flip Y U) ≠ ψ (Shared.Stable.flip Y ∅) := by
    rintro U ⟨sub, cl⟩ pos same
    have bound := best _ (cl.independent sub ind real.2)
      (by simpa [Shared.Stable.flip] using same)
    have nonpos : M.gain U ≤ 0 := (flip_gain Y U w).symm.trans_le (sub_nonpos.mpr bound)
    exact pos.not_ge (Int.cast_nonpos.mpr nonpos)
  obtain ⟨P, size, hit⟩ := hc.2 hG _ (stableSetPrices_aux_arity hψ Y) L F law changes
  simp only [Positive.Meets, Set.mem_toFinset] at hit
  refine ⟨P, size, fun U sub cl disj ↦ ?_⟩
  by_contra! pos
  obtain ⟨i, hi⟩ := hit U ⟨sub, cl⟩ (Int.cast_pos.mpr pos)
  exact disjoint_left.mp disj (mem_inter.mp hi).1 (mem_inter.mp hi).2

private theorem stableSetPrices_aux_gain {n : ℕ} (H : Graph (Fin n)) (w : Fin n → ℤ)
    (Y X : Finset (Fin n)) : (market H univ w Y).gain X = flipGain w Y X := by
  have split : X \ Y ∪ X ∩ Y = X := by ext i; simp
  have sep : Disjoint (X \ Y) (X ∩ Y) :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  change (∑ i ∈ X, signed Y w i) = (∑ i ∈ X \ Y, w i) - ∑ i ∈ X ∩ Y, w i
  conv_lhs => rw [← split, sum_union sep]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ hi ↦ ite_eq_right (mem_sdiff.mp hi).2)
    (sum_congr rfl fun _ hi ↦ ite_eq_left (mem_inter.mp hi).2)

/-- Equation (Q.1) (Pricing). In the proof of Theorem 15.3 (Simultaneous lists
of stable sets), fix an attainable query and its unique p′-optimum Y. Under the
packing and query bounds of that theorem, with c_* from Lemma 15.1, there are
nonnegative prices on fewer than 4c_* pins whose sum plus four times the priced
improvement over Y is at most the largest gain of a closed flip. -/
theorem stableSetPrices {n q g ν cStar : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (hc : BlockingBound g ν cStar)
    (H : SimpleGraph (Fin n)) (hH : OddPackingAtMost H q) (p : Fin n → ℤ)
    (ψ : Finset (Fin n) → G) (hG : Fintype.card G ≤ g) (hψ : AritySum ν (fun i X ↦ i ∈ X) ψ)
    (r : G) (Y : Finset (Fin n)) (hY : UniqueOptimum H (perturbedProfit p) ψ r Y) :
    let p' := perturbedProfit p
    ∃ (J : Finset (Fin n)) (π : Fin n → ℚ), J.card < 4 * cStar ∧
      0 ≤ π ∧ (∀ i ∉ J, π i = 0) ∧
      (∑ i ∈ J, π i) + 4 * (I H p' Y π - (weight p' Y : ℚ)) ≤ 𝓜 H p' Y ∅ := by
  intro w
  let Γ : Graph (Fin n) := ⟨H.Adj, fun _ _ e ↦ e.symm⟩
  have ind (S : Finset (Fin n)) : Independent Γ S ↔ H.IsIndepSet S :=
    ⟨fun h _ hi _ hj _ ↦ h hi hj, fun h _ hi _ hj e ↦ h hi hj (H.ne_of_adj e) e⟩
  have best (S : Finset (Fin n)) (hs : Independent Γ S) (same : ψ S = ψ Y) :
      weight w S ≤ weight w Y := by
    rcases eq_or_ne S Y with rfl | ne
    · exact le_rfl
    exact (hY.2.2 S ((ind S).mp hs) (same.trans hY.2.1) ne).le
  obtain ⟨W, rules⟩ := stableSetPrices_aux_rules hc Γ w ψ hG hψ Y ((ind Y).mpr hY.1) best
  obtain ⟨J, π, size, nn, supp, bound⟩ := stableSetPrices_aux_prices hc.1 rules
  refine ⟨J, π, size, nn, supp, ?_⟩
  obtain ⟨X, cl, sep, eq⟩ := rules.left_witness ∅
  have left : (market Γ univ w Y).left ∅ ≤ 𝓜 H w Y ∅ := by
    rw [← eq, stableSetPrices_aux_gain]
    exact le_sup' _ (mem_filter.mpr ⟨mem_univ _, fun i hi j hj e hX ↦
      cl.2 j hX hj i hi e.symm, sep⟩)
  have attains : ∃ S : Finset (Fin n), H.IsIndepSet S ∧
      I H w Y π = (weight w S : ℚ) - ∑ i ∈ S ∆ Y, π i := by
    unfold I
    obtain ⟨S, hS, he⟩ := exists_mem_eq_sup'
      (s := univ.filter fun S : Finset (Fin n) ↦ H.IsIndepSet S)
      ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩
      (fun S ↦ (weight w S : ℚ) - ∑ i ∈ S ∆ Y, π i)
    exact ⟨S, (mem_filter.mp hS).2, he⟩
  obtain ⟨S, hS, he⟩ := attains
  have twice : Shared.Stable.flip Y (S ∆ Y) = S := by
    rw [symmDiff_comm]
    exact flip_twice Y S
  have gain : (market Γ univ w Y).gain (S ∆ Y) = weight w S - weight w Y := by
    have h := flip_gain Y (S ∆ Y) w
    rw [twice] at h
    exact h.symm
  have cap := bound (S ∆ Y) ⟨subset_univ _, twice.symm ▸ (ind S).mpr hS⟩
  rw [gain, Int.cast_sub] at cap
  rw [he, sub_right_comm]
  exact cap.trans (Int.cast_le.mpr left)

end

section

open Finset Shared.Terrain

private def signedThresholdReadings_aux_step (j : ℕ) (x : ℝ) : ℤ :=
  if (j : ℝ) ≤ |x| then (SignType.sign x : ℤ) else 0

private theorem signedThresholdReadings_aux_neg (j : ℕ) (x : ℝ) :
    signedThresholdReadings_aux_step j (-x) = -signedThresholdReadings_aux_step j x := by
  simp [signedThresholdReadings_aux_step, Left.sign_neg, apply_ite Neg.neg]

/-- A level keeps the order of the two signed entries, including ties. -/
private theorem signedThresholdReadings_aux_mono (j : ℕ) (hj : 1 ≤ j) :
    Monotone (signedThresholdReadings_aux_step j) := by
  have pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  let above (x : ℝ) : ℤ := if (j : ℝ) ≤ x then 1 else 0
  have mono : Monotone above := by
    intro x y h
    unfold above
    split_ifs <;> norm_num
    linarith
  have form (x : ℝ) : signedThresholdReadings_aux_step j x = above x - above (-x) := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [signedThresholdReadings_aux_step, above, sign_neg h, abs_of_neg h,
        (h.trans pos).not_ge, apply_ite Neg.neg]
    · simp [signedThresholdReadings_aux_step, above]
    simp [signedThresholdReadings_aux_step, above, sign_pos h, abs_of_pos h,
      ((neg_neg_of_pos h).trans pos).not_ge]
  intro x y h
  rw [form, form]
  exact sub_le_sub (mono h) (mono (neg_le_neg h))

/-- Counting the active levels rounds a single coordinate toward zero. -/
private theorem signedThresholdReadings_aux_sum {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ levels a, signedThreshold a j i = truncate (a i) := by
  have bound : ⌊|a i|⌋₊ ≤ univ.sup (fun k ↦ ⌊|a k|⌋₊) :=
    Finset.le_sup (f := fun k ↦ ⌊|a k|⌋₊) (mem_univ i)
  have active : (levels a).filter (fun j : ℕ ↦ (j : ℝ) ≤ |a i|) = Icc 1 ⌊|a i|⌋₊ := by
    ext j
    simp only [mem_filter, levels, mem_Icc, ← Nat.le_floor_iff (abs_nonneg (a i))]
    omega
  unfold signedThreshold
  rw [← sum_filter, active, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, Int.natCast_floor_eq_floor (abs_nonneg _)]
  rcases lt_trichotomy (a i) 0 with h | h | h
  · simp [truncate, h.not_ge, abs_of_neg h, sign_neg h]
  · simp [truncate, h]
  simp [truncate, h.le, abs_of_pos h, sign_pos h]

/-- Write the reading as a difference, padding a unary reading with zero.
This representation works at every level and after truncation. -/
private theorem signedThresholdReadings_aux_pair {n : ℕ} (a : Fin n → ℝ)
    (ρ : Fin n → ℤ) (hρ : IsReading ρ) :
    ∃ x y : ℝ, intVec ℝ ρ ⬝ᵥ a = x - y ∧
      (∀ j, ρ ⬝ᵥ signedThreshold a j =
        signedThresholdReadings_aux_step j x - signedThresholdReadings_aux_step j y) ∧
      (∑ j ∈ levels a, ρ ⬝ᵥ signedThreshold a j) = truncate x - truncate y := by
  let s := univ.filter (fun i ↦ ρ i ≠ 0)
  let z := fun i ↦ (ρ i : ℝ) * a i
  have hs : (s : Set (Fin n)) = Function.support ρ := by ext; simp [s]
  have card := hρ.2
  rw [← hs, Set.ncard_coe_finset, Set.mem_Icc] at card
  have realEq : intVec ℝ ρ ⬝ᵥ a = ∑ i ∈ s, z i := by
    symm
    exact sum_subset (subset_univ s) fun i _ hi ↦ by simp [z, show ρ i = 0 by simpa [s] using hi]
  have coeff (i) : ρ i = -1 ∨ ρ i = 0 ∨ ρ i = 1 := by
    have := abs_le.mp (hρ.1 i)
    omega
  have dot (v : Fin n → ℤ) : ρ ⬝ᵥ v = ∑ i ∈ s, ρ i * v i := by
    symm
    exact sum_subset (subset_univ s) fun i _ hi ↦ by simp [show ρ i = 0 by simpa [s] using hi]
  have stepEq (j) : ρ ⬝ᵥ signedThreshold a j = ∑ i ∈ s, signedThresholdReadings_aux_step j (z i) := by
    rw [dot]
    refine sum_congr rfl fun i _ ↦ ?_
    change ρ i * signedThresholdReadings_aux_step j (a i) = _
    rcases coeff i with h | h | h <;> simp [z, h, signedThresholdReadings_aux_neg]
    simp [signedThresholdReadings_aux_step]
  have sumEq : (∑ j ∈ levels a, ρ ⬝ᵥ signedThreshold a j) = ∑ i ∈ s, truncate (z i) := by
    rw [← dotProduct_sum, dot]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_apply, signedThresholdReadings_aux_sum]
    rcases coeff i with h | h | h <;> simp [z, h, truncate_neg]
    simp [truncate]
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with one | two
  · obtain ⟨i, eq⟩ := card_eq_one.mp one
    refine ⟨z i, 0, by simp [realEq, eq], fun j ↦ ?_, by simp [sumEq, eq, truncate]⟩
    simp [stepEq, eq, signedThresholdReadings_aux_step]
  obtain ⟨i, k, ne, eq⟩ := card_eq_two.mp two
  refine ⟨z i, -z k, by simp [realEq, eq, sum_pair ne], fun j ↦ ?_, ?_⟩
  · simp [stepEq, eq, sum_pair ne, signedThresholdReadings_aux_neg]
  simp [sumEq, eq, sum_pair ne, truncate_neg]

/-- Appendix Q.2, Claim 1 (Readings of the signed thresholds). Under the standing
assumptions of Theorem 15.4 in CommonBox, x* is a maximizing vertex and x a nearest
optimal integral point of label r. For a = x − x* and every reading ρ, the values
ρvʲ have the weak sign of ρa and their absolute values sum to at most ⌈|ρa|⌉.
When ρa vanishes, every ρvʲ vanishes. -/
theorem signedThresholdReadings {n m q g ν : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) (h : CommonBox q g ν R c ψ r xStar x) :
    let a := intVec ℝ x - xStar
    let v := signedThreshold a
    ∀ ρ : Fin n → ℤ, IsReading ρ →
      (∀ j ∈ levels a, (0 ≤ intVec ℝ ρ ⬝ᵥ a → 0 ≤ ρ ⬝ᵥ v j) ∧
        (intVec ℝ ρ ⬝ᵥ a ≤ 0 → ρ ⬝ᵥ v j ≤ 0)) ∧
      (∑ j ∈ levels a, |ρ ⬝ᵥ v j|) ≤ ⌈|intVec ℝ ρ ⬝ᵥ a|⌉ := by
  intro a v ρ hρ
  obtain ⟨u, w, value, step, total⟩ := signedThresholdReadings_aux_pair a ρ hρ
  rw [value]
  have signs (j) (hj : j ∈ levels a) :
      (0 ≤ u - w → 0 ≤ ρ ⬝ᵥ v j) ∧ (u - w ≤ 0 → ρ ⬝ᵥ v j ≤ 0) := by
    have mono := signedThresholdReadings_aux_mono j (mem_Icc.mp hj).1
    dsimp only [v]
    rw [step]
    exact ⟨fun h ↦ sub_nonneg.mpr (mono (sub_nonneg.mp h)),
      fun h ↦ sub_nonpos.mpr (mono (sub_nonpos.mp h))⟩
  refine ⟨signs, ?_⟩
  have ceil := Int.le_ceil |u - w|
  have nn := (abs_nonneg _).trans ceil
  rcases le_total 0 (u - w) with hp | hn
  · have eq (j) (hj : j ∈ levels a) := abs_of_nonneg ((signs j hj).1 hp)
    rw [sum_congr rfl eq, show (∑ j ∈ levels a, ρ ⬝ᵥ v j) = _ from total]
    exact_mod_cast truncate_diff nn ((le_abs_self _).trans ceil)
  have eq (j) (hj : j ∈ levels a) := abs_of_nonpos ((signs j hj).2 hn)
  rw [sum_congr rfl eq, sum_neg_distrib, show (∑ j ∈ levels a, ρ ⬝ᵥ v j) = _ from total, neg_sub]
  exact_mod_cast truncate_diff nn (show w - u ≤ (⌈|u - w|⌉ : ℝ) by
    rw [← neg_sub]; exact (neg_le_abs _).trans ceil)

end

namespace StableBox

variable {n m : ℕ}

/-- Every reading coefficient is zero or ±1. -/
theorem Readings.entries (R : Readings n m) (i : Fin m) : ∀ j, |R.A i j| ≤ 1 :=
  (R.isReading i).1

/-- Every reading uses one or two variables. -/
theorem Readings.arity (R : Readings n m) (i : Fin m) :
    (Function.support (R.A i)).ncard ∈ Set.Icc 1 2 := (R.isReading i).2

end StableBox

/-- Appendix Q.2, Claim 2 (Feasibility after subtracting a subset sum). Under the
standing assumptions of the proof of Theorem 15.4 in CommonBox, take x nearest to
the maximizing vertex x* among integral optima of label r. Subtracting the signed
thresholds of x − x* at any subset of levels leaves an integral point of 𝒬.
The label may change. -/
theorem subtractSignedThresholds {n m q g ν : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) (h : CommonBox q g ν R c ψ r xStar x) :
    let a := intVec ℝ x - xStar
    let v := signedThreshold a
    ∀ J ⊆ levels a, intVec ℝ (x - ∑ j ∈ J, v j) ∈ R.Q := by
  intro a v J hJ i
  let ρ := R.A i
  let d := intVec ℝ ρ ⬝ᵥ a
  let s := ∑ j ∈ J, ρ ⬝ᵥ v j
  obtain ⟨signs, total⟩ := signedThresholdReadings R c ψ r xStar x h ρ
    (R.isReading i)
  have size : |s| ≤ ⌈|d|⌉ := by
    refine (Finset.abs_sum_le_sum_abs (fun j ↦ ρ ⬝ᵥ v j) J).trans (le_trans ?_ total)
    exact Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ ↦ abs_nonneg _
  have cast (z : Fin n → ℤ) :
      (realMat R.A *ᵥ intVec ℝ z) i = ((ρ ⬝ᵥ z : ℤ) : ℝ) := by
    change intVec ℝ ρ ⬝ᵥ intVec ℝ z = _
    simp [intVec, dotProduct]
  have diff : d = ((ρ ⬝ᵥ x : ℤ) : ℝ) - (realMat R.A *ᵥ xStar) i := by
    rw [← cast]
    exact dotProduct_sub _ _ _
  have star := (show xStar ∈ R.Q from h.vertex.1) i
  have feasible := h.feasible i
  rw [cast] at feasible ⊢
  rw [dotProduct_sub, dotProduct_sum]
  constructor
  · apply Int.cast_le.mpr
    by_cases hd : 0 ≤ d
    · have hs : 0 ≤ s := Finset.sum_nonneg fun j hj ↦ (signs j (hJ hj)).1 hd
      exact (sub_le_self _ hs).trans (Int.cast_le.mp feasible.1)
    -- An increasing row has integral slack at least the rounded distance.
    have slack : ⌈|d|⌉ ≤ R.upper i - ρ ⬝ᵥ x := by
      rw [Int.ceil_le, abs_of_neg (lt_of_not_ge hd), Int.cast_sub]
      linarith only [diff, star.1]
    change ρ ⬝ᵥ x - s ≤ R.upper i
    linarith only [slack, (neg_le_abs s).trans size]
  intro l hl
  apply Int.cast_le.mpr
  by_cases hd : d ≤ 0
  · have hs : s ≤ 0 := Finset.sum_nonpos fun j hj ↦ (signs j (hJ hj)).2 hd
    exact (Int.cast_le.mp (feasible.2 l hl)).trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hs))
  have slack : ⌈|d|⌉ ≤ ρ ⬝ᵥ x - l := by
    rw [Int.ceil_le, abs_of_pos (lt_of_not_ge hd), Int.cast_sub]
    linarith only [diff, star.2 l hl]
  change l ≤ ρ ⬝ᵥ x - s
  linarith only [slack, (le_abs_self s).trans size]

/-! ## Appendix Q.4. TU systems on subtrees -/

namespace StableBox

namespace tuSystemsOnSubtrees_aux_data

open Finset GroupConstrainedIP.Traces

variable {n m b l : ℕ} {T : Matrix (Fin m) (Fin n) ℤ} {S : SignedSumTree n b l}

private theorem tuSystemsOnSubtrees_aux_flow {a v : ℕ} {G : Polyhedra.Digraph v a}
    {D : Set (Fin a)} (tri : StarRefinement.DirectedTriangle G D) (d : ℤ) :
    G.outflow (fun i ↦ if i ∈ D then d else 0) = 0 := by
  obtain ⟨hd,f,arcs⟩ := tri
  choose g mem tail head using arcs
  have inj : Function.Injective g := fun i j h ↦
    f.injective ((tail i).symm.trans ((congrArg G.tail h).trans (tail j)))
  have de : D = Set.range g := by
    symm
    exact Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr mem)
      (by rw [Set.ncard_range_of_injective inj,hd,Nat.card_fin])
  have val (u : Fin v) (p : Fin a → Fin v) :
      GroupConstrainedIP.contribution p (fun i ↦ if i ∈ D then d else 0) u =
        ∑ j, if p (g j) = u then d else 0 := by
    rw [de]
    unfold GroupConstrainedIP.contribution
    rw [← sum_subset (subset_univ (univ.image g)) (by
      intro i _ hi
      have h : i ∉ Set.range g := by simpa using hi
      simp [h]),sum_image inj.injOn]
    simp
  apply sub_eq_zero.mpr
  funext u
  rw [val, val]
  simp [tail,head,Fin.sum_univ_three]
  abel

private theorem tuSystemsOnSubtrees_aux_star {a v : ℕ} {G : Polyhedra.Digraph v a}
    (loop : G.Loopless) {D : Set (Fin a)} (star : DirectedStar G D) (d : ℤ) :
    ∃ φ : Fin v → ℤ, ∀ i, (if i ∈ D then d else 0) = φ (G.head i) - φ (G.tail i) := by
  obtain ⟨_,u,rfl,h⟩ := star
  rcases h with h|h
  · refine ⟨fun v ↦ if v = u then -d else 0,fun i ↦ ?_⟩
    by_cases ht : G.tail i = u
    · have hn : G.head i ≠ u := fun he ↦ loop i (ht.trans he.symm)
      simp [ht,hn]
    have hn : G.head i ≠ u := fun he ↦ ht (h i (Or.inr he))
    simp [ht,hn]
  · refine ⟨fun v ↦ if v = u then d else 0,fun i ↦ ?_⟩
    by_cases ht : G.head i = u
    · have hn : G.tail i ≠ u := fun he ↦ loop i (he.trans ht.symm)
      simp [ht,hn]
    have hn : G.tail i ≠ u := fun he ↦ ht (h i (Or.inl he))
    simp [ht,hn]

private theorem tuSystemsOnSubtrees_aux_bag (h : S.Valid T) (u : Fin b)
    (D : Set (Fin (S.cols u))) (tri : S.VirtualTriangle u D) (d : ℤ) :
    S.A u *ᵥ (fun i ↦ if i ∈ D then d else 0) = 0 := by
  have valid := (h.2.2.2.2.2.2 u).2.2
  cases e : S.model u with
  | graphic v G =>
    rw [e] at valid
    exact (valid.2.1 _).mpr (tuSystemsOnSubtrees_aux_flow (valid.2.2 D tri) d)
  | cographic v G =>
    rw [e] at valid
    exact (valid.2.2.1 _).mpr (tuSystemsOnSubtrees_aux_star valid.2.1 (valid.2.2.2 D tri) d)
  | rTen f =>
    rw [e] at valid
    exact (valid.1 D tri).elim

private abbrev tuSystemsOnSubtrees_aux_I (S : SignedSumTree n b l) :=
  Σ u, Fin (S.cols u)

private def tuSystemsOnSubtrees_aux_pt (S : SignedSumTree n b l) (a : Fin l × Bool)
    (i : Fin (S.size a.1)) : tuSystemsOnSubtrees_aux_I S :=
  ⟨endpoint S.tree a.1 a.2, S.copy a.1 a.2 i⟩

private def tuSystemsOnSubtrees_aux_D (S : SignedSumTree n b l) (a : Fin l × Bool) :=
  Set.range (tuSystemsOnSubtrees_aux_pt S a)

private theorem tuSystemsOnSubtrees_aux_sep {a a' : Fin l × Bool} (ne : a ≠ a') :
    Disjoint (tuSystemsOnSubtrees_aux_D S a) (tuSystemsOnSubtrees_aux_D S a') := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i,rfl⟩ ⟨j,h⟩
  have eq : (⟨a'.1,a'.2,j⟩ : Σ j, Bool × Fin (S.size j)) = ⟨a.1,a.2,i⟩ :=
    Sum.inr.inj (S.placement.1 (a₁ := Sum.inr ⟨a'.1,a'.2,j⟩) (a₂ := Sum.inr ⟨a.1,a.2,i⟩) h)
  exact ne (congrArg (fun z : Σ j, Bool × Fin (S.size j) ↦ (z.1,z.2.1)) eq.symm)

private def tuSystemsOnSubtrees_aux_take (w : tuSystemsOnSubtrees_aux_I S → ℤ) (u : Fin b) :=
  fun i : Fin (S.cols u) ↦ w ⟨u,i⟩

private theorem tuSystemsOnSubtrees_aux_kernel (h : S.Valid T) (a : Fin l × Bool)
    (ha : S.size a.1 = 3) (d : ℤ) (u : Fin b) :
    S.A u *ᵥ tuSystemsOnSubtrees_aux_take
      (fun i ↦ if i ∈ tuSystemsOnSubtrees_aux_D S a then d else 0) u = 0 := by
  by_cases hu : endpoint S.tree a.1 a.2 = u
  · subst u
    have tri : S.VirtualTriangle (endpoint S.tree a.1 a.2) (Set.range (S.copy a.1 a.2)) :=
      ⟨a.1,a.2,ha,rfl,rfl⟩
    refine Eq.trans ?_ (tuSystemsOnSubtrees_aux_bag h _ _ tri d)
    apply congrArg (fun x ↦ S.A (endpoint S.tree a.1 a.2) *ᵥ x)
    funext i
    simp [tuSystemsOnSubtrees_aux_take, tuSystemsOnSubtrees_aux_D, tuSystemsOnSubtrees_aux_pt]
  have off (i : Fin (S.cols u)) : Sigma.mk u i ∉ tuSystemsOnSubtrees_aux_D S a := by
    rintro ⟨j,e⟩
    exact hu (congrArg Sigma.fst e)
  have zero : tuSystemsOnSubtrees_aux_take
      (fun i ↦ if i ∈ tuSystemsOnSubtrees_aux_D S a then d else 0) u = 0 := by
    ext i; simp [tuSystemsOnSubtrees_aux_take,off]
  rw [zero,mulVec_zero]

private theorem tuSystemsOnSubtrees_aux_coherent (h : S.Valid T) (L : Finset (Fin l × Bool))
    (s : Finset (tuSystemsOnSubtrees_aux_I S)) :
    ∃ w : tuSystemsOnSubtrees_aux_I S → ℤ,
      (∀ i, |w i| = if i ∈ s then 1 else 0) ∧
      (∀ u i, |(S.A u *ᵥ tuSystemsOnSubtrees_aux_take w u) i| ≤ 1) ∧
      ∀ a ∈ L, S.size a.1 = 3 → ∀ x ∈ tuSystemsOnSubtrees_aux_D S a,
        ∀ y ∈ tuSystemsOnSubtrees_aux_D S a, w x ≠ 0 → w y ≠ 0 → w x = w y := by
  induction L using Finset.induction_on generalizing s with
  | empty =>
    choose w hw bw using fun u ↦ (by_signs (S.A u)).mp (h.2.2.2.2.2.2 u).1
      (univ.filter fun i ↦ Sigma.mk u i ∈ s)
    refine ⟨fun i ↦ w i.1 i.2, ?_, bw, by simp⟩
    rintro ⟨u,i⟩
    simpa using hw u i
  | @insert a L ha ih =>
    let D := tuSystemsOnSubtrees_aux_D S a
    by_cases use : S.size a.1 = 3 ∧ ¬ Set.Subsingleton {i | i ∈ D ∧ i ∈ s}
    · have miss : Set.Subsingleton {i | i ∈ D ∧ i ∉ s} := by
        have ex := use.2
        simp only [Set.Subsingleton,Set.mem_ofPred_eq] at ex
        push Not at ex
        obtain ⟨_,⟨⟨i,rfl⟩,hi⟩,_,⟨⟨j,rfl⟩,hj⟩,hne⟩ := ex
        rintro _ ⟨⟨k,rfl⟩,hk⟩ _ ⟨⟨p,rfl⟩,hp⟩
        have ij : i ≠ j := fun e ↦ hne (congrArg _ e)
        have ik : i ≠ k := fun e ↦ hk (e ▸ hi)
        have ip : i ≠ p := fun e ↦ hp (e ▸ hi)
        have jk : j ≠ k := fun e ↦ hk (e ▸ hj)
        have jp : j ≠ p := fun e ↦ hp (e ▸ hj)
        have := use.1
        exact congrArg _ (show k = p by omega)
      let s' := univ.filter fun i ↦ if i ∈ D then i ∉ s else i ∈ s
      obtain ⟨w,hw,bw,good⟩ := ih s'
      obtain ⟨d,hd,hmiss⟩ : ∃ d : ℤ, |d| = 1 ∧ ∀ i ∈ D, i ∉ s → w i + d = 0 := by
        by_cases ho : ∃ x ∈ D, x ∉ s
        · obtain ⟨x,hx,nx⟩ := ho
          refine ⟨-w x,by simpa [s',hx,nx] using hw x,?_⟩
          intro i hi ni
          rw [show i = x from miss ⟨hi,ni⟩ ⟨hx,nx⟩,add_neg_cancel]
        exact ⟨1,by simp,fun i hi ni ↦ (ho ⟨i,hi,ni⟩).elim⟩
      let v := fun i ↦ if i ∈ D then d else 0
      have on (i) (hi : i ∈ D) : (w+v) i = if i ∈ s then d else 0 := by
        by_cases mem : i ∈ s
        · have z : w i = 0 := by simpa [s',hi,mem] using hw i
          simp [v,z,hi,mem]
        simpa [v,hi,mem] using hmiss i hi mem
      refine ⟨w+v,?_,?_,?_⟩
      · intro i
        by_cases hi : i ∈ D
        · rw [on i hi]
          split <;> simp [hd]
        simpa [s',v,hi] using hw i
      · intro u i
        have add : tuSystemsOnSubtrees_aux_take (w+v) u =
            tuSystemsOnSubtrees_aux_take w u + tuSystemsOnSubtrees_aux_take v u := rfl
        have kv : S.A u *ᵥ tuSystemsOnSubtrees_aux_take v u = 0 :=
          tuSystemsOnSubtrees_aux_kernel h a use.1 _ _
        rw [add,mulVec_add,kv,add_zero]
        exact bw u i
      intro c hc hc' i hi j hj ni nj
      rcases mem_insert.mp hc with rfl|hc
      · rw [on _ hi] at ni ⊢
        rw [on _ hj] at nj ⊢
        split_ifs at ni nj ⊢ <;> first | rfl | contradiction
      · have off : ∀ x ∈ tuSystemsOnSubtrees_aux_D S c, (w+v) x = w x := fun x hx ↦ by
          have out : x ∉ D := Set.disjoint_left.mp
            (tuSystemsOnSubtrees_aux_sep (S := S) (show c ≠ a by rintro rfl; contradiction)) hx
          simp [v,out]
        rw [off i hi] at ni ⊢
        rw [off j hj] at nj ⊢
        exact good c hc hc' i hi j hj ni nj
    obtain ⟨w,hw,bw,good⟩ := ih s
    refine ⟨w,hw,bw,?_⟩
    intro c hc hc'
    rcases mem_insert.mp hc with rfl|hc
    · have few := Classical.byContradiction fun hn ↦ use ⟨hc',hn⟩
      have mem (i) (hi : w i ≠ 0) : i ∈ s := by
        by_contra he
        exact hi (abs_eq_zero.mp (by simpa [he] using hw i))
      intro i hi j hj ni nj
      exact congrArg w (few (x := i) (y := j) ⟨hi,mem _ ni⟩ ⟨hj,mem _ nj⟩)
    exact good c hc hc'

private theorem tuSystemsOnSubtrees_aux_trace {a : ℕ} (ar : a = 0 ∨ a = 1 ∨ a = 3)
    (v : Fin a → ℤ) (wv : ∀ i, |v i| ≤ 1)
    (eq : a = 3 → ∀ i j, v i ≠ 0 → v j ≠ 0 → v i = v j) :
    let t := fun i ↦ if a = 1 then v i else v (SignedGraph.next (SignedGraph.next i)) - v i
    (∀ i, |t i| ≤ 1) ∧ ∀ i j, i ≠ j → |t i + t j| ≤ 1 := by
  intro t
  rcases ar with rfl|rfl|rfl
  · exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · exact ⟨by simpa [t] using wv, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
  have diff (i j : Fin 3) : |v i - v j| ≤ 1 := by
    by_cases hi : v i = 0
    · simpa [hi] using wv j
    by_cases hj : v j = 0
    · simpa [hj] using wv i
    simp [eq rfl i j hi hj]
  refine ⟨fun i ↦ diff _ _, ?_⟩
  intro i j ne
  have alt : SignedGraph.next (SignedGraph.next i) = j ∨
      SignedGraph.next (SignedGraph.next j) = i := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
  simp only [t, show (3:ℕ) ≠ 1 by decide, ite_false]
  rcases alt with e|e
  · rw [e, show v j - v i + (v (SignedGraph.next (SignedGraph.next j)) - v j) =
        v (SignedGraph.next (SignedGraph.next j)) - v i by abel]
    exact diff _ _
  rw [e, show v (SignedGraph.next (SignedGraph.next i)) - v i + (v i - v j) =
      v (SignedGraph.next (SignedGraph.next i)) - v j by abel]
  exact diff _ _

private theorem tuSystemsOnSubtrees_aux_pair {a : ℕ} (x y : Fin a → ℤ)
    (hx : (∀ i, |x i| ≤ 1) ∧ ∀ i j, i ≠ j → |x i + x j| ≤ 1)
    (hy : (∀ i, |y i| ≤ 1) ∧ ∀ i j, i ≠ j → |y i + y j| ≤ 1) :
    ∃ d : ℤˣ, ∀ i, |x i - (d : ℤ) * y i| ≤ 1 := by
  by_cases ok : ∀ i, |x i - y i| ≤ 1
  · exact ⟨1,by simpa using ok⟩
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  refine ⟨-1,fun j ↦ ?_⟩
  simp only [Units.val_neg,Units.val_one,neg_mul,one_mul,sub_neg_eq_add]
  have xi := abs_le.mp (hx.1 i)
  have yi := abs_le.mp (hy.1 i)
  have xj := abs_le.mp (hx.1 j)
  have yj := abs_le.mp (hy.1 j)
  rw [abs_le]
  rw [lt_abs] at hi
  by_cases e : i = j
  · subst j; omega
  have xp := abs_le.mp (hx.2 i j e)
  have yp := abs_le.mp (hy.2 i j e)
  omega

private theorem tuSystemsOnSubtrees_aux_switch (G : Assembly.Rooted b l) (d : Fin l → ℤˣ) :
    ∃ c : Fin b → ℤˣ, ∀ j, c (G.child j) = c (G.parent j) * d j := by
  let f (u : Fin b) (j : Fin l) := if u ∈ G.branch j then d j else 1
  refine ⟨fun u ↦ ∏ j, f u j,fun j ↦ ?_⟩
  have eq : ∏ a ∈ univ.erase j, f (G.child j) a = ∏ a ∈ univ.erase j, f (G.parent j) a := by
    refine prod_congr rfl fun a ha ↦ ?_
    simp only [f, G.cut a j (mem_erase.mp ha).1]
  change (∏ a, f (G.child j) a) = (∏ a, f (G.parent j) a) * d j
  rw [← prod_erase_mul _ (f (G.child j)) (mem_univ j), ← prod_erase_mul _ (f (G.parent j)) (mem_univ j), eq]
  simp [f,G.inside,G.outside]

private theorem tuSystemsOnSubtrees_aux_sign (h : S.Valid T)
    (s : Finset (tuSystemsOnSubtrees_aux_I S)) :
    ∃ w : tuSystemsOnSubtrees_aux_I S → ℤ,
      (∀ i, |w i| = if i ∈ s then 1 else 0) ∧
      (∀ u i, |(S.A u *ᵥ tuSystemsOnSubtrees_aux_take w u) i| ≤ 1) ∧
      (∀ j a i, |S.edgeTrace (tuSystemsOnSubtrees_aux_take w) j a i| ≤ 1) ∧
      ∀ j i, |S.edgeTrace (tuSystemsOnSubtrees_aux_take w) j false i -
        S.sign j i * S.edgeTrace (tuSystemsOnSubtrees_aux_take w) j true i| ≤ 1 := by
  obtain ⟨w,hw,bw,good⟩ := tuSystemsOnSubtrees_aux_coherent h univ s
  let t := S.edgeTrace (tuSystemsOnSubtrees_aux_take w)
  have lim (j : Fin l) (a : Bool) :
      (∀ i, |t j a i| ≤ 1) ∧ ∀ i k, i ≠ k → |t j a i + t j a k| ≤ 1 := by
    let v := fun i ↦ w (tuSystemsOnSubtrees_aux_pt S (j,a) i)
    have bound (i) : |v i| ≤ 1 := by unfold v; rw [hw]; split <;> decide
    exact tuSystemsOnSubtrees_aux_trace (S.arity j) v bound fun hj i k ↦
      good (j,a) (mem_univ _) hj _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
  choose d hd using fun j ↦ tuSystemsOnSubtrees_aux_pair _ _ (lim j false) (lim j true)
  have witness (j) : ∃ a : ℤˣ, ∀ i, S.sign j i = (a : ℤ) := by
    obtain ⟨a,h₁,h₂⟩ := h.2.2.2.2.1 j
    rcases h₁ with rfl|rfl
    · exact ⟨1,h₂⟩
    exact ⟨-1,h₂⟩
  choose a ha using witness
  obtain ⟨c,hc⟩ := tuSystemsOnSubtrees_aux_switch S.tree (fun j ↦ a j * d j)
  let z := fun i : tuSystemsOnSubtrees_aux_I S ↦ (c i.1 : ℤ) * w i
  have unit (u) : |(c u : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (c u) with e|e <;> simp [e]
  have et (j b' i) : S.edgeTrace (tuSystemsOnSubtrees_aux_take z) j b' i =
      (c (endpoint S.tree j b') : ℤ) * t j b' i := by
    simp [SignedSumTree.edgeTrace,SumTree.trace,tuSystemsOnSubtrees_aux_take,z,t,
      mul_sub,mul_ite]
  refine ⟨z,fun i ↦ by simp [z,abs_mul,unit,hw],?_,?_,?_⟩
  · intro u i
    have e : tuSystemsOnSubtrees_aux_take z u = (c u : ℤ) • tuSystemsOnSubtrees_aux_take w u := rfl
    rw [e,mulVec_smul,Pi.smul_apply,smul_eq_mul,abs_mul,unit,one_mul]
    exact bw u i
  · intro j a i
    rw [et,abs_mul,unit,one_mul]
    exact (lim j a).1 i
  intro j i
  have e : S.sign j i * (c (S.tree.child j) : ℤ) =
      (c (S.tree.parent j) : ℤ) * (d j : ℤ) := by
    rw [ha,hc]
    exact congrArg Units.val (show a j * (c (S.tree.parent j) * (a j * d j)) =
      c (S.tree.parent j) * d j by
      rw [mul_left_comm,← mul_assoc (a j),Int.units_mul_self,one_mul])
  rw [et,et]
  change |(c (S.tree.parent j) : ℤ) * t j false i -
    S.sign j i * ((c (S.tree.child j) : ℤ) * t j true i)| ≤ 1
  rw [← mul_assoc (S.sign j i),e,mul_assoc,← mul_sub,abs_mul,unit,one_mul]
  exact hd j i

private theorem tuSystemsOnSubtrees_aux_gh {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (hs : ∀ s : Finset J, ∃ w : J → ℤ,
      (∀ i, |w i| = if i ∈ s then 1 else 0) ∧ ∀ u, |(M *ᵥ w) u| ≤ 1) : TU M := by
  let e := Fintype.equivFin J
  have tu : TU (M.submatrix id e.symm) := by
    apply (by_signs _).mpr
    intro s
    obtain ⟨w,hw,bw⟩ := hs (s.image e.symm)
    refine ⟨w ∘ e.symm,fun i ↦ ?_,fun u ↦ ?_⟩
    · simp [hw]
    have eq : ((M.submatrix id e.symm) *ᵥ (w ∘ e.symm)) u = (M *ᵥ w) u :=
      Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
    exact eq.symm ▸ bw u
  convert tu.submatrix id e using 1
  ext; simp

private abbrev tuSystemsOnSubtrees_aux_rows (S : SignedSumTree n b l) (B : Set (Fin b)) :=
  (Σ u, Fin (S.rows u)) ⊕ ((Σ j, Fin (S.size j)) ⊕ S.Coordinates B)

private def tuSystemsOnSubtrees_aux_read (S : SignedSumTree n b l) (B : Set (Fin b))
    (y : tuSystemsOnSubtrees_aux_I S → ℤ) : tuSystemsOnSubtrees_aux_rows S B → ℤ
  | .inl ⟨u,i⟩ => if u ∈ B then (S.A u *ᵥ tuSystemsOnSubtrees_aux_take y u) i else 0
  | .inr (.inl ⟨j,i⟩) => if S.tree.parent j ∈ B ∧ S.tree.child j ∈ B then
      S.edgeTrace (tuSystemsOnSubtrees_aux_take y) j false i -
        S.sign j i * S.edgeTrace (tuSystemsOnSubtrees_aux_take y) j true i else 0
  | .inr (.inr (.inl e)) => y (S.real e)
  | .inr (.inr (.inr ⟨j,i⟩)) => if S.tree.parent j.val ∈ B then
      S.edgeTrace (tuSystemsOnSubtrees_aux_take y) j.val false i else
      S.edgeTrace (tuSystemsOnSubtrees_aux_take y) j.val true i

private def tuSystemsOnSubtrees_aux_map (S : SignedSumTree n b l) (B : Set (Fin b)) :
    (tuSystemsOnSubtrees_aux_I S → ℤ) →ₗ[ℤ] (tuSystemsOnSubtrees_aux_rows S B → ℤ) where
  toFun := tuSystemsOnSubtrees_aux_read S B
  map_add' x y := by
    funext i
    have add (u : Fin b) : tuSystemsOnSubtrees_aux_take (x+y) u =
        tuSystemsOnSubtrees_aux_take x u + tuSystemsOnSubtrees_aux_take y u := rfl
    rcases i with ⟨u,i⟩|⟨j,i⟩|e|⟨j,i⟩
    · simp [tuSystemsOnSubtrees_aux_read,add,mulVec_add]; split <;> simp
    all_goals
      simp [tuSystemsOnSubtrees_aux_read, SignedSumTree.edgeTrace, SumTree.trace,
        tuSystemsOnSubtrees_aux_take]
    all_goals split_ifs <;> ring
  map_smul' a x := by
    funext i
    have scale (u : Fin b) : tuSystemsOnSubtrees_aux_take (a • x) u =
        a • tuSystemsOnSubtrees_aux_take x u := rfl
    rcases i with ⟨u,i⟩|⟨j,i⟩|e|⟨j,i⟩
    · change (if u ∈ B then (S.A u *ᵥ tuSystemsOnSubtrees_aux_take (a • x) u) i else 0) =
        a * (if u ∈ B then (S.A u *ᵥ tuSystemsOnSubtrees_aux_take x u) i else 0)
      rw [scale,mulVec_smul]
      split <;> simp
    all_goals
      simp [tuSystemsOnSubtrees_aux_read, SignedSumTree.edgeTrace, SumTree.trace,
        tuSystemsOnSubtrees_aux_take]
    all_goals split_ifs <;> ring

private def tuSystemsOnSubtrees_aux_rhs (S : SignedSumTree n b l) (B : Set (Fin b)) :
    Matrix (tuSystemsOnSubtrees_aux_rows S B) (S.Coordinates B) ℤ :=
  fromRows 0 (fromRows 0 1)

private theorem tuSystemsOnSubtrees_aux_tu (h : S.Valid T) (B : Set (Fin b)) :
    TU ((tuSystemsOnSubtrees_aux_map S B).toMatrix'.fromCols (tuSystemsOnSubtrees_aux_rhs S B)) := by
  apply GroupConstrainedIP.Traces.append
  · apply tuSystemsOnSubtrees_aux_gh
    intro s
    obtain ⟨w,hw,bw,lim,matchBound⟩ := tuSystemsOnSubtrees_aux_sign h s
    refine ⟨w,hw,?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change ∀ i, |tuSystemsOnSubtrees_aux_read S B w i| ≤ 1
    rintro (⟨u,i⟩|⟨j,i⟩|e|⟨j,i⟩)
    · simp only [tuSystemsOnSubtrees_aux_read]
      split
      · exact bw _ _
      simp
    · simp only [tuSystemsOnSubtrees_aux_read]
      split
      · exact matchBound _ _
      simp
    · change |w (S.real e)| ≤ 1
      rw [hw]; split <;> decide
    · simp only [tuSystemsOnSubtrees_aux_read]
      split <;> exact lim _ _ _
  intro i
  refine ⟨.inr (.inr i),?_⟩
  ext (j|j|j) <;> simp [tuSystemsOnSubtrees_aux_rhs,Pi.single_apply,Matrix.one_apply]

private theorem tuSystemsOnSubtrees_aux_solution (B : Set (Fin b)) (x : S.Coordinates B → ℤ) :
    (∃ w, (tuSystemsOnSubtrees_aux_map S B).toMatrix' *ᵥ w =
      tuSystemsOnSubtrees_aux_rhs S B *ᵥ x) ↔ S.Coupled B x := by
  simp only [LinearMap.toMatrix'_mulVec,tuSystemsOnSubtrees_aux_rhs,fromRows_mulVec,
    zero_mulVec,one_mulVec]
  constructor
  · rintro ⟨w,h⟩
    let y := tuSystemsOnSubtrees_aux_take w
    refine ⟨y,?_,?_,?_⟩
    · intro u hu
      funext i
      have eq := congrFun h (.inl ⟨u,i⟩)
      change (if u ∈ B then (S.A u *ᵥ y u) i else 0) = 0 at eq
      exact (ite_eq_left hu).symm.trans eq
    · intro e
      exact congrFun h (.inr (.inr (.inl e)))
    intro j i z
    have read := congrFun h (.inr (.inr (.inr ⟨j,i⟩)))
    change (if S.tree.parent j.val ∈ B then S.edgeTrace y j.val false i else
      S.edgeTrace y j.val true i) = z at read
    by_cases hp : S.tree.parent j.val ∈ B
    · rw [ite_eq_left hp] at read
      refine ⟨fun _ ↦ read.symm,fun hc ↦ ?_⟩
      have matchEq := congrFun h (.inr (.inl ⟨j.val,i⟩))
      change (if S.tree.parent j.val ∈ B ∧ S.tree.child j.val ∈ B then
        S.edgeTrace y j.val false i - S.sign j.val i * S.edgeTrace y j.val true i else 0) = 0 at matchEq
      rw [ite_eq_left ⟨hp,hc⟩,sub_eq_zero] at matchEq
      rw [ite_eq_left hp]
      exact read.symm.trans matchEq
    · rw [ite_eq_right hp] at read
      exact ⟨fun h' ↦ (hp h').elim,fun _ ↦ by rw [ite_eq_right hp,one_mul]; exact read.symm⟩
  rintro ⟨y,ker,real,matchEq⟩
  refine ⟨fun z ↦ y z.1 z.2,?_⟩
  funext a
  rcases a with ⟨u,i⟩|⟨j,i⟩|e|⟨j,i⟩
  · change (if u ∈ B then (S.A u *ᵥ y u) i else 0) = 0
    split
    · next hu => rw [ker u hu]; rfl
    rfl
  · change (if S.tree.parent j ∈ B ∧ S.tree.child j ∈ B then
        S.edgeTrace y j false i - S.sign j i * S.edgeTrace y j true i else 0) = 0
    split
    · next h =>
      have a := matchEq ⟨j, Or.inl h.1⟩ i
      have e := (a.1 h.1).symm.trans (a.2 h.2)
      exact sub_eq_zero.mpr (by simpa [h.1] using e)
    rfl
  · exact real e
  change (if S.tree.parent j.val ∈ B then S.edgeTrace y j.val false i else
      S.edgeTrace y j.val true i) = x (.inr ⟨j,i⟩)
  by_cases hp : S.tree.parent j.val ∈ B
  · rw [ite_eq_left hp]
    exact ((matchEq j i).1 hp).symm
  rw [ite_eq_right hp]
  simpa [hp] using ((matchEq j i).2 (j.property.resolve_left hp)).symm

end tuSystemsOnSubtrees_aux_data
open tuSystemsOnSubtrees_aux_data in

/-- Lemma 17.1 (TU systems on subtrees). For every rooting of a signed sum tree
as in Theorem 6.4, the coupled lattice of each rooted subtree, including the
whole tree and each side with its boundary trace, is exactly an integer TU kernel. -/
theorem tuSystemsOnSubtrees {n m : ℕ} {b l : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (hT : TU T)
    (S : SignedSumTree n b l) (hS : S.Valid T) (B : Set (Fin b)) (hB : S.RootedSubtree B) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (S.Coordinates B) ℤ), TU A ∧
      ∀ x, A *ᵥ x = 0 ↔ S.Coupled B x := by
  obtain ⟨A,tu,spec⟩ := GroupConstrainedIP.Traces.project _ _ (tuSystemsOnSubtrees_aux_tu hS B)
  let e := Fintype.equivFin (tuSystemsOnSubtrees_aux_rows S B)
  refine ⟨_,A.submatrix e.symm id,tu.submatrix _ _,fun x ↦ ?_⟩
  have h : A *ᵥ x = 0 ↔ S.Coupled B x := by
    rw [← tuSystemsOnSubtrees_aux_solution]
    simpa only [GroupConstrainedIP.Traces.cast_int] using spec ℤ x
  rw [← h]
  exact ⟨fun hx ↦ funext fun i ↦ by
    have hh : (A *ᵥ x) (e.symm (e i)) = 0 := congrFun hx (e i)
    simpa using hh, fun hx ↦ funext fun i ↦ congrFun hx (e.symm i)⟩

end StableBox

/-! ## Appendix Q.6. Coupling requests on an arm of the central bag -/

namespace StableBoxApp

variable {n m b l : ℕ} {G : Type} [AddCommGroup G]

section

variable (S : SignedSumTree n b l) (j : Fin l) (s : Bool)

/-- Appendix Q.6, “The tree”. Cutting edge j gives a parent side (`false`) and a child side
(`true`). On either side, `.inl e` indexes a real element and `.inr ⟨⟨k, hk⟩, i⟩` indexes
trace entry i of an incident edge k, including the boundary edge j. -/
abbrev Side.Vector := S.Coordinates (S.subtree j s) → ℤ

/-- Appendix Q.6, “The tree”. A choice belongs to the coupled lattice of the side.
Only the real coordinates `.inl e` must be binary. Trace entries may have magnitude above one. -/
def Side.Choice (x : Side.Vector S j s) : Prop :=
  S.Coupled (S.subtree j s) x ∧ StableBox.Binary (fun e ↦ x (.inl e))

/-- Appendix Q.6, “The tree”. Both sides use the same trace coordinates at separator j. -/
abbrev Side.Trace := Fin (S.size j) → ℤ

/-- Appendix Q.6, “The tree”. At a triple, `SignedSumTree.edgeTrace` takes cyclic differences
of the raw values in `SumTree.trace`. The boundary entry `.inr ⟨⟨j, hj⟩, i⟩` stores the local trace.
Keep the parent trace (side 1) and multiply the child trace (side 2) by the matching sign. -/
def Side.trace (x : Side.Vector S j s) : Side.Trace S j :=
  have hj : S.tree.parent j ∈ S.subtree j s ∨ S.tree.child j ∈ S.subtree j s := by
    cases s
    · exact Or.inl (S.tree.outside j)
    · exact Or.inr (S.tree.inside j)
  fun i ↦ (if s then S.sign j i else 1) * x (.inr ⟨⟨j, hj⟩, i⟩)

/-- A root is a signed unit on a singleton or a transfer between two distinct
indices on a triple. The empty separator has no roots. -/
def IsRoot {d : ℕ} (t : Fin d → ℤ) : Prop :=
  (d = 1 ∧ ∃ i ε, t = signedUnit i ε) ∨
  (d = 3 ∧ ∃ i j, i ≠ j ∧ t = signedUnit i 1 - signedUnit j 1)

/-- Appendix Q.6, “Pairs on a side”. Only the real elements of a side contribute to its label. -/
def Side.label (γ : Fin n → G) (x : Side.Vector S j s) : G :=
  ∑ e : S.shore j s, x (.inl e) • γ e.val

end
open GainGraphs (GainMultidigraph)

/-- Theorem 13.4(ii) at group order bound g. After deleting at most m₀ vertices,
the packing labels are exactly the subgroup generated by the surviving cycle labels. -/
def PackingDeletionBound (g m₀ : ℕ) : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H], Fintype.card H ≤ g →
    ∀ {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E H),
      SignedCycles.PackingEquality Γ m₀

/-- Appendix Q.6. The bound J₀ on the number of high requests. -/
def requestBound (g m₀ : ℕ) : ℕ := max (3 * g) (6 * (m₀ + 1))

/-- The edge j points away from the side indexed by side j. No edge leaves the sink. -/
structure CentralBag (n b l : ℕ) where
  S : SignedSumTree n b l
  side : Fin l → Bool
  sink : Fin b
  inward : ∀ j, endpoint S.tree j (side j) ≠ sink

namespace CentralBag

variable (C : CentralBag n b l)

/-- All real and trace coordinates on the side pointing towards the sink at an arm. -/
abbrev Vector (j : Fin l) := Side.Vector C.S j (C.side j)

/-- The common trace coordinates at the two ends of the separator. -/
abbrev Trace (j : Fin l) := Side.Trace C.S j

/-- A choice belongs to the coupled lattice of the side. Only its real entries
must be binary, including when the boundary trace is larger than a root. -/
def Choice (j : Fin l) (x : C.Vector j) : Prop := Side.Choice C.S j (C.side j) x

/-- The boundary coordinate is stored in the incident bag's convention. Multiply
the child-side value by the matching sign to use the whole tree's convention. -/
def trace (j : Fin l) (x : C.Vector j) : C.Trace j := Side.trace C.S j (C.side j) x

/-- Only the real elements of this side contribute to its label. -/
def label (γ : Fin n → G) (j : Fin l) (x : C.Vector j) : G := Side.label C.S j (C.side j) γ x

/-- A high root has a witness on the whole tree. The nonzero binary real part
of this coupled vector is a word of the represented matrix (Section 17.1). -/
def High (n₀ : ℕ) (j : Fin l) (t : C.Trace j) : Prop :=
  IsRoot t ∧ ∃ x : C.S.Coordinates Set.univ → ℤ, C.S.Coupled Set.univ x ∧
    StableBox.Binary (fun e ↦ x (.inl e)) ∧ (fun e ↦ x (.inl e)) ≠ 0 ∧
    (fun i ↦ x (.inr ⟨⟨j, Or.inl (Set.mem_univ _)⟩, i⟩)) = n₀ • t

/-- All integer combinations of high roots at j, including the zero trace. -/
def highLattice (n₀ : ℕ) (j : Fin l) : AddSubgroup (C.Trace j) :=
  AddSubgroup.closure {t | C.High n₀ j t}

/-- The standing assumptions at the central bag. On the side each edge points
away from, a single homomorphism gives the labels of all choices in the high lattice. -/
structure Valid [Fintype G] (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (m₀ n₀ : ℕ) :
    Prop where
  tu : TU T
  tree : C.S.Valid T
  order : 2 ≤ Fintype.card G
  deletion : PackingDeletionBound (Fintype.card G) m₀
  large : 4 * (requestBound (Fintype.card G) m₀ + 2) < n₀
  linear : ∀ j, ∃ f : C.highLattice n₀ j →+ G, ∀ x, C.Choice j x →
    ∀ ht : C.trace j x ∈ C.highLattice n₀ j, C.label γ j x = f ⟨C.trace j x, ht⟩

/-- The branches incident to the sink are its arms. -/
def IsArm (j : Fin l) : Prop := endpoint C.S.tree j (!C.side j) = C.sink

/-- A menu request specifies zero or one root and an available label there.
Linearity forces the menu at zero to consist of zero alone. -/
def menu (γ : Fin n → G) (j : Fin l) (t : C.Trace j) : Set G :=
  {a | (t = 0 ∨ IsRoot t) ∧ ∃ x, C.Choice j x ∧ C.trace j x = t ∧ C.label γ j x = a}

end CentralBag
end StableBoxApp

section

open Finset

variable {n m b l m₀ n₀ r : ℕ} {G : Type} [AddCommGroup G]
  {C : CentralBag n b l} {j : Fin l} {γ : Fin n → G}

/-- Reindex the conformal decomposition of a TU kernel by its original columns. -/
private theorem coupleArmMenus_aux_split {E : Type} [Fintype E] {A : Matrix (Fin r) E ℤ}
    (tu : TU A) {x : E → ℤ} (hx : A *ᵥ x = 0) :
    ∃ (p : ℕ) (v : Fin p → E → ℤ), (∀ i, A *ᵥ v i = 0) ∧
      (∀ i a, |v i a| ≤ 1) ∧ (∑ i, v i) = x ∧
      (∀ a, ∑ i, |v i a| = |x a|) ∧
      ∀ i a, min 0 (x a) ≤ v i a ∧ v i a ≤ max 0 (x a) := by
  let e := Fintype.equivFin E
  have ker (u : Fin (Fintype.card E) → ℤ) :
      A.submatrix id e.symm *ᵥ u = A *ᵥ (u ∘ e) := by
    rw [submatrix_mulVec_equiv]
    rfl
  obtain ⟨p, v, atom, sum, mass, fit⟩ := Shared.Gain.atomization _
    (tu.submatrix id e.symm) (x ∘ e.symm) (by rw [ker]; simpa [Function.comp_def] using hx)
  refine ⟨p, fun i ↦ v i ∘ e, fun i ↦ (ker _).symm.trans (atom i).ker,
    fun i a ↦ (atom i).unit (e a), ?_, ?_, ?_⟩
  · funext a
    simpa [Finset.sum_apply] using sum (e a)
  · intro a
    simpa using mass (e a)
  intro i a
  simpa using fit i (e a)

private def coupleArmMenus_aux_trace (C : CentralBag n b l) (j : Fin l) :
    C.Vector j →+ C.Trace j where
  toFun := C.trace j
  map_zero' := by ext; simp [CentralBag.trace, Side.trace]
  map_add' x y := by ext; simp [CentralBag.trace, Side.trace, mul_add]

private def coupleArmMenus_aux_label (C : CentralBag n b l) (γ : Fin n → G) (j : Fin l) :
    C.Vector j →+ G where
  toFun := C.label γ j
  map_zero' := by simp [CentralBag.label, Side.label]
  map_add' x y := by simp [CentralBag.label, Side.label, add_smul, sum_add_distrib]

/-- On a triple the three cyclic differences telescope. -/
private theorem coupleArmMenus_aux_balance {x : C.Vector j}
    (hx : C.S.Coupled (C.S.subtree j (C.side j)) x) (hd : C.S.size j = 3)
    {T : Matrix (Fin m) (Fin n) ℤ} (ht : C.S.Valid T) :
    ∑ i, C.trace j x i = 0 := by
  obtain ⟨y, _, _, traces⟩ := hx
  have cyclic {d : ℕ} (h : d = 3) (v : Fin d → ℤ) :
      ∑ i, (v (SignedGraph.next (SignedGraph.next i)) - v i) = 0 := by
    subst d
    rw [Fin.sum_univ_three]
    change (v 2 - v 0) + (v 0 - v 1) + (v 1 - v 2) = 0
    abel
  have bal (s : Bool) : ∑ i, C.S.edgeTrace y j s i = 0 := by
    simpa only [SignedSumTree.edgeTrace, ite_eq_right (show C.S.size j ≠ 1 by omega)] using
      cyclic hd (C.S.trace y j s)
  obtain ⟨ε, _, sign⟩ := ht.2.2.2.2.1 j
  have he (i) : C.trace j x i =
      (if C.side j then ε else 1) * C.S.edgeTrace y j (C.side j) i := by
    unfold CentralBag.trace Side.trace
    split_ifs with h
    · rw [sign]
      conv_rhs => rw [h]
      congr 1
      have child : C.S.tree.child j ∈ C.S.subtree j (C.side j) := by
        rw [h]; exact C.S.tree.inside j
      have out : C.S.tree.parent j ∉ C.S.subtree j (C.side j) := by
        rw [h]; exact C.S.tree.outside j
      simpa only [ite_eq_right out, one_mul] using (traces ⟨j, Or.inr child⟩ i).2 child
    · have par : C.S.tree.parent j ∈ C.S.subtree j (C.side j) := by
        rw [Bool.eq_false_iff.mpr h]; exact C.S.tree.outside j
      simpa only [one_mul, Bool.eq_false_iff.mpr h] using (traces ⟨j, Or.inl par⟩ i).1 par
  simp_rw [he, ← mul_sum, bal, mul_zero]

/-- Among conformal unit steps toward a sufficiently large multiple of a
root, one has that exact trace. The third coordinate can account for at
most B uses, fewer than the number of positive uses of the first one. -/
private theorem coupleArmMenus_aux_find {d p N B : ℕ} {t w : Fin d → ℤ}
    (root : IsRoot t) (small : ∀ i, |w i| ≤ B) (large : 2 * B < N)
    (s : Fin p → Fin d → ℤ) (unit : ∀ a i, |s a i| ≤ 1)
    (balance : d = 3 → ∀ a, ∑ i, s a i = 0)
    (sum : ∀ i, ∑ a, s a i = (N : ℤ) * t i - w i)
    (mass : ∀ i, ∑ a, |s a i| = |(N : ℤ) * t i - w i|) :
    ∃ a, s a = t := by
  by_contra! none
  rcases root with ⟨rfl, i, ε, rfl⟩ | ⟨hd, i, k, ne, rfl⟩
  · have diff (a) : s a i ≠ (ε : ℤ) := by
      intro eq
      apply none a
      funext q
      rw [Subsingleton.elim q i]
      simpa [signedUnit] using eq
    have total := sum i
    have bd := abs_le.mp (small i)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have nonpos : ∑ a, s a i ≤ 0 := sum_nonpos fun a _ ↦ by
        have h := diff a
        simp only [Units.val_one] at h
        have := abs_le.mp (unit a i)
        omega
      simp [signedUnit] at total
      omega
    have nonneg : 0 ≤ ∑ a, s a i := sum_nonneg fun a _ ↦ by
      have h := diff a
      simp at h
      have := abs_le.mp (unit a i)
      omega
    simp [signedUnit] at total
    omega
  have hk : k ∈ univ.erase i := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
  have card : ((univ.erase i).erase k).card = 1 := by
    rw [card_erase_of_mem hk, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hd]
  obtain ⟨q, he⟩ := card_eq_one.mp card
  have hq : q ∈ (univ.erase i).erase k := by rw [he]; simp
  obtain ⟨qk, qi, _⟩ := (mem_erase.mp hq).imp_right mem_erase.mp
  have uses (a) : s a i ≤ |s a q| := by
    by_contra! lt
    have hi := abs_le.mp (unit a i)
    have hq := abs_lt.mp lt
    have eq := balance hd a
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hk, he, sum_singleton] at eq
    apply none a
    funext v
    simp only [Pi.sub_apply, signedUnit, Units.val_one]
    by_cases vi : v = i
    · subst v
      simp [ne]
      omega
    by_cases vk : v = k
    · subst v
      simp [ne.symm]
      omega
    have vq : v ∈ (univ.erase i).erase k :=
      mem_erase.mpr ⟨vk, mem_erase.mpr ⟨vi, mem_univ _⟩⟩
    rw [he, mem_singleton] at vq
    subst v
    simp [qi, qk]
    omega
  have le := sum_le_sum (s := univ) fun a _ ↦ uses a
  rw [sum, mass] at le
  simp [signedUnit, ne, qi, qk] at le
  have hi := abs_le.mp (small i)
  have hq := small q
  omega

variable {T : Matrix (Fin m) (Fin n) ℤ}
  {A : Matrix (Fin r) (C.S.Coordinates (C.S.subtree j (C.side j))) ℤ}

/-- Extract one conformal step with prescribed root trace. The sign
convention on the boundary preserves all absolute coordinate sums. -/
private theorem coupleArmMenus_aux_pick (ht : C.S.Valid T) (tu : TU A)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x)
    {x : C.Vector j} (hx : A *ᵥ x = 0) {N B : ℕ} {t w : C.Trace j}
    (root : IsRoot t) (small : ∀ i, |w i| ≤ B) (large : 2 * B < N)
    (goal : C.trace j x = N • t - w) :
    ∃ v : C.Vector j, A *ᵥ v = 0 ∧ C.trace j v = t ∧
      (∀ a, |v a| ≤ 1) ∧ ∀ a, min 0 (x a) ≤ v a ∧ v a ≤ max 0 (x a) := by
  obtain ⟨p, z, hz, unit, sum, mass, fit⟩ := coupleArmMenus_aux_split tu hx
  let s := fun a ↦ C.trace j (z a)
  have absTrace (i : Fin (C.S.size j)) :
      ∃ q, ∀ y : C.Vector j, |C.trace j y i| = |y q| := by
    obtain ⟨ε, u, sign⟩ := ht.2.2.2.2.1 j
    have hsign : |if C.side j then C.S.sign j i else 1| = 1 := by
      rcases u with rfl | rfl <;> simp [sign, apply_ite abs]
    have incident : C.S.tree.parent j ∈ C.S.subtree j (C.side j) ∨
        C.S.tree.child j ∈ C.S.subtree j (C.side j) := by
      cases C.side j
      · exact Or.inl (C.S.tree.outside j)
      · exact Or.inr (C.S.tree.inside j)
    exact ⟨.inr ⟨⟨j, incident⟩, i⟩, fun y ↦ by
      simp only [CentralBag.trace, Side.trace, abs_mul, hsign, one_mul]⟩
  have eq (i) : C.trace j x i = (N : ℤ) * t i - w i := by
    rw [goal, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  have total : ∑ a, s a = C.trace j x := by
    change (∑ a, coupleArmMenus_aux_trace C j (z a)) = coupleArmMenus_aux_trace C j x
    rw [← map_sum, sum]
  obtain ⟨a, ha⟩ := coupleArmMenus_aux_find root small large s
    (fun a i ↦ by
      obtain ⟨q, hq⟩ := absTrace i
      exact (hq _).trans_le (unit a q))
    (fun hd a ↦ coupleArmMenus_aux_balance ((ker _).mp (hz a)) hd ht)
    (fun i ↦ by rw [← Finset.sum_apply, total, eq])
    (fun i ↦ by
      obtain ⟨q, hq⟩ := absTrace i
      rw [← eq, hq, ← mass]
      exact sum_congr rfl fun a _ ↦ hq (z a))
  exact ⟨z a, hz a, ha, unit a, fit a⟩

variable [Fintype G]

/-- A nonnegative integral lift of trace zero has label zero even when its
real entries exceed one. Split it into binary choices of trace zero. -/
private theorem coupleArmMenus_aux_zero (h : C.Valid T γ m₀ n₀) (tu : TU A)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x)
    {x : C.Vector j} (hx : A *ᵥ x = 0) (nn : ∀ e, 0 ≤ x (.inl e))
    (zero : C.trace j x = 0) : C.label γ j x = 0 := by
  obtain ⟨p, z, hz, unit, sum, _, fit⟩ := coupleArmMenus_aux_split tu hx
  obtain ⟨f, linear⟩ := h.linear j
  change coupleArmMenus_aux_label C γ j x = 0
  rw [← sum, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  have choice : C.Choice j (z i) := by
    refine ⟨(ker _).mp (hz i), fun e ↦ ?_⟩
    have := fit i (.inl e)
    have := abs_le.mp (unit i (.inl e))
    have := nn e
    dsimp only
    omega
  have eq : C.trace j (z i) = 0 := by
    funext a
    have zeroCoord (q) (u : ℤ) (hu : u * x q = 0) : u * z i q = 0 := by
      rcases mul_eq_zero.mp hu with rfl | hq
      · exact zero_mul _
      have := fit i q
      rw [show z i q = 0 by omega, mul_zero]
    exact zeroCoord _ _ (congrFun zero a)
  have mem : C.trace j (z i) ∈ C.highLattice n₀ j := eq.symm ▸ (C.highLattice n₀ j).zero_mem
  exact (linear _ choice mem).trans ((congrArg f (Subtype.ext eq)).trans (map_zero f))

/-- Retain a single nonzero boundary step. All remaining summands
together have trace zero, so deleting them preserves the label. -/
private theorem coupleArmMenus_aux_reduce (h : C.Valid T γ m₀ n₀) (tu : TU A)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x)
    {x : C.Vector j} (hx : A *ᵥ x = 0) (nn : ∀ e, 0 ≤ x (.inl e))
    (root : C.trace j x = 0 ∨ IsRoot (C.trace j x)) :
    C.label γ j x ∈ C.menu γ j (C.trace j x) := by
  refine ⟨root, ?_⟩
  rcases root with zero | root
  · refine ⟨0, ⟨(ker _).mp (mulVec_zero _), fun _ ↦ Or.inl rfl⟩, ?_, ?_⟩
    · exact (map_zero (coupleArmMenus_aux_trace C j)).trans zero.symm
    exact (map_zero (coupleArmMenus_aux_label C γ j)).trans
      (coupleArmMenus_aux_zero h tu ker hx nn zero).symm
  obtain ⟨v, hv, eq, unit, fit⟩ := coupleArmMenus_aux_pick h.tree tu ker hx
    (N := 1) (B := 0) (w := 0) root (by simp) (by decide) (by simp)
  have bounds (e) : 0 ≤ v (.inl e) ∧ v (.inl e) ≤ x (.inl e) := by
    simpa only [min_eq_left (nn e), max_eq_right (nn e)] using fit (.inl e)
  refine ⟨v, ⟨(ker _).mp hv, fun e ↦ ?_⟩, eq, ?_⟩
  · have := bounds e
    have := abs_le.mp (unit (.inl e))
    dsimp only
    omega
  have trace : C.trace j (x - v) = 0 :=
    (map_sub (coupleArmMenus_aux_trace C j) x v).trans (sub_eq_zero.mpr eq.symm)
  have label := coupleArmMenus_aux_zero h tu ker
    (x := x - v) (by rw [mulVec_sub, hx, hv, sub_self])
    (fun e ↦ sub_nonneg.mpr (bounds e).2) trace
  exact (sub_eq_zero.mp ((map_sub (coupleArmMenus_aux_label C γ j) x v).symm.trans label)).symm

private theorem coupleArmMenus_aux_system (h : C.Valid T γ m₀ n₀) (j : Fin l) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (C.S.Coordinates (C.S.subtree j (C.side j))) ℤ),
      TU A ∧ ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x :=
  StableBox.tuSystemsOnSubtrees T h.tu C.S h.tree _ (.inr ⟨j, C.side j, rfl⟩)

private theorem coupleArmMenus_aux_sum (h : C.Valid T γ m₀ n₀) (tu : TU A)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x)
    {k : ℕ} (t : Fin k → C.Trace j) (a : Fin k → G) (ha : ∀ i, a i ∈ C.menu γ j (t i))
    (root : (∑ i, t i) = 0 ∨ IsRoot (∑ i, t i)) : (∑ i, a i) ∈ C.menu γ j (∑ i, t i) := by
  choose x hx tx lx using fun i ↦ (ha i).2
  have sum : A *ᵥ (∑ i, x i) = 0 := by
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ (ker _).mpr (hx i).1
  have nn (e) : 0 ≤ (∑ i, x i) (.inl e) := by
    rw [Finset.sum_apply]
    exact sum_nonneg fun i _ ↦ by rcases (hx i).2 e with h | h <;> simp [h]
  have trace : C.trace j (∑ i, x i) = ∑ i, t i :=
    (map_sum (coupleArmMenus_aux_trace C j) x univ).trans (sum_congr rfl fun i _ ↦ tx i)
  have label : C.label γ j (∑ i, x i) = ∑ i, a i :=
    (map_sum (coupleArmMenus_aux_label C γ j) x univ).trans (sum_congr rfl fun i _ ↦ lx i)
  rw [← trace, ← label]
  exact coupleArmMenus_aux_reduce h tu ker sum nn (by rwa [trace])

end

/-- Appendix Q.6, coupling rule (a). Any finite family of requests on one arm
whose traces sum to zero or one root gives a request with the summed label.
Nonempty menus at opposite roots are singletons with opposite labels. -/
theorem coupleArmMenus {n m b l m₀ n₀ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (C : CentralBag n b l)
    (h : C.Valid T γ m₀ n₀) (j : Fin l) (hj : C.IsArm j) :
    (∀ (k : ℕ) (t : Fin k → C.Trace j) (a : Fin k → G), (∀ i, a i ∈ C.menu γ j (t i)) →
      ((∑ i, t i) = 0 ∨ IsRoot (∑ i, t i)) → (∑ i, a i) ∈ C.menu γ j (∑ i, t i)) ∧
    ∀ t : C.Trace j, IsRoot t → (C.menu γ j t).Nonempty → (C.menu γ j (-t)).Nonempty →
      ∃ a : G, C.menu γ j t = {a} ∧ C.menu γ j (-t) = {-a} := by
  obtain ⟨r, A, tu, ker⟩ := coupleArmMenus_aux_system h j
  refine ⟨fun _ ↦ coupleArmMenus_aux_sum h tu ker, ?_⟩
  rintro t _ ⟨a, ha⟩ ⟨b, hb⟩
  have cancel (y z : G) (hy : y ∈ C.menu γ j t) (hz : z ∈ C.menu γ j (-t)) : y + z = 0 := by
    have req : y + z ∈ C.menu γ j 0 := by
      have both : ∀ i : Fin 2, ![y, z] i ∈ C.menu γ j (![t, -t] i) := by
        intro i
        fin_cases i
        · exact hy
        · exact hz
      simpa [Fin.sum_univ_two] using coupleArmMenus_aux_sum h tu ker _ _ both
        (Or.inl (by simp [Fin.sum_univ_two]))
    obtain ⟨x, hx, trace, label⟩ := req.2
    obtain ⟨f, linear⟩ := h.linear j
    have mem : C.trace j x ∈ C.highLattice n₀ j := by rw [trace]; exact AddSubgroup.zero_mem _
    exact label.symm.trans ((linear _ hx mem).trans
      ((congrArg f (Subtype.ext trace)).trans (map_zero f)))
  have eq : b = -a := eq_neg_of_add_eq_zero_right (cancel a b ha hb)
  refine ⟨a, Set.eq_singleton_iff_unique_mem.mpr ⟨ha, fun y hy ↦ ?_⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨eq ▸ hb, fun z hz ↦ ?_⟩⟩
  · exact add_right_cancel ((cancel y b hy hb).trans (cancel a b ha hb).symm)
  exact eq_neg_of_add_eq_zero_right (cancel a z ha hz)

section

variable {n m b l m₀ n₀ r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {C : CentralBag n b l} {j : Fin l} {γ : Fin n → G}
  {T : Matrix (Fin m) (Fin n) ℤ}
  {A : Matrix (Fin r) (C.S.Coordinates (C.S.subtree j (C.side j))) ℤ}

/-- Restrict the whole-tree witness, keeping the local convention on the
exposed edge. The sign in the arm trace restores the whole-tree value. -/
private theorem coupleHighRequests_aux_far {t : C.Trace j} (high : C.High n₀ j t) :
    ∃ y, C.Choice j y ∧ C.trace j y = n₀ • t := by
  obtain ⟨_, x, ⟨z, ker, real, matchEdge⟩, binary, _, trace⟩ := high
  let B := C.S.subtree j (C.side j)
  let y : C.Vector j := Sum.elim
    (fun e ↦ x (.inl ⟨e.val, Set.mem_univ _⟩))
    (fun p ↦ if C.S.tree.parent p.1.val ∈ B then C.S.edgeTrace z p.1.val false p.2
      else C.S.edgeTrace z p.1.val true p.2)
  have both (e) (i : Fin (C.S.size e)) :
      C.S.edgeTrace z e false i = C.S.sign e i * C.S.edgeTrace z e true i := by
    obtain ⟨par, child⟩ := matchEdge ⟨e, Or.inl (Set.mem_univ _)⟩ i
    simpa using (par (Set.mem_univ _)).symm.trans (child (Set.mem_univ _))
  refine ⟨y, ⟨⟨z, fun u _ ↦ ker u (Set.mem_univ _), fun e ↦ real ⟨e.val, Set.mem_univ _⟩, ?_⟩,
    fun e ↦ binary ⟨e.val, Set.mem_univ _⟩⟩, ?_⟩
  · intro e i
    simp only [y, Sum.elim_inr, B]
    by_cases hp : C.S.tree.parent e.val ∈ C.S.subtree j (C.side j) <;> simp [hp, both]
  funext i
  have eq : C.S.edgeTrace z j false i = (n₀ • t) i :=
    ((matchEdge ⟨j, Or.inl (Set.mem_univ _)⟩ i).1 (Set.mem_univ _)).symm.trans (congrFun trace i)
  rw [← eq]
  by_cases hs : C.side j = true
  · have hp : C.S.tree.parent j ∉ B := by
      unfold B
      rw [hs]
      exact C.S.tree.outside j
    simpa only [CentralBag.trace, Side.trace, y, Sum.elim_inr, ite_eq_right hp, ite_eq_left hs]
      using (both j i).symm
  have hp : C.S.tree.parent j ∈ B := by
    unfold B
    rw [Bool.eq_false_iff.mpr hs]
    exact C.S.tree.outside j
  simp only [CentralBag.trace, Side.trace, y, Sum.elim_inr, ite_eq_left hp, ite_eq_right hs,
    one_mul]

private theorem coupleHighRequests_aux_bound {d : ℕ} {t : Fin d → ℤ}
    (root : t = 0 ∨ IsRoot t) (i : Fin d) : |t i| ≤ 1 := by
  rcases root with rfl | ⟨_, j, ε, rfl⟩ | ⟨_, j, k, _, rfl⟩
  · simp
  · rcases Int.units_eq_one_or ε with rfl | rfl <;>
      by_cases e : i = j <;> simp [signedUnit, e]
  simp only [Pi.sub_apply, signedUnit, Units.val_one]
  split_ifs <;> norm_num

/-- A conformal step can be added to the current choice and removed from
the far choice. At the far end both traces lie in the high lattice. -/
private theorem coupleHighRequests_aux_step (h : C.Valid T γ m₀ n₀) (tu : TU A)
    (ker : ∀ x, A *ᵥ x = 0 ↔ C.S.Coupled (C.S.subtree j (C.side j)) x)
    {x : C.Vector j} (hx : C.Choice j x) {B : ℕ}
    (small : ∀ i, |C.trace j x i| ≤ B) (large : 2 * B < n₀)
    {t : C.Trace j} {a : G} (high : C.High n₀ j t) (req : a ∈ C.menu γ j t) :
    ∃ y, C.Choice j y ∧ C.trace j y = C.trace j x + t ∧ C.label γ j y = C.label γ j x + a := by
  obtain ⟨y, hy, ty⟩ := coupleHighRequests_aux_far high
  have kx := (ker x).mpr hx.1
  have ky := (ker y).mpr hy.1
  have drift : C.trace j (y - x) = n₀ • t - C.trace j x :=
    (map_sub (coupleArmMenus_aux_trace C j) y x).trans (congrArg (· - C.trace j x) ty)
  obtain ⟨v, kv, tv, _, fit⟩ := coupleArmMenus_aux_pick h.tree tu ker
    (x := y - x) (by rw [mulVec_sub, ky, kx, sub_self]) high.1 small large drift
  have bits (e) :
      ((x + v) (.inl e) = 0 ∨ (x + v) (.inl e) = 1) ∧
      ((y - v) (.inl e) = 0 ∨ (y - v) (.inl e) = 1) := by
    have fx := hx.2 e
    have fy := hy.2 e
    have fv := fit (.inl e)
    simp only [Pi.sub_apply, Pi.add_apply] at fx fy fv ⊢
    omega
  have next : C.Choice j (x + v) := ⟨(ker _).mp (by rw [mulVec_add, kx, kv, add_zero]),
    fun e ↦ (bits e).1⟩
  have back : C.Choice j (y - v) := ⟨(ker _).mp (by rw [mulVec_sub, ky, kv, sub_zero]),
    fun e ↦ (bits e).2⟩
  refine ⟨x + v, next, (map_add (coupleArmMenus_aux_trace C j) x v).trans
    (congrArg (C.trace j x + ·) tv), ?_⟩
  obtain ⟨z, hz, tz, lz⟩ := req.2
  obtain ⟨f, linear⟩ := h.linear j
  let L := C.highLattice n₀ j
  have mem : t ∈ L := AddSubgroup.subset_closure high
  have my : C.trace j y ∈ L := by rw [ty]; exact L.nsmul_mem mem _
  have mz : C.trace j z ∈ L := by rwa [tz]
  have tb : C.trace j (y - v) = C.trace j y - C.trace j z :=
    (map_sub (coupleArmMenus_aux_trace C j) y v).trans (congrArg (C.trace j y - ·) (tv.trans tz.symm))
  have mb : C.trace j (y - v) ∈ L := by rw [tb]; exact L.sub_mem my mz
  have lb : C.label γ j (y - v) = C.label γ j y - C.label γ j z := by
    rw [linear _ back mb, linear _ hy my, linear _ hz mz, ← map_sub]
    exact congrArg f (Subtype.ext tb)
  have lv : C.label γ j v = C.label γ j z :=
    sub_right_injective ((map_sub (coupleArmMenus_aux_label C γ j) y v).symm.trans lb)
  exact (map_add (coupleArmMenus_aux_label C γ j) x v).trans
    (congrArg (C.label γ j x + ·) (lv.trans lz))

end

/-- Appendix Q.6, coupling rule (b). One arbitrary request and up to J₀ high
requests, possibly repeated, are realized by one choice on the arm. Its trace
need not be zero or a root. -/
theorem coupleHighRequests {n m b l m₀ n₀ k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (C : CentralBag n b l)
    (h : C.Valid T γ m₀ n₀) (j : Fin l) (hj : C.IsArm j)
    (t : C.Trace j) (a : G) (ha : a ∈ C.menu γ j t)
    (hk : k ≤ requestBound (Fintype.card G) m₀)
    (u : Fin k → C.Trace j) (c : Fin k → G)
    (hu : ∀ i, C.High n₀ j (u i)) (hc : ∀ i, c i ∈ C.menu γ j (u i)) :
    ∃ x : C.Vector j, C.Choice j x ∧ C.trace j x = t + ∑ i, u i ∧
      C.label γ j x = a + ∑ i, c i := by
  obtain ⟨r, A, tu, ker⟩ := coupleArmMenus_aux_system h j
  induction k with
  | zero => simpa using ha.2
  | succ k ih =>
    obtain ⟨x, hx, tx, lx⟩ := ih (by omega) (fun i ↦ u i.castSucc) (fun i ↦ c i.castSucc)
      (fun i ↦ hu i.castSucc) (fun i ↦ hc i.castSucc)
    have small (i) : |C.trace j x i| ≤ ((k + 1 : ℕ) : ℤ) := by
      rw [tx, Pi.add_apply, Finset.sum_apply]
      calc
        _ ≤ |t i| + ∑ a : Fin k, |u a.castSucc i| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ 1 + ∑ _a : Fin k, (1 : ℤ) :=
          add_le_add (coupleHighRequests_aux_bound ha.1 i)
            (Finset.sum_le_sum fun a _ ↦ coupleHighRequests_aux_bound (.inr (hu a.castSucc).1) i)
        _ = _ := by simp [add_comm]
    have large : 2 * (k + 1) < n₀ := by
      have := h.large
      omega
    obtain ⟨y, hy, ty, ly⟩ := coupleHighRequests_aux_step h tu ker hx
      (B := k + 1) small large (hu (Fin.last k)) (hc (Fin.last k))
    exact ⟨y, hy, by rw [ty, tx, Fin.sum_univ_castSucc u, add_assoc],
      by rw [ly, lx, Fin.sum_univ_castSucc c, add_assoc]⟩

end GroupOptimization.DeltaModularIP
