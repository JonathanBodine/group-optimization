import GeneralDeltaChallenges.CubeReturn
import GeneralDeltaIP.Homogeneous.Results
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V K : Type} [AddCommGroup K] {p d : ℕ}

/-- By Pascal's identity a period of the previous binomial coefficient
adds a constant to this coefficient. Repeating the shift kills the constant. -/
private theorem shift (kill : ∀ a : K, p • a = 0) (a : K) (k x : ℕ) :
    (x + p^k).choose k • a = x.choose k • a := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let b := (p^k).choose (k+1) • a
    have step (y : ℕ) :
        (y + p^k).choose (k+1) • a = y.choose (k+1) • a + b := by
      induction y with
      | zero => simp [b]
      | succ y inner =>
        rw [Nat.succ_add, Nat.choose_succ_succ, add_smul, ih, inner,
          Nat.choose_succ_succ, add_smul, add_assoc]
    have many (t : ℕ) :
        (x + p^k * t).choose (k+1) • a = x.choose (k+1) • a + t • b := by
      induction t with
      | zero => simp
      | succ t inner => rw [Nat.mul_succ, ← add_assoc, step, inner, succ_nsmul, add_assoc]
    rw [pow_succ, many, kill, add_zero]

private theorem choose_eq (kill : ∀ a : K, p • a = 0) (a : K) {k x y : ℕ}
    (le : k ≤ d) (eq : x ≡ y [MOD p^d]) :
    x.choose k • a = y.choose k • a := by
  have many (z t : ℕ) : (z + p^k * t).choose k • a = z.choose k • a := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← add_assoc, shift kill, ih]
  have small := eq.of_dvd (pow_dvd_pow p le)
  rcases le_total x y with xy | yx
  · obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add xy).mp small
    exact (many x t).symm
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add yx).mp small.symm
  exact many y t

private theorem expand (w : Finset V → K) {T U : Finset V} (sub : T ⊆ U) :
    evaluate w T = ∑ k ∈ range (U.card+1), ∑ A ∈ powersetCard k T, w A := by
  rw [evaluate, sum_powerset]
  refine sum_subset (range_mono (Nat.succ_le_succ (card_le_card sub))) ?_
  intro k _ miss
  rw [mem_range] at miss
  rw [powersetCard_eq_empty.mpr (by omega), sum_empty]

/-- On a homogeneous set the value depends only on the size modulo the period. -/
private theorem compare (kill : ∀ a : K, p • a = 0)
    {w : Finset V → K} (bound : OrderBound d w) {U : Finset V}
    (same : ∀ A ⊆ U, ∀ B ⊆ U, A.card = B.card → A.card ≤ d → w A = w B)
    {S T : Finset V} (su : S ⊆ U) (tu : T ⊆ U)
    (eq : S.card ≡ T.card [MOD p^d]) : evaluate w S = evaluate w T := by
  rw [expand w su, expand w tu]
  refine sum_congr rfl ?_
  intro k hk
  obtain ⟨A, au, card⟩ := exists_subset_card_eq (Nat.le_of_lt_succ (mem_range.mp hk))
  have value {R : Finset V} (sub : R ⊆ U) :
      ∑ B ∈ powersetCard k R, w B = R.card.choose k • w A := by
    rw [← card_powersetCard, ← sum_const]
    refine sum_congr rfl ?_
    intro B hb
    obtain ⟨br, size⟩ := mem_powersetCard.mp hb
    rcases le_or_gt k d with le | lt
    · exact same B (br.trans sub) A au (size.trans card.symm) (size.le.trans le)
    rw [bound B (lt.trans_eq size.symm), bound A (lt.trans_eq card.symm)]
  rw [value su, value tu]
  rcases le_or_gt k d with le | lt
  · exact choose_eq kill _ le eq
  rw [bound A (lt.trans_eq card.symm), smul_zero, smul_zero]

theorem repeatCube : Repeat := by
  intro K _ _ d
  let p := Fintype.card K
  obtain ⟨n, pick⟩ := homogeneous d p (p^d)
  refine ⟨n, ?_⟩
  rintro V _ S large f ⟨w, bound, law⟩
  obtain ⟨T, sub, count, same⟩ := pick S large (Fintype.equivFin K ∘ w)
  refine ⟨T, sub, card_pos.mp (count ▸ pow_pos Fintype.card_pos _), ?_⟩
  rw [law, law]
  apply compare (p := p) (fun _ : K ↦ card_nsmul_eq_zero) bound _ (Subset.rfl : T ⊆ T)
    (empty_subset _)
  · rw [count, card_empty]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  intro A ha B hb eq le
  exact (Fintype.equivFin K).injective (same A ha B hb eq le)

theorem separate : Separate := by
  intro K G _ _ _ _ p q d co left right
  obtain ⟨m, mp, mq⟩ := Nat.chineseRemainder ((co.pow_left d).pow_right d) 1 0
  obtain ⟨n, pick⟩ := homogeneous d (Fintype.card (K × G)) (m+1)
  refine ⟨n, ?_⟩
  rintro V _ S large f g ⟨w, wf, fl⟩ ⟨z, zg, gl⟩ diff
  let e := Fintype.equivFin (K × G)
  obtain ⟨U, us, count, same⟩ := pick S large (fun A ↦ e (w A, z A))
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨T, tu, size⟩ := exists_subset_card_eq (show m ≤ U.card by omega)
  refine ⟨T, tu.trans us, ?_, ?_⟩
  · rw [gl, gl]
    apply compare right zg _ tu (empty_subset _)
    · rw [size, card_empty]
      exact mq
    intro A ha B hb eq le
    exact congrArg Prod.snd (e.injective (same A ha B hb eq le))
  apply ne_of_eq_of_ne _ (diff i (us hi))
  rw [fl, fl]
  apply compare left wf _ tu (singleton_subset_iff.mpr hi)
  · rw [size, card_singleton]
    exact mp
  intro A ha B hb eq le
  exact congrArg Prod.fst (e.injective (same A ha B hb eq le))

end GroupOptimization.GeneralDeltaIP.PolyHit
