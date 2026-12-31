import GeneralDeltaIP.Triangular.Active

/-!
# Bounding the number of consecutive nonregular grades

For the step from `c` to `c+1`, test a single cut at `m = 2^(c+1)`. The
cycle from the first layer either pairs nontrivially with a parameter
pinned on the cut, or vanishes on all such parameters. In the first case
the middle interval already has `m-1` nonregular grades at length at most
`c`, a contradiction. In the second case the suffix has at most `m-2`
such grades. This implements the two descents of 2adcffdd0703a29d(2)
without having to maximize over possible cuts.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary GroupOptimization.GeneralDeltaIP.Flag Function

/-- Transport the indicated stretch of a chain into a single grade. -/
private theorem interval_nonregular {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {F : ℕ → Set ι} {k a n : ℕ} {B : Set ι} (hf : Monotone F)
    (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1))))
    (hak : a + n ≤ k) (hb : F (a + n) ⊆ B) :
    let G := fun j => (Subtype.val : ↥(B \ F a) → ι) ⁻¹' F (a + j)
    Monotone G ∧ ∀ j, j < n → ¬ Regular (grade (grade U (F a) B) (G j) (G (j+1))) := by
  intro G
  constructor
  · intro i j hij
    exact Set.preimage_mono (hf (by omega : a + i ≤ a + j))
  · intro j hj
    exact nonregular_grade_grade U (hf (Nat.le_add_right a j)) (hf (Nat.le_succ _))
      ((hf (by omega : a + j + 1 ≤ a + n)).trans hb) (hn _ (by omega))

private theorem chain_bound (c : ℕ) {ι : Type} [Fintype ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) (F : ℕ → Set ι) (k : ℕ)
    (hf : Monotone F) (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1))))
    (hc : tau U ≤ c) : k ≤ 2 ^ (c + 1) - 2 := by
  classical
  induction c generalizing ι k with
  | zero =>
    have hu := tau_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
    by_cases hk : 0 < k
    · exact False.elim (hn 0 hk (regular_grade U (hf (by decide)) hu))
    · omega
  | succ c ih =>
    let m := 2 ^ (c + 1)
    have hm : 2 ≤ m := by unfold m; rw [pow_succ]; have := Nat.two_pow_pos c; omega
    rw [pow_succ]
    change k ≤ m * 2 - 2
    by_cases hk : k ≤ m
    · omega
    obtain ⟨_, A, hl, hlen⟩ := exists_optimal U
    have hn₁ : ¬ Regular (project U (F 1)) :=
      fun h => hn 0 (by omega) (regular_grade_of_regular_project U (hf (by decide)) h)
    obtain ⟨x, t, ha, hs⟩ := exists_active_of_nonregular_project hl _ hn₁
    have hs' : support x ⊆ F m := hs.trans (hf (by omega))
    by_cases hz : ∀ u, Pinned A (F m) u → pairing A x u = 0
    · have hsuf := ha.strict_suffix hl hs' hz
      obtain ⟨hg, hbad⟩ := interval_nonregular (a := m) (n := k - m) (B := Set.univ)
        hf hn (by omega) (Set.subset_univ _)
      have : k - m ≤ m - 2 := ih _ _ (k - m) hg hbad (by omega)
      omega
    · push Not at hz
      obtain ⟨u, hp, hu⟩ := hz
      have hau : Active A x u := ⟨ha.cycle, fun e he => hp e (hs' he), hu⟩
      have hmid := hau.strict_grade hl hs (hf (by omega : 1 ≤ m)) hp
      obtain ⟨hg, hbad⟩ := interval_nonregular (a := 1) (n := m - 1) (B := F m)
        hf hn (by omega) (hf (by omega))
      have : m - 1 ≤ m - 2 := ih _ _ (m - 1) hg hbad (by omega)
      omega

/-- Arbitrary consecutive nonregular layers, with no endpoint conditions. -/
theorem nonregular_chain_le {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (F : ℕ → Set ι) (k : ℕ) (hf : Monotone F)
    (hn : ∀ i, i < k → ¬ Regular (grade U (F i) (F (i+1)))) :
    k ≤ 2 ^ (tau U + 1) - 2 :=
  chain_bound _ U F k hf hn le_rfl

end GroupOptimization.GeneralDeltaIP.Triangular
