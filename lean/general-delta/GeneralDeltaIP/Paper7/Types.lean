import GeneralDeltaIP.Paper7.Reduction

/-! # The two-part exchange for overlapping, signed lattice parts -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain

variable {N m r L Q : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x u : Fin N → ℤ} {f : Fin m → Fin N → ℤ}
  {i j : Fin m} {ε : ℝ}

private theorem pair_box (ij : i ≠ j) (hf : Parts Y x f)
    (box : SignedBox f univ (Exchange.signs i j) u) :
    Agrees x (f i - u) ∧ Agrees x (f j + u) := by
  have interval (k) :
      min 0 (f i k) + min 0 (-f j k) ≤ u k ∧ u k ≤ max 0 (f i k) + max 0 (-f j k) := by
    have h := box k
    have e (g : ℤ → ℤ) (hg : g 0 = 0) :
        ∑ t, g (Exchange.signs i j t * f t k) = g (f i k) + g (-f j k) := by
      rw [← sum_subset (subset_univ ({i,j} : Finset (Fin m))) (by
        intro t _ hn
        simp only [mem_insert,mem_singleton,not_or] at hn
        simp [Exchange.signs,hn.1,hn.2,hg])]
      simp [Exchange.signs,ij,ij.symm]
    rw [e (min 0) (by simp), e (max 0) (by simp)] at h
    exact h
  constructor <;> intro k <;> have h := interval k <;> have hi := hf.signs i k <;>
    have hj := hf.signs j k <;> simp only [Pi.sub_apply, Pi.add_apply] <;> omega

private theorem exchange (ij : i ≠ j) (hf : Parts Y x f) (hu : u ∈ Y)
    (h₁ : W *ᵥ f i - W *ᵥ u ≠ 0) (h₂ : W *ᵥ f j + W *ᵥ u ≠ 0)
    (box : SignedBox f univ (Exchange.signs i j) u) :
    Parts Y x (Exchange.move i j u f) := by
  obtain ⟨hi,hj⟩ := pair_box ij hf box
  refine ⟨?_,?_,?_,(Exchange.total i j u f).trans hf.total⟩
  · intro t
    unfold Exchange.move
    split_ifs <;> exact Y.add_mem (Y.sub_mem (hf.mem _) (by first | exact hu | exact Y.zero_mem))
      (by first | exact hu | exact Y.zero_mem)
  · intro t
    by_cases e : t = i
    · subst t
      intro he
      exact h₁ (by rw [← mulVec_sub,show f i - u = 0 by simpa [Exchange.move,ij] using he,mulVec_zero])
    by_cases e' : t = j
    · subst t
      intro he
      exact h₂ (by rw [← mulVec_add,show f j + u = 0 by simpa [Exchange.move,ij.symm] using he,mulVec_zero])
    simpa [Exchange.move,e,e'] using hf.nz t
  · intro t
    by_cases e : t = i
    · subst t
      simpa [Exchange.move,ij] using hi
    by_cases e' : t = j
    · subst t
      simpa [Exchange.move,ij.symm] using hj
    simpa [Exchange.move,e,e'] using hf.signs t

private theorem distinct (hf : Parts Y x f)
    (low : ∀ g : Fin m → Fin N → ℤ, Parts Y x g →
      ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i))
    (round : Rounded Y W f 2 L ε) (hL : 0 < L) (hQ : 2 < Q)
    (small : 1 / (Q : ℝ) ≤ ε) (i j : Fin m)
    (cong : ∀ t, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ readings W f i t - readings W f j t) :
    readings W f i = readings W f j := by
  by_contra ne
  have ij : i ≠ j := fun e => ne (congrArg (readings W f) e)
  obtain ⟨J,p,hJ,diff,hi,hj,drop⟩ := exchange_fraction hL hQ ne cong
  have tiny := (one_div_le_one_div_of_le (show (0 : ℝ) < Q by exact_mod_cast (by omega : 0 < Q))
    (show (Q : ℝ) ≤ J by exact_mod_cast hJ)).trans small
  have hs (t) : -1 ≤ Exchange.signs i j t ∧ Exchange.signs i j t ≤ 1 := by
    unfold Exchange.signs
    split_ifs <;> decide
  have pos : 0 < J := by omega
  have he : (∑ t, (1 / (J : ℝ) * (Exchange.signs i j t : ℝ)) • realGain (readings W f t)) =
      (L : ℝ) • realGain p := by
    rw [Exchange.read_pair,diff]
    ext
    simp only [realGain,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  obtain ⟨u,ht,hw,box⟩ := round _ (fun _ => 1 / (J : ℝ)) p hs (Exchange.signs_card i j)
    (fun _ => ⟨by positivity,tiny⟩) he
  have bound := low _ (exchange (W := W) ij hf ht (by rw [hw]; exact hi)
    (by rw [hw]; exact hj) box)
  have value := Exchange.account ij u f (fun x => energy (W *ᵥ x))
  simp only [mulVec_add,mulVec_sub,hw] at value
  unfold readings at bound drop
  omega

theorem types (r : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ),
      LongestTest Y W ε L → ∀ x ∈ Y, x ≠ 0 →
      ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Longest Y x f ∧ (univ.image (readings W f)).card ≤ K := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / (ε/2))
  let Q := q + 3
  have hQ : 2 < Q := by unfold Q; omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hs : 1 / (Q : ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ hQ',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp
      (hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega)))
  let M := L * Q * (Q + 1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M ^ r,?_⟩
  intro N Y W test x hx nz
  obtain ⟨m,f,hf,low⟩ := cheapest_longest W hx nz
  have pair : Rounded Y W f 2 L (ε/2) :=
    test.rounded hx hf (by positivity) (by push_cast; linarith)
  exact ⟨m,f,hf,mod_count hM _ (distinct hf.toParts low pair hL hQ hs)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
