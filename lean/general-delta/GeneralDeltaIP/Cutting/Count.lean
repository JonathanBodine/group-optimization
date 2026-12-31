import GeneralDeltaIP.Cutting.Progress
import GeneralDeltaIP.Threshold.Basic

/-! # Counting the possible cutting gains -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r S M : ℕ} {G : Type} [AddCommGroup G]
  {P : Fiber N h r G} {I : Box N} {c : Fin N → ℤ}

theorem Box.Contains.gain_le {W : Matrix (Fin r) (Fin N) ℤ}
    {x : Fin N → ℤ} (hx : I.Contains x) (hw : ∀ i j, |W i j| ≤ (M : ℤ)) (i : Fin r) :
    |(W *ᵥ x) i| ≤ ((N*M : ℕ) : ℤ) := by
  change |∑ j, W i j * x j| ≤ _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have h (j : Fin N) : |W i j * x j| ≤ (M : ℤ) := by
    rcases hx.binary j with hz|hz
    · simp [hz]
    · simpa only [hz,mul_one] using hw i j
  exact (Finset.sum_le_sum fun j _ ↦ h j).trans (by simp)

private def encode (l : ℕ) (u : Fin r → ℤ) (i : Fin r) : Fin (2*l+1) :=
  ⟨min (2*l) (u i + l).toNat,by omega⟩

private theorem encode_inj {l : ℕ} {u v : Fin r → ℤ}
    (hu : ∀ i, |u i| ≤ (l : ℤ)) (hv : ∀ i, |v i| ≤ (l : ℤ))
    (he : encode l u = encode l v) : u = v := by
  ext i
  have h := congrArg Fin.val (congrFun he i)
  have ha := abs_le.mp (hu i)
  have hb := abs_le.mp (hv i)
  simp only [encode] at h
  omega

theorem Oracles.Stored.length_le {xs : List (Fin N → ℤ)} (hs : Stored P I S c xs)
    (hw : ∀ i j, |P.W i j| ≤ (M : ℤ)) : xs.length ≤ (2 * N * M + 1)^r := by
  have hb (u) (hu : u ∈ xs.map (P.W *ᵥ ·)) : ∀ i, |u i| ≤ ((N*M : ℕ) : ℤ) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    exact (hs.1 x hx).1.1.gain_le hw
  have hn := hs.2.map_on (f := encode (N*M)) fun u hu v hv ↦ encode_inj (hb u hu) (hb v hv)
  simpa [Fintype.card_fun,mul_assoc] using hn.length_le_card

end GroupOptimization.GeneralDeltaIP.Gain
