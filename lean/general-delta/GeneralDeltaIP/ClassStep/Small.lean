import GeneralDeltaIP.ClassStep.Scale
import GeneralDeltaIP.PinLift.Results
import GeneralDeltaIP.Collective.Cone

/-!
# Using a lower-rank solver or a simpler class

A single radius and modulus work for three situations. Lower gain
dimension needs no deletion. Passing to the simpler class uses its
pinned solver. For rank loss we delete first and then drop every
coordinate forced to zero on the remaining nonnegative cone.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {P Q : Family} {a d C B N h r L J k M : ℕ}
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

namespace ClassStep

def Simpler (Q : Family) (a c : ℕ) (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ) (F : Finset (Fin N)) : Prop :=
  r ≤ a ∨ (∃ S : Finset (Fin N), S.card ≤ c ∧ Fits Q (restrictCols (F \ S) T)) ∨
    ∃ S : Finset (Fin N), S.card ≤ c ∧ gainRank T W (collective T (F \ S)) ≤ a

theorem small (closed : RestrictClosed P) (lower : ClassLift P a d)
    (other : ClassLift Q (a+1) d) (c : ℕ) :
    ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
      ∀ {N h r M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
        r ≤ a+1 → Frame T W d → Fits P T → L ∣ M →
        ∀ F, Simpler Q a c T W F →
        ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On F x →
          (∀ i, 0 ≤ x i ∧ x i ≤ ε) → realMatrix T *ᵥ x = 0 →
          realMatrix W *ᵥ x = (M : ℝ) • realGain p →
          ∃ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) ∧
            T *ᵥ z = 0 ∧ W *ᵥ z = (M : ℤ) • p := by
  obtain ⟨ε, L, he, hl, solve⟩ := lower
  obtain ⟨δ, hd, del⟩ := smallDeletion d c ε he
  obtain ⟨η, J, hn, hj, pin⟩ := pinReduction Q (a+1) d c other
  let R := L * d.factorial
  have hr : 0 < R := Nat.mul_pos hl (Nat.factorial_pos d)
  refine ⟨min ε (min δ η), R * J, lt_min he (lt_min hd hn), Nat.mul_pos hr hj, ?_⟩
  intro N h r M T W rank frame fit dvd F simplified x p hx box ht hw
  have dr : R ∣ M := (dvd_mul_right R J).trans dvd
  have limit (α : ℝ) (le : min ε (min δ η) ≤ α) (i) : 0 ≤ x i ∧ x i ≤ α :=
    ⟨(box i).1, (box i).2.trans le⟩
  rcases simplified with low | ⟨S, hs, simple⟩ | ⟨S, hs, loss⟩
  · obtain ⟨v, ve, vr⟩ := change_modulus ((dvd_mul_right L d.factorial).trans dr) p
    obtain ⟨z, bits, ker, val⟩ := solve T W low frame fit x v
      (limit ε (min_le_left _ _)) ht (hw.trans vr.symm)
    exact ⟨z, bits, ker, val.trans ve⟩
  · obtain ⟨v, ve, vr⟩ := change_modulus ((dvd_mul_left J R).trans dvd) p
    obtain ⟨z, _, bits, ker, val⟩ := pin T W frame F S hs ((gainRank_le T W _).trans rank)
      simple x v hx (limit η ((min_le_right _ _).trans (min_le_right _ _)))
      ht (hw.trans vr.symm)
    exact ⟨z, bits, ker, val.trans ve⟩
  obtain ⟨v, ve, vr⟩ := change_modulus dr p
  obtain ⟨y, hy, bound, eq⟩ := del _ frame.joint F S hs x _ hx
    (limit δ ((min_le_right _ _).trans (min_le_left _ _))) (stacked_reading ht hw)
  obtain ⟨yt, yw⟩ := split_reading eq
  have cone : Cone T (F \ S) y := ⟨hy, fun i ↦ (bound i).1, yt⟩
  obtain ⟨z, _, bits, ker, val⟩ := ClassRounds.support (P := P) solve hl frame loss
    (closed T fit _) y v cone.on_collective bound yt (yw.trans vr.symm)
  exact ⟨z, bits, ker, val.trans ve⟩

end ClassStep

end GroupOptimization.GeneralDeltaIP.Gain
