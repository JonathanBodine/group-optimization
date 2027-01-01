import GeneralDeltaIP.Paper7.Geometry
import GeneralDeltaIP.Paper7.Move

/-! # Lemma 7.3, elementary flatness and interior residue attainment -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix

private theorem displace {r ℓ S : ℕ} (hℓ : 0 < ℓ) (hS : 0 < S)
    {v w z : Fin r → ℤ} (he : w - v = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    let y := v + ((ℓ * S : ℕ) : ℤ) • z
    realGain w = realGain y + (((S : ℝ) + 1) / (ℓ * (S : ℝ))) • (realGain y - realGain v) := by
  rw [sub_eq_iff_eq_add.mp he]
  intro y
  funext i
  simp [realGain,y]
  field_simp
  ring

theorem residueAttainment : ResidueAttainment := by
  intro N h r a B G _ _ T W γ hr ha hB sp l u f t g ℓ hlu hℓ S J η A R K P C ne wide
  have hS : 0 < S :=
    Nat.mul_pos (by positivity : 0 < 2 * (r+1))
      (Nat.mul_pos (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB) (Nat.factorial_pos _))
  have hJ : 0 < J := by unfold J; positivity
  have fin : R.Finite := by
    have finbox : (Set.Icc l u).Finite :=
      (Set.Finite.pi (fun i => Set.finite_Icc (l i) (u i))).subset
        (fun _ h i _ => ⟨h.1 i,h.2 i⟩)
    refine Set.Finite.image _ ((finbox.image (fun x => W *ᵥ x)).subset ?_)
    rintro z ⟨⟨x,hx,_,_,he⟩,_⟩
    exact ⟨x,hx,he⟩
  have rat : RationalPoints R := by
    rintro _ ⟨p,_,rfl⟩ i
    exact ⟨(p i : ℚ), by simp [realGain]⟩
  have solve : PricedAt T W γ S := priced T W γ hr ha hB sp
  have close : ∀ z ∈ grid t S, realGain z ∈ P → z ∈ A :=
    fun _ h hp => closed_grid solve hlu h hp
  have cover : ∀ w ∈ K, ∃ y ∈ P, ∃ v ∈ C, w = y + v := by
    suffices sub : realGain '' A ⊆ {w | ∃ y ∈ P, ∃ v ∈ C, w = y + v} from
      fun _ h => convexHull_min sub (thick_convex η R) h
    rintro _ ⟨w, hw, rfl⟩
    let u₀ := w + (J : ℤ) • (t - w)
    obtain ⟨p,hp⟩ := hit fin ne rat hS hJ wide u₀
    let v := u₀ + ((S * J : ℕ) : ℤ) • p
    have hv : v ∈ grid t S := by
      refine ⟨((ℓ + 1 : ℕ) : ℤ) • (t - w) + (J : ℤ) • p, ?_⟩
      funext i
      simp [v,u₀,J]
      ring
    let z := w - t - (S : ℤ) • p
    have he : w - v = (J : ℤ) • z := by
      funext i
      simp [v,u₀,z]
      ring
    let y := v + ((ℓ * S : ℕ) : ℤ) • z
    have hy : y ∈ A := move (ℓ := ℓ) ha hB sp rfl (close v hv hp) hw he
    have hg : y ∈ grid t S := by
      obtain ⟨q,hq⟩ := hv
      refine ⟨q + (ℓ : ℤ) • z, ?_⟩
      unfold y
      rw [hq, add_assoc, smul_add, Nat.cast_mul, mul_comm (ℓ : ℤ), mul_smul]
    have hpy : realGain y ∈ P := subset_convexHull ℝ R ⟨y,⟨hy,hg⟩,rfl⟩
    exact ⟨_,hpy,_,⟨_,hpy,_,hp,rfl⟩,displace hℓ hS he⟩
  refine ⟨cover,fun z hz hi => close z hz ?_⟩
  exact cancel_cushion fin ne (by unfold η; positivity : 0 ≤ η)
    (fun v hv => cover _ (hi v hv))

theorem flatnessAndAttainment : FlatnessAndAttainment := ⟨elementaryFlat,residueAttainment⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
