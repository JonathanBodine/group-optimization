import GeneralDeltaIP.Paper7.Interpolation
import GeneralDeltaChallenges.Paper7Flatness

/-! # Moving along an attainable gain chord by whole lots -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Gain

variable {N h r a B S ℓ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {γ : Fin N → G}
  {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G} {l u : Fin N → ℤ}

private theorem move_part (ha : Fintype.card G ≤ a) (hB : 0 < B) (sp : Splits T W B)
    (hS : a * B * (a * B).factorial ≤ S) (hd : (a * B).factorial ∣ S)
    {x : Fin N → ℤ} {z : Fin r → ℤ} (hx : T *ᵥ x = 0) (hγ : label γ x = 0)
    (hW : W *ᵥ x = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    ∃ y, T *ᵥ y = 0 ∧ label γ y = 0 ∧ W *ᵥ y = ((ℓ * S : ℕ) : ℤ) • z ∧
      ∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i) := by
  let J := ℓ * S + S + 1
  have hJ : (0 : ℤ) < J := by unfold J; positivity
  by_cases hz : W *ᵥ x = 0
  · have he : z = 0 := (smul_eq_zero.mp (hW.symm.trans hz)).resolve_left hJ.ne'
    exact ⟨0, mulVec_zero T, label_zero γ, by rw [he, mulVec_zero, smul_zero],
      fun i => ⟨min_le_left .., le_max_left ..⟩⟩
  obtain ⟨p,q,k,s,w,hp,ht,hw,hs⟩ := blocks ha sp hx hγ hz
  have e := congrArg (fun x => q ⬝ᵥ x) (hW.symm.trans ht)
  simp only [dotProduct_smul, hp, smul_eq_mul, mul_one] at e
  have pos : 0 < ∑ i ∈ s, w i := Nat.pos_of_ne_zero (by
    intro h
    exact hz (by rw [ht, h, Nat.cast_zero, zero_smul]))
  have hq : 0 < q ⬝ᵥ z := by
    have h : 0 < (J : ℤ) * (q ⬝ᵥ z) := e.symm ▸ (show (0:ℤ) < (∑ i ∈ s, w i : ℕ) by
      exact_mod_cast pos)
    exact pos_of_mul_pos_right h hJ.le
  let d := (q ⬝ᵥ z).toNat
  have eq : (d : ℤ) = q ⬝ᵥ z := Int.toNat_of_nonneg hq.le
  have hd' : 0 < d := by omega
  have et : ∑ i ∈ s, w i = J * d := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul,eq]
    exact e.symm
  have hz' : z = (d : ℤ) • p := by
    apply smul_right_injective _ hJ.ne'
    change (J : ℤ) • z = (J : ℤ) • (d : ℤ) • p
    rw [← mul_smul, ← Nat.cast_mul, ← et, ← ht]
    exact hW.symm
  obtain ⟨o, ho⟩ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd ℓ) d
  rw [mul_comm (a * B).factorial] at ho
  have big : a * B * (a * B).factorial + o * (a * B).factorial ≤ ∑ i ∈ s, w i := by
    rw [← ho, et]
    have hle := hS.trans (Nat.le_mul_of_pos_right S hd')
    unfold J
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨D,hD,hDs⟩ := lots s w (Nat.mul_pos (Fintype.card_pos.trans_le ha) hB) hw o big
  obtain ⟨y,hy,hg,hwy,box⟩ := hs D hD
  exact ⟨y,hy,hg, by rw [hwy,hDs,← ho,Nat.cast_mul,mul_smul,← hz'],box⟩

theorem move (ha : Fintype.card G ≤ a) (hB : 0 < B) (sp : Splits T W B)
    (hS : S = Paper.S7.period r a B)
    {v w z : Fin r → ℤ} (hv : v ∈ attainable T W γ l u f g)
    (hw : w ∈ attainable T W γ l u f g) (hvw : w - v = ((ℓ * S + S + 1 : ℕ) : ℤ) • z) :
    v + ((ℓ * S : ℕ) : ℤ) • z ∈ attainable T W γ l u f g := by
  obtain ⟨x,hx,ht,hl,hv⟩ := hv
  obtain ⟨y,hy,ht',hl',hw⟩ := hw
  have hle : a * B * (a * B).factorial ≤ S := by
    rw [hS]
    exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 * (r + 1))
  have hd : (a * B).factorial ∣ S := by
    rw [hS]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  obtain ⟨d,hdT,hdg,hdW,box⟩ := move_part (ℓ := ℓ) (z := z) (x := y - x) (γ := γ) ha hB sp hle hd
    (by rw [mulVec_sub,ht',ht,sub_self]) (by rw [label_sub,hl',hl,sub_self])
    (by rw [mulVec_sub,hw,hv,hvw])
  refine ⟨x+d,?_,by rw [mulVec_add,ht,hdT,add_zero],by rw [label_add,hl,hdg,add_zero],?_⟩
  · refine ⟨fun i => ?_,fun i => ?_⟩ <;>
      have h := box i <;> have hx₁ : l i ≤ x i := hx.1 i <;> have hx₂ : x i ≤ u i := hx.2 i <;>
      have hy₁ : l i ≤ y i := hy.1 i <;> have hy₂ : y i ≤ u i := hy.2 i <;> simp only [Pi.sub_apply, Pi.add_apply] at h ⊢ <;> omega
  · rw [mulVec_add,hv,hdW]

omit [Fintype G] in
theorem closed_grid (solve : PricedAt T W γ S) (hlu : ∀ j, l j ≤ u j)
    {z : Fin r → ℤ} (hz : z ∈ grid t S)
    (hp : realGain z ∈ convexHull ℝ (realGain '' (attainable T W γ l u f g ∩ grid t S))) :
    z ∈ attainable T W γ l u f g := by
  obtain ⟨p,rfl⟩ := hz
  obtain ⟨ι, _, q, w, hq, _, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have rep (i : ι) : ∃ x : Fin N → ℤ, x ∈ Set.Icc l u ∧ T *ᵥ x = f ∧ label γ x = g ∧
      (∃ v : Fin r → ℤ, W *ᵥ x = t + (S : ℤ) • p + (S : ℤ) • v) ∧
      realGain (W *ᵥ x) = q i := by
    obtain ⟨a,⟨⟨x,hx,ht,hg,hu⟩,v,hv⟩,eq⟩ := hq ⟨i,rfl⟩
    exact ⟨x,hx,ht,hg,⟨v-p,by rw [hu,hv,smul_sub,add_assoc,add_sub_cancel]⟩,by rw [hu,eq]⟩
  choose x hx ht hg hu eq using rep
  have mean (j : Fin r) : ∑ i, w i * ((W *ᵥ x i) j : ℝ) = ((t + (S : ℤ) • p) j : ℝ) := by
    rw [← funext eq] at he
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realGain] using congrFun he j
  obtain ⟨y,hy,hty,hgy,hwy,_⟩ := solve l u f _ g 0 x w hlu
    (fun i => ⟨hx i,ht i,hg i,hu i⟩) (fun i => (hw i).le) hs mean
  exact ⟨y,hy,hty,hgy,hwy⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
