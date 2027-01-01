import GeneralDeltaIP.Paper7.Bounds
import GeneralDeltaIP.Paper7.Choices
import GeneralDeltaIP.Paper7.Height
import GeneralDeltaIP.Paper7.Scale
import GeneralDeltaIP.FlexLift.Results
import GeneralDeltaIP.Spectral.Basic

/-! # Lemma 7.8, selection of a TU section on signed potential copies -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Terrain Matrix Finset
open scoped Classical
open private regularSupport from GeneralDeltaIP.FlexLift.Results

namespace Sheet

variable {N h k n r c d q : ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ} {e : Fin n → Fin N}

private theorem selected (hd : 0 < d) (hc : 0 < c)
    {J : Finset (Fin n)} (D : Atlas n) (ok : D.Valid) (rep : D.Presents U J)
    (pack : D.G.Pack univ q) (height : D.Bounded J (2*c+2))
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    {η : ℝ} (x : Fin N → ℝ) (p : Fin r → ℤ) (pos : 0 < η)
    (small : η ≤ 1 / (sectionFactor r d c q : ℝ)) (old : On J (x ∘ e))
    (lev : Leveled T W p η x) :
    ∃ y, Leveled T W p (sectionFactor r d c q * η) y ∧ Within y x ∧ Roundable U (y ∘ e) := by
  let H := 2*c+2
  let H₀ := sectionHeight c
  let R := sectionRadius d c
  let a := (8*q+1)*(2*R+3)
  let t := sectionTrials r d c q
  let P := 64*H₀*t
  let b := 1 + 64*d*H₀*t
  let δ := 1 / (4*(d : ℝ))
  have ht : 0 < t := by unfold t sectionTrials; omega
  have ha : 0 < a := by unfold a; positivity
  have gap : H+1 ≤ H₀ := by unfold H H₀ sectionHeight; omega
  have hH : 0 < H₀ := by omega
  have hb : 0 < b := by unfold b; omega
  have big : d*P < b := by
    unfold P b
    rw [show d*(64*H₀*t) = 64*d*H₀*t by ring]
    omega
  have pin : 32*t*(2*H) ≤ P := by
    unfold P
    rw [show 32*t*(2*H) = 64*H*t by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hδ : 0 < δ := by unfold δ; positivity
  have lo : δ ≤ 1/2 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    exact one_div_le_one_div_of_le (by norm_num) (show (2:ℝ) ≤ 4*d by linarith)
  have matchMargin : 2*δ ≤ (1/(d : ℝ))/2 := by
    unfold δ
    field_simp
    norm_num
  have enough : (r : ℝ)*(1+(a : ℝ)*room H) < (t : ℝ)*δ := by
    have eq : t = 1+8*d*H₀*r*a := by
      unfold t sectionTrials a R H₀
      ring
    rw [eq]
    exact trial_bound hd ha gap
  have scheme : Scheme U t a P δ (room H) q J :=
    choices ht hδ (radius_bound (show H ≤ sectionHeight c by change H ≤ H₀; omega))
      le_rfl pin D ok rep height pack
  obtain ⟨m,hm,scale,budget⟩ := multiple (q := q) hH hb pos small
  have cost : room H ≤ sectionFactor r d c q * η * ((m : ℝ)/2) :=
    (le_trans (by linarith : room H ≤ room H + 1) (room_bound gap)).trans budget
  let L := m*b^q
  let F := univ.filter fun v ↦ x v ≠ 0
  let z := (L : ℝ) • x
  have onF : On F z := by
    intro v hv
    have zero : x v = 0 := by simpa [F] using hv
    simp [z,zero]
  obtain ⟨box,ker,gain⟩ := lev
  have unit : Load z 1 := by
    intro i
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (box i).1,
      (mul_le_mul_of_nonneg_left (box i).2 (Nat.cast_nonneg _)).trans scale⟩
  have eq : realMatrix T *ᵥ z = 0 := by simp [z,mulVec_smul,ker]
  have val : realMatrix W *ᵥ z = (L : ℝ) • realGain p := by simp [z,mulVec_smul,gain]
  obtain ⟨v,onV,load,vt,vw,margin⟩ := move hd bound F ∅ z p onF unit eq val (by simp; positivity)
  have inside : Within v x := by
    intro i hi
    apply onV
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 hi
  have supp : On J (v ∘ e) := fun i hi ↦ inside _ (old i hi)
  obtain ⟨y,final,within,regular⟩ := solve hd big hm (by positivity) cost
    (by unfold room; simp) hδ lo matchMargin enough comp bound p scheme supp load vt vw margin
  exact ⟨y,final,fun i hi ↦ within i (inside i hi),regular⟩

theorem selection (hd : 0 < d) (hc : 0 < c)
    {J : Finset (Fin n)} (D : Atlas n) (ok : D.Valid) (rep : D.Presents U J)
    (pack : D.G.Pack univ q) (height : D.Bounded J (2*c+2))
    (comp : Component T U e) (bound : MaxMinors (fromRows T W) d)
    {η : ℝ} (x : Fin N → ℝ) (p : Fin r → ℤ) (pos : 0 ≤ η)
    (small : η ≤ 1 / (sectionFactor r d c q : ℝ)) (old : On J (x ∘ e))
    (lev : Leveled T W p η x) :
    ∃ y, Within y x ∧ Leveled T W p (sectionFactor r d c q * η) y ∧
      HasTUBasis (Binary.dual (Cap.rowSpace (restrictCols
        (positions e (univ.filter (fun j => y j ≠ 0))) U))) := by
  have ex : ∃ y, Leveled T W p (sectionFactor r d c q * η) y ∧ Within y x ∧
      Roundable U (y ∘ e) := by
    rcases pos.eq_or_lt with zero | strict
    · subst η
      refine ⟨x,by simpa using lev,fun _ eq ↦ eq,?_⟩
      intro z inside _
      have hz : z = 0 := funext fun i ↦ inside i (le_antisymm (lev.1 _).2 (lev.1 _).1)
      exact ⟨0,mulVec_zero _,by simp [hz]⟩
    exact selected hd hc D ok rep pack height comp bound x p strict small old lev
  obtain ⟨y,final,within,regular⟩ := ex
  refine ⟨y,within,final,hasTUBasis_of_rho_eq_one ?_⟩
  rw [Cap.rho_dual]
  apply le_antisymm _ (Cap.rho_pos _)
  exact regularSupport regular _ (fun i hi ↦ (mem_filter.mp (mem_filter.mp hi).2).2)

end Sheet

theorem sectionSelection : SectionSelection := by
  intro r d c q hd hc m n N h k A ha T ht π τ unit V J one lim σ signs U B W e
    comp bound η x p pos small old lev
  obtain ⟨D,ok,rep,pack,height⟩ :=
    Sheet.bounded signs (Sheet.copied_view ha ht (π := π) unit) one lim
  exact Sheet.selection hd hc D ok rep pack height comp bound x p pos small old lev

end GroupOptimization.GeneralDeltaIP.Paper.S7
