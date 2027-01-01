import GeneralDeltaChallenges.Paper7ResidueWidth
import GeneralDeltaIP.Paper7.Batch
import GeneralDeltaIP.AllGains.Results

/-! # Proposition 7.5, transfer of width for every margin and rank

We use the existing marked-packing theorem at ranks at least two.
At rank one a single large word yields enough whole factorial lots.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

variable {N h r d Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {K : ℝ}

/-- TU rounding with the direction as objective attains at least the
directional value of each continuous gain. -/
private theorem round_gain (s : BoundedStack T W d) {u : Fin r → ℝ}
    (hu : u ∈ continuousGains T W) (c : Fin r → ℝ) :
    ∃ v ∈ sites T W univ 1, c ⬝ᵥ u ≤ c ⬝ᵥ v := by
  obtain ⟨x,box,ker,rfl⟩ := hu
  obtain ⟨y,bin,ht,le,_⟩ := tu_word s.tu s.full x (c ᵥ* realMatrix W) box ker
  have cast : realMatrix W *ᵥ realGain y = realGain (W *ᵥ y) :=
    funext fun j => ((Int.castRingHom ℝ).map_mulVec W y j).symm
  rw [← dotProduct_mulVec,← dotProduct_mulVec,cast] at le
  refine ⟨_, ⟨W *ᵥ y, ⟨y,fun i hi => False.elim (hi (mem_univ _)),bin,ht,?_⟩,?_⟩, le⟩ <;> simp

private theorem binary_width (s : BoundedStack T W d) (hw : Wide (continuousGains T W) K) :
    Wide (sites T W univ 1) K := by
  intro a ha
  obtain ⟨x,hx,y,hy,h⟩ := hw a ha
  obtain ⟨v,hv,h1⟩ := round_gain s hx (realGain a)
  obtain ⟨w,hw,h2⟩ := round_gain s hy (-realGain a)
  rw [neg_dotProduct,neg_dotProduct] at h2
  rw [dotProduct_sub] at h
  exact ⟨v,hv,w,hw,by rw [dotProduct_sub]; linarith⟩

private theorem scalar_lots {W : Matrix (Fin 1) (Fin N) ℤ} {B c : ℕ}
    (hB : 0 < B) (sp : Splits T W B) {x : Fin 1 → ℝ} (hx : x ∈ sites T W univ 1)
    (big : ((B * B.factorial + Q * c * B.factorial : ℕ) : ℝ) ≤ |x 0|) :
    ∃ y ∈ sites T W univ Q, |y 0| = ((Q * c * B.factorial : ℕ) : ℝ) := by
  obtain ⟨_,⟨u,_,bin,ht,hw⟩,rfl⟩ := hx
  rw [← hw] at big
  have hb := Nat.factorial_pos B
  have hn : W *ᵥ u ≠ 0 := by
    intro he
    simp only [he,realGain, Pi.zero_apply, Int.cast_zero, abs_zero] at big
    exact (not_le_of_gt (by positivity)) big
  obtain ⟨p,q,k,s,w,hp,htot,hbounds,hs⟩ := blocks (γ := (0 : Fin N → Unit))
    (show Fintype.card Unit ≤ 1 by simp) sp ht (Subsingleton.elim _ _) hn
  simp only [one_mul] at hbounds
  have eq : q 0 * p 0 = 1 := by simpa [dotProduct] using hp
  have unit := Int.isUnit_iff.mp (isUnit_of_dvd_one (show p 0 ∣ 1 from ⟨q 0, by rw [mul_comm,eq]⟩))
  have ab (m : ℕ) : |realGain ((m : ℤ) • p) 0| = (m : ℝ) := by
    rcases unit with e | e <;> simp [realGain,e]
  rw [htot,ab] at big
  obtain ⟨a,ha,he⟩ := lots s w hB hbounds (Q*c) (by exact_mod_cast big)
  obtain ⟨v,hv,_,hg,hbox⟩ := hs a ha
  rw [he] at hg
  refine ⟨_, ?_, ab (Q*c*B.factorial)⟩
  refine ⟨((c * B.factorial : ℕ) : ℤ) • p, ⟨v, fun i hi => False.elim (hi (mem_univ _)),
    ?_, hv, ?_⟩, ?_⟩
  · intro i
    have := bin i
    have h := hbox i
    omega
  · rw [hg,mul_assoc,Nat.cast_mul,mul_smul]
  · rw [mul_assoc,Nat.cast_mul,mul_smul]

private theorem scalar_width (d Q : ℕ) (hd : 0 < d) (hQ : 0 < Q) (_hK : 0 < K) :
    ∃ H : ℝ, 0 < H ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin 1) (Fin N) ℤ), BoundedStack T W d →
      Wide (sites T W univ 1) H → Wide (sites T W univ Q) K := by
  obtain ⟨B,hB,split⟩ := generalSplitting 1 d hd
  obtain ⟨c,hc⟩ := exists_nat_gt K
  let L := B * B.factorial + Q*c*B.factorial
  have hb := Nat.factorial_pos B
  refine ⟨2*(L : ℝ),by unfold L; positivity,?_⟩
  intro N h T W s hw
  obtain ⟨x,hx,y,hy,hxy⟩ := hw 1 one_ne_zero
  have sp := split T W le_rfl s.tu s.full s.pivot s.bound
  have h : ∃ v ∈ sites T W univ Q, |v 0| = ((Q*c*B.factorial : ℕ) : ℝ) := by
    simp [realGain,dotProduct] at hxy
    by_cases he : (L : ℝ) ≤ |x 0|
    · exact scalar_lots hB sp hx he
    · apply scalar_lots hB sp hy
      change (L : ℝ) ≤ |y 0|
      linarith [le_abs_self (x 0), neg_le_abs (y 0)]
  obtain ⟨v,hv,he⟩ := h
  have big : K ≤ |v 0| := by
    rw [he]
    refine hc.le.trans ?_
    exact_mod_cast ((Nat.le_mul_of_pos_left c hQ).trans (Nat.le_mul_of_pos_right (Q*c) hb))
  intro a ha
  have hn : a 0 ≠ 0 := fun h => ha (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have one : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |a 0| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  have h : K ≤ |realGain a ⬝ᵥ v| := by
    simp only [realGain,dotProduct,Fin.sum_univ_one,abs_mul]
    exact big.trans (le_mul_of_one_le_left (abs_nonneg _) one)
  rcases le_abs.mp h with h | h
  · exact ⟨v,hv,0,zero_site T W _ _,by rwa [sub_zero]⟩
  · exact ⟨0,zero_site T W _ _,v,hv,by rwa [zero_sub,dotProduct_neg]⟩

theorem widthTransfer : WidthTransfer := by
  intro r d Q hr hd hQ δ hδ _ K hK
  by_cases one : r = 1
  · subst r
    obtain ⟨H,hH,step⟩ := scalar_width d Q hd hQ hK
    refine ⟨H,hH,?_⟩
    intro N h T W s _ hw a ha
    obtain ⟨x,hx,y,hy,he⟩ := step T W s (binary_width s hw) a ha
    exact ⟨x,subset_convexHull ℝ _ hx,y,subset_convexHull ℝ _ hy,he⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / δ)
  let D := d+n
  have hD : 0 < D := by unfold D; omega
  have low : 1 / (2*(D.factorial : ℝ)) ≤ δ/2 := by
    have le : (n : ℝ) ≤ D.factorial := by
      exact_mod_cast (show n ≤ D by unfold D; omega).trans (Nat.self_le_factorial D)
    have big := (div_lt_iff₀ hδ).mp (hn.trans_le le)
    have := Nat.factorial_pos D
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨H,hH,step⟩ := residueWidth r D Q (by omega) hD hQ K hK
  refine ⟨H,hH,?_⟩
  rintro N h T W s ⟨y,ker,box⟩ hw a ha
  have st : BoundedStack T W D := ⟨s.tu,s.full,s.pivot,
    fun I => (s.bound I).trans (Nat.le_add_right ..)⟩
  have face : InFace T univ D ((1/2 : ℝ) • y) := by
    refine ⟨fun i hi => False.elim (hi (mem_univ _)),fun i _ => ?_,?_⟩
    · rw [Pi.smul_apply,smul_eq_mul]
      constructor <;> linarith [box i]
    · rw [mulVec_smul,ker,smul_zero]
  obtain ⟨x,hx,y,hy,he⟩ := step T W st ⟨_,face⟩ (binary_width s hw) a ha
  exact ⟨x,subset_convexHull ℝ _ hx,y,subset_convexHull ℝ _ hy,he⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
