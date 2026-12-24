import TrimodularIP.Positive.Delete

/-!
# Bounding the remaining old rays after the one-anchor deletion
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ} {B C : Finset τ} {f : τ → ι}

variable {P : Set ι} {u : ι ⊕ κ → ℤ} {ℓ : ι → ℝ} {δ b M : ℝ} {d : ℤ} {p k l : ι}

variable {R : ℕ}

theorem Listed.bound (hr : Listed D F j P r w) (hp : Packing D z r w)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hgood : ∀ q, PositionRay D q → On D P (realVec q) →
      0 ≤ gain F j (realVec q) ∧ gain F j (realVec q) ≤ 3/2) :
    ∑ i, w i ≤ Batching.formBound R := by
  have ho : On D P (displacement r w) := by
    intro i hi
    by_contra hn
    apply hi
    rw [positions_displacement,Finset.sum_apply]
    apply sum_eq_zero
    intro a _
    rcases (show 0 ≤ w a from hp.nonneg a).eq_or_lt with he|he
    · simp [← he]
    simp [(hr a he).1.off hn]
  have he : H F j (displacement r w) = ∑ i, w i := by
    rw [price_displacement]
    apply sum_congr rfl
    intro i _
    rcases (show 0 ≤ w i from hp.nonneg i).eq_or_lt with he|he
    · simp [← he]
    · rw [H_eval,(hr i he).2,mul_one]
  have hz : ∀ i, |(stacked D F *ᵥ z) i| ≤ 2 :=
    fun i ↦ (hm.feasible.stacked_le i).trans (by norm_num)
  rw [← he]
  apply realPackingBound hm.rows.rounding hm.rows.tu hI hm.price hm.excluded hz hm.loss
    hp.in_cone hp.below (by norm_num : (0:ℝ) ≤ 2)
  · intro q hq hf
    have h' := hgood q hq (fun i hi ↦ ho (fun e ↦ hi (hf.2 i e)))
    rw [H_eval]
    refine ⟨fun _ ↦ by linarith,?_⟩
    intro hnc
    obtain ⟨t,ht⟩ := hm.rows.gain_eq q j
    have h₁ : 0 ≤ γ ⬝ᵥ q + 3 * t := by exact_mod_cast (h'.1.trans_eq ht)
    have h₂ : γ ⬝ᵥ q + 3 * t < 2 := by
      exact_mod_cast (show ((γ ⬝ᵥ q + 3 * t:ℤ):ℝ) < 2 by linarith)
    unfold Charged at hnc
    rw [ht,show γ ⬝ᵥ q + 3 * t = 0 by omega,Int.cast_zero]
  refine ⟨Pi.single (.inr j) 3,?_,fun x _ ↦ by rw [single_dotProduct];rfl⟩
  rw [Finset.sum_eq_single (.inr j)]
  · norm_num
  · intro i _ hi; simp [hi]
  simp


omit [Fintype κ] in
theorem old_tangent (hm : MassRows D F γ) (hq : PositionRay D q) :
    0 ≤ T D F v (realVec q + (-3:ℝ) • v) := by
  have ht : InQ3 D F ((1/3:ℝ) • realVec q) := slab.mpr fun i ↦
    ⟨(third_read hm hq i).1,(third_read hm hq i).2.le⟩
  rw [show realVec q + (-3:ℝ) • v = (3:ℝ) • ((1/3:ℝ) • realVec q - v) by module,map_smul]
  exact smul_nonneg (by norm_num) (T_slab ht)

theorem Trial.pair_bound (h : Trial D F γ j v 2 S I {p} J)
    (hc : Context D F γ j S I L ℓ δ) (ha : Anchors)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hv : (realMat D *ᵥ v) p = 1/2) (hg : gain F j v = 1/2)
    (hf : fee ℓ (supp D v) ≤ 2 * δ)
    (hd : 0 ≤ δ) (hb : 0 < b) (hb' : b < 1/12) (hδ : 12 * δ ≤ b)
    (hbad : ∀ k ∈ J, ¬ PairPoint D F S I ℓ b p k)
    (hp : Packing D z r w)
    (hr : Listed D F j (region S I {p} J \ (({p}:Finset ι) : Set ι)) r w) :
    ∑ i, w i ≤ 6 * (Batching.formBound R + 12/b) := by
  obtain ⟨g,hg'⟩ := h.chart.form j
  let t := (-2/3:ℝ) • g
  have he (x) : t (T D F v x) = -2/3 * gain F j x := by
    simp [t,hg']
  have ht : LatticeForm (T D F v).range t := by
    rintro q ⟨y,hy⟩
    obtain ⟨a,ha'⟩ := h.chart.steps y ⟨q,hy.symm⟩ (.inr j)
    norm_num at ha'
    change 2 * (F *ᵥ y) j = (a:ℝ) at ha'
    exact ⟨-a,by rw [← hy,he,Int.cast_neg,gain];linarith⟩
  obtain ⟨P,hP,hvP,hgood,w',hp',hr',hsz⟩ := h.reduce hm hc.loss hp hr ht
    (show 0 ≤ 6/b by positivity) (show (1:ℝ)/6 ≤ 1 by norm_num) (by
      intro y u hu
      rw [he]
      linarith [h.pair_slope hc ha hv hg hf hd hb hb' hδ hbad hu])
  have hwb : ∑ i, w' i ≤ Batching.formBound R := by
    apply hr'.bound hp' hm hI
    intro q hq hq'
    have hqP := hq'.mono Set.sdiff_subset
    have hge := hgood _ (hqP.add_smul hvP (-3)) (old_tangent hm.rows hq)
    rw [he,gain_step] at hge
    constructor
    · rw [h.data.eq _ (hqP.mono (fun _ hi ↦ (hP hi).1))]
      exact sum_nonneg fun i _ ↦ hq.nonneg i
    · linarith
  rw [show (12:ℝ)/b = 6/b * 2 by ring]
  linarith

end GroupOptimization.TrimodularIP.Positive
