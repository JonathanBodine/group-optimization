import TrimodularIP.Positive.PairLimits

/-! # The shrinking cutoff in the setup of §10

The retained weight can exceed N − 2√N. Use the lower bound to pass
from divergence of the original packings to the sampling estimates.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Circuits Representatives Negative Finset Filter
open scoped Classical Topology

section
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}
  {r : τ → Fin n → ℤ} {w : τ → ℝ}

def retainedList (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (r : τ → Fin n → ℤ) (w : τ → ℝ) :=
  univ.filter fun i ↦ 0 < w i ∧ L (realVec (r i)) ≤ 1 / Real.sqrt (∑ k, w k)

omit [Fintype κ] in
theorem retained_mass (hm : MassData D F γ L z) (hp : Packing D z r w) :
    (∑ i, w i) - 2 * Real.sqrt (∑ i, w i) ≤ ∑ i ∈ retainedList L r w, w i := by
  let N := ∑ i, w i
  let light := fun i ↦ 0 < w i ∧ L (realVec (r i)) ≤ 1 / Real.sqrt N
  by_cases hn : 0 < N
  · have he := hp.heavy_bound hm (fun i ↦ ¬light i) (1 / Real.sqrt N)
      (fun i hi h ↦ le_of_not_ge fun e ↦ h ⟨hi,e⟩)
    rw [← sum_filter, ← mul_div_assoc, mul_one, div_le_iff₀ (Real.sqrt_pos.mpr hn)] at he
    apply sub_le_iff_le_add.mpr
    calc
      _ = (∑ i ∈ univ.filter light, w i) + ∑ i ∈ univ.filter (fun i ↦ ¬ light i), w i :=
        (sum_filter_add_sum_filter_not univ light w).symm
      _ ≤ _ := add_le_add le_rfl he
  exact (sub_nonpos.mpr ((le_of_not_gt hn).trans (by positivity))).trans
    (sum_nonneg fun i _ ↦ hp.nonneg i)

omit [Fintype κ] in
/-- Beyond weight four the retained list is nonempty, so it admits a site display. -/
theorem retained_family (hm : MassData D F γ L z) (hp : Packing D z r w)
    (hg : ∀ i, 0 < w i → gain F j (realVec (r i)) = 1)
    (hs : ∀ x, OnSupportFace D (displacement r w) x → 0 ≤ gain F j x)
    (hn : 4 < ∑ i, w i) :
    ∃ I f, Family D F γ j r (retainedList L r w) (used D r (retainedList L r w)) I f := by
  have hw (i) (hi : i ∈ retainedList L r w) := (mem_filter.mp hi).2.1
  refine family_exists hm.rows hp ?_ hw (fun i hi ↦ hg i (hw i hi)) hs
  have h := retained_mass hm hp
  by_contra hempty
  rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at h
  nlinarith [Real.sq_sqrt (show 0 ≤ ∑ i, w i by linarith),
    sq_nonneg (Real.sqrt (∑ i, w i) - 2)]

end

variable {α : Type} {l : Filter α}

theorem cutoff_limits {N : α → ℝ} (hw : Tendsto N l atTop) :
    Tendsto (fun t ↦ N t - 2 * Real.sqrt (N t)) l atTop ∧
    Tendsto (fun t ↦ 1 / Real.sqrt (N t)) l (𝓝 0) := by
  have hs : Tendsto (fun t ↦ Real.sqrt (N t)) l atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    filter_upwards [tendsto_atTop.mp hw (b^2)] with t ht
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (Real.sqrt_le_sqrt ht))
  refine ⟨tendsto_atTop.mpr fun b ↦ ?_, tendsto_const_nhds.div_atTop hs⟩
  filter_upwards [tendsto_atTop.mp hw (2*b+4), tendsto_atTop.mp hw 0] with t ht hn
  nlinarith [Real.sq_sqrt hn, sq_nonneg (Real.sqrt (N t) - 2)]

variable {ι τ : α → Type} [∀ t, Fintype (τ t)] {w : ∀ t, τ t → ℝ}
variable {κ : α → Type} [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)]
  {n : α → ℕ} {D : ∀ t, Matrix (ι t) (Fin (n t)) ℤ}
  {F : ∀ t, Matrix (κ t) (Fin (n t)) ℝ} {γ : ∀ t, Fin (n t) → ℤ}
  {j : ∀ t, κ t} {r : ∀ t, τ t → Fin (n t) → ℤ} {S : ∀ t, Set (ι t)}
  {L : ∀ t, (Fin (n t) → ℝ) →ₗ[ℝ] ℝ} {z : ∀ t, Fin (n t) → ℝ}
  {R : ℕ} {M : ℝ}

omit [∀ t, Fintype (κ t)] in
theorem retained_diverges (hm : ∀ t, MassData (D t) (F t) (γ t) (L t) (z t))
    (hp : ∀ t, Packing (D t) (z t) (r t) (w t))
    (hw : Tendsto (fun t ↦ ∑ i, w t i) l atTop) :
    Tendsto (fun t ↦ ∑ i ∈ retainedList (L t) (r t) (w t), w t i) l atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [tendsto_atTop.mp (cutoff_limits hw).1 b] with t ht
  exact ht.trans (retained_mass (hm t) (hp t))

variable {f : ∀ t, τ t → ι t} {I : ∀ t, Finset (ι t)}

/-- Steps 2 and 3 with a display for the filtered packing and divergence
assumed only for the original weight. -/
theorem Family.retained_price_limits
    (h : ∀ t, Family (D t) (F t) (γ t) (j t) (r t) (retainedList (L t) (r t) (w t)) (S t) (I t) (f t))
    (ha : Anchors) (hm : ∀ t, MassData (D t) (F t) (γ t) (L t) (z t))
    (hI : ∀ t, IntegralWeightBound (D t) (F t) (γ t) R)
    (hM : ∀ t, Controls (D t) (F t) (j t) (L t) (z t) M) (hn : 0 ≤ M)
    (hp : ∀ t, Packing (D t) (z t) (r t) (w t))
    (hw : Tendsto (fun t ↦ ∑ i, w t i) l atTop)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t ↦ pairFailure (w t) (retainedList (L t) (r t) (w t)) (f t) (I t) (fun p k ↦
      ∃ v, Fiber (D t) (F t) (S t) (I t) (pair p k) v ∧ L t v < η)) l (𝓝 0) ∧
    Tendsto (fun t ↦ tripleFailure (w t) (retainedList (L t) (r t) (w t)) (f t) (I t) (fun p k m ↦
      ∃ v, Fiber (D t) (F t) (S t) (I t) (midpointAt p k m) v ∧ L t v < η)) l (𝓝 0) := by
  refine Family.price_limits h ha hm hI hM hn hp (retained_diverges hm hp hw)
    (cutoff_limits hw).2 (Eventually.of_forall fun t ↦ ?_) hη
  exact ⟨by positivity, fun i hi ↦ (mem_filter.mp hi).2.2⟩

end GroupOptimization.TrimodularIP.Positive
