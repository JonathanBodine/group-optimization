import TrimodularIP.Positive.TailProbability
import TrimodularIP.Positive.Bound

/-! # Vanishing probabilities for ordered pairs and triples in §10

Every collision counts as a failure. All index types and weights may
vary with the sample space. Only the two tail bounds are fixed.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Finset Filter
open scoped Classical Topology

section

variable {ι τ : Type} [Fintype τ]

def pairFailure (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (I : Finset ι)
    (P : ι → ι → Prop) : ℝ :=
  ∑ p : I, ∑ j : I, if p ≠ j ∧ P p.val j.val then 0 else
    siteProb w B f I p * siteProb w B f I j

def tripleFailure (w : τ → ℝ) (B : Finset τ) (f : τ → ι) (I : Finset ι)
    (Q : ι → ι → ι → Prop) : ℝ :=
  ∑ p : I, ∑ j : I, ∑ k : I,
    if p ≠ j ∧ p ≠ k ∧ j ≠ k ∧ Q p.val j.val k.val then 0 else
      siteProb w B f I p * siteProb w B f I j * siteProb w B f I k

end

variable {α : Type} {l : Filter α} {ι τ : α → Type} [∀ t, Fintype (τ t)]
  {w : ∀ t, τ t → ℝ} {B : ∀ t, Finset (τ t)} {f : ∀ t, τ t → ι t}
  {I : ∀ t, Finset (ι t)} {a b : ℝ}
  {P : ∀ t, ι t → ι t → Prop} {Q : ∀ t, ι t → ι t → ι t → Prop}

theorem pair_limit
    (ht : ∀ᶠ t in l, Tails (w t) (B t) (f t) (I t) (P t) (Q t) a b)
    (hw : Tendsto (fun t ↦ mass (w t) (B t) (f t) (I t)) l atTop) :
    Tendsto (fun t ↦ pairFailure (w t) (B t) (f t) (I t) (P t)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := 1+a) hw) ?_ ?_
  · filter_upwards [ht, hw.eventually (eventually_gt_atTop 0)] with t h hm
    refine sum_nonneg fun p _ ↦ sum_nonneg fun j _ ↦ ?_
    split
    · exact le_rfl
    exact mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j)
  filter_upwards [ht, hw.eventually (eventually_gt_atTop 0)] with t h hm
  exact h.pair_probability hm

theorem triple_limit (hb : 0 ≤ b)
    (ht : ∀ᶠ t in l, Tails (w t) (B t) (f t) (I t) (P t) (Q t) a b)
    (hw : Tendsto (fun t ↦ mass (w t) (B t) (f t) (I t)) l atTop) :
    Tendsto (fun t ↦ tripleFailure (w t) (B t) (f t) (I t) (Q t)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := 3+a+b) hw) ?_ ?_
  · filter_upwards [ht, hw.eventually (eventually_gt_atTop 0)] with t h hm
    refine sum_nonneg fun p _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ ?_
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j)) (h.prob_nonneg hm k)
  filter_upwards [ht, hw.eventually (eventually_gt_atTop 0)] with t h hm
  exact h.triple_probability hm hb



section
variable {σ υ : Type} [Fintype υ] {u : υ → ℝ} {C : Finset υ} {g : υ → σ}
  {J : Finset σ} {U U' : σ → σ → Prop} {V V' : σ → σ → σ → Prop}

/-- Weakening the required properties can only decrease the failure probabilities. -/
theorem Tails.relax (h : Tails u C g J U V a b) (hm : 0 < mass u C g J)
    (hu : ∀ p j, U p j → U' p j) (hv : ∀ p j k, V p j k → V' p j k) :
    pairFailure u C g J U' ∈ Set.Icc 0 (pairFailure u C g J U) ∧
    tripleFailure u C g J V' ∈ Set.Icc 0 (tripleFailure u C g J V) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · refine sum_nonneg fun p _ ↦ sum_nonneg fun j _ ↦ ?_
    split
    · exact le_rfl
    exact mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j)
  · refine sum_le_sum fun p _ ↦ sum_le_sum fun j _ ↦ ?_
    have hn := mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j)
    split_ifs <;> grind
  · refine sum_nonneg fun p _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ ?_
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j)) (h.prob_nonneg hm k)
  · refine sum_le_sum fun p _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_
    have hn := mul_nonneg (mul_nonneg (h.prob_nonneg hm p) (h.prob_nonneg hm j))
      (h.prob_nonneg hm k)
    split_ifs <;> grind

end

variable {κ : α → Type} [∀ t, Fintype (ι t)] [∀ t, Fintype (κ t)]
  {n : α → ℕ} {D : ∀ t, Matrix (ι t) (Fin (n t)) ℤ}
  {F : ∀ t, Matrix (κ t) (Fin (n t)) ℝ} {γ : ∀ t, Fin (n t) → ℤ}
  {j : ∀ t, κ t} {r : ∀ t, τ t → Fin (n t) → ℤ} {S : ∀ t, Set (ι t)}
  {L : ∀ t, (Fin (n t) → ℝ) →ₗ[ℝ] ℝ} {z : ∀ t, Fin (n t) → ℝ}
  {R : ℕ} {M : ℝ} {δ : α → ℝ}

/-- Steps 2 and 3. For every positive threshold η the probability of a
collision or absence of a slab point of price strictly below η tends to
zero. This includes the case of an empty fiber. The loss threshold δ
on the listed packing terms tends to zero independently of η. -/
theorem Family.price_limits
    (h : ∀ t, Family (D t) (F t) (γ t) (j t) (r t) (B t) (S t) (I t) (f t))
    (ha : Anchors) (hm : ∀ t, MassData (D t) (F t) (γ t) (L t) (z t))
    (hI : ∀ t, IntegralWeightBound (D t) (F t) (γ t) R)
    (hM : ∀ t, Controls (D t) (F t) (j t) (L t) (z t) M) (hn : 0 ≤ M)
    (hp : ∀ t, Packing (D t) (z t) (r t) (w t))
    (hw : Tendsto (fun t ↦ ∑ i ∈ B t, w t i) l atTop)
    (hd : Tendsto δ l (𝓝 0))
    (hc : ∀ᶠ t in l, 0 ≤ δ t ∧ ∀ i ∈ B t, L t (Circuits.realVec (r t i)) ≤ δ t)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t ↦ pairFailure (w t) (B t) (f t) (I t) (fun p k ↦
      ∃ v, Fiber (D t) (F t) (S t) (I t) (pair p k) v ∧ L t v < η)) l (𝓝 0) ∧
    Tendsto (fun t ↦ tripleFailure (w t) (B t) (f t) (I t) (fun p k m ↦
      ∃ v, Fiber (D t) (F t) (S t) (I t) (midpointAt p k m) v ∧ L t v < η)) l (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hη (by norm_num : (0:ℝ) < 1/12))
  obtain ⟨he,hs⟩ := lt_min_iff.mp hb'
  choose ℓ hℓ hL using fun t ↦ loss_row (hm t).rows (hm t).price
  have hl (t) : Loss (D t) (L t) (ℓ t) := ⟨hℓ t,hL t⟩
  have hw' : Tendsto (fun t ↦ mass (w t) (B t) (f t) (I t)) l atTop := by
    exact hw.congr (fun t ↦ ((h t).mass_all (w t)).symm)
  let U := fun t ↦ PairPoint (D t) (F t) (S t) (I t) (ℓ t) (b/4)
  let V := fun t ↦ TriplePoint (D t) (F t) (S t) (I t) (ℓ t) b
  have ht : ∀ᶠ t in l, Tails (w t) (B t) (f t) (I t) (U t) (V t)
      (pairTail R b) (tripleTail M b) := by
    filter_upwards [hc,hw.eventually (eventually_gt_atTop (M+1)),
      hd.eventually (gt_mem_nhds (show 0 < b/48 by positivity))] with t cheap big small
    have ctx : Context (D t) (F t) (γ t) (j t) (S t) (I t) (L t) (ℓ t) (δ t) := by
      refine ⟨(h t).data,hl t,(hm t).excluded,
        (h t).expensive (hp t) (hm t).feasible (hM t) big,?_⟩
      intro i hi
      obtain ⟨k,hk,rfl⟩ := (h t).listed i hi
      exact ⟨_,(h t).unit k hk,cheap.2 k hk⟩
    exact (h t).tails ctx ha (hm t) (hI t) (hM t) (hp t) hb hs cheap.1
      (by change δ t < b/48 at small; linarith)
  have bounds := (ht.and (hw'.eventually (eventually_gt_atTop 0))).mono fun t h' ↦
    h'.1.relax h'.2
      (U' := fun p k ↦ ∃ v, Fiber (D t) (F t) (S t) (I t) (pair p k) v ∧ L t v < η)
      (V' := fun p k m ↦ ∃ v, Fiber (D t) (F t) (S t) (I t) (midpointAt p k m) v ∧ L t v < η)
      (by
        rintro p k ⟨v,_,hv,hb₁⟩
        exact ⟨v,hv,lt_of_le_of_lt ((hl t).price (P := supp (D t) v) Set.Subset.rfl hv.slab)
          (by linarith)⟩)
      (by
        rintro p k m ⟨v,hv,hb₁⟩
        exact ⟨v,hv,lt_of_le_of_lt ((hl t).price (P := supp (D t) v) Set.Subset.rfl hv.slab)
          (hb₁.trans_lt he)⟩)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (pair_limit ht hw')
      (bounds.mono fun _ h ↦ h.1.1) (bounds.mono fun _ h ↦ h.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (triple_limit (by unfold tripleTail; positivity) ht hw')
      (bounds.mono fun _ h ↦ h.2.1) (bounds.mono fun _ h ↦ h.2.2)⟩

end GroupOptimization.TrimodularIP.Positive


