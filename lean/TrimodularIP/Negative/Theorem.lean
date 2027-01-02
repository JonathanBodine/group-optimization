import TrimodularIP.Negative.Extraction
import TrimodularIP.Sites.Clique

/-!
# Theorem 9.1 (thm:negative)

The only external mathematical inputs are the earlier obligations
used in §8. The extraction and the dyadic threshold are both uniform.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Matrix Sites Representatives Marked Finset Function Batching
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {z : Fin n → ℝ}
  {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} [Fintype ι]

theorem Packing.member [Fintype τ] {r : τ → Fin n → ℤ} {w : τ → ℝ}
    (hp : Packing D z r w) {i : τ} (hi : 0 < w i) :
    OnSupportFace D (displacement r w) (realVec (r i)) := by
  refine ⟨(hp.rays i hi).nonneg,fun j hj ↦ ?_⟩
  rw [positions_displacement,Finset.sum_apply] at hj
  have h (k) (_ : k ∈ (univ : Finset τ)) :
      0 ≤ (w k • (realMat D *ᵥ realVec (r k))) j := by
    rcases (show 0 ≤ w k from hp.nonneg k).eq_or_lt with hk|hk
    · simp [← hk]
    exact mul_nonneg hk.le ((hp.rays k hk).nonneg j)
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg h).mp hj i (mem_univ _))).resolve_left hi.ne'

namespace Negative

/-- Work inside the closed position support of the given packing. The
unused positions remain coordinates of the subspace, fixed at zero. -/
theorem extract_face (hcl : NoFourMarkClique) (hsw : ColoringSwitchMarks)
    (hM : MassData D F γ L z) (j : κ) {x : Fin n → ℝ}
    (hs : ∀ y, OnSupportFace D x y → 0 ≤ -2 * gain F j y) :
    ∃ H : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ y, H y = -gain F j y) ∧
      Extracts D (support (realMat D *ᵥ x))ᶜ L H 2 epsilon (1/120) := by
  let S := support (realMat D *ᵥ x)
  let V := inside (columns D) S
  obtain ⟨a,ha⟩ := gain_row hM.rows j
  have hn (y) : pay (-a) (realMat D *ᵥ y) = -gain F j y := by
    change realVec (-a) ⬝ᵥ _ = _
    rw [show realVec (-a) = -realVec a by ext; simp, neg_dotProduct,ha]
  let H := (pay (-a)).comp (realMat D).mulVecLin
  have hv : UnitSpace V := unit_inside (UnitSpace.of_columns hM.rows.tu) S
  have hprice : Price V (pay (-a)) := by
    intro w hw hp
    obtain ⟨⟨y,rfl⟩,hsub⟩ := mem_inside.mp hw
    have hface : OnSupportFace D x y :=
      ⟨hp,fun i hi ↦ by by_contra h; exact hsub h hi⟩
    change 0 ≤ pay (-a) (realMat D *ᵥ y)
    rw [hn]
    linarith [hs y hface]
  obtain ⟨b,hb,hbe⟩ := pay_nonneg_row hv hprice
  refine ⟨H,hn,extracts (S := S) hcl hsw hM.rows hM.price hb ?_ ?_ ?_⟩
  · intro y hy
    apply hbe
    refine mem_inside.mpr ⟨⟨y,rfl⟩,fun i hi ↦ ?_⟩
    by_contra hi'
    exact hi (hy i hi')
  · intro q hq
    have e := hbe _ hq.elementary.mem
    rw [pay_cast,pay_cast] at e
    rw [Int.cast_injective (α := ℝ) e,neg_dotProduct,abs_neg]
    exact signed_bound hM.rows j ha q (circuit_inside hq)
  · intro r hr _ he
    obtain ⟨t,ht⟩ := hM.rows.gain_eq r j
    have e : -gain F j (realVec r) = 1 := (hn _).symm.trans he
    rw [ht] at e
    have e' : -(γ ⬝ᵥ r + 3 * t) = 1 := by exact_mod_cast e
    have htarget : TargetResidue γ r := by unfold TargetResidue; omega
    exact hM.excluded _ (hM.rows.target_in_box hr htarget) htarget

end Negative

theorem negativeGains_of_clique (hI : IntegralDecompositions) (hcl : NoFourMarkClique)
    (hsw : ColoringSwitchMarks) : NegativeGains := by
  obtain ⟨R,hR⟩ := hI
  obtain ⟨B,hB⟩ := dyadicBatchedRounding R (by norm_num : (0 : ℝ) < 1/120)
    (show 0 < Negative.epsilon by unfold Negative.epsilon; positivity)
  refine ⟨B,?_⟩
  intro ι κ _ _ n D F γ L z hM j τ _ r w hp hg hs
  obtain ⟨H,he,hex⟩ := Negative.extract_face hcl hsw hM j hs
  apply hB D F γ L z hM (hR _ _ _ hM.rows) j _ H 2 (Or.inr ⟨rfl,he⟩) hex r w hp
  intro i hi
  refine ⟨fun k hk ↦ (hp.member hi).2 k (not_ne_iff.mp hk),?_⟩
  rw [he,hg i hi]
  norm_num

/-- Theorem 9.1, discharging the four-mark hypothesis by Lemma 5.4. -/
theorem negativeGains (hI : IntegralDecompositions)
    (hsw : ColoringSwitchMarks) : NegativeGains :=
  negativeGains_of_clique hI (fun hv hi hA he ↦ Clique.noFourMarkClique hv hi hA he) hsw

end GroupOptimization.TrimodularIP
