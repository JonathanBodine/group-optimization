import TrimodularIP.Positive.OrderedSample
import TrimodularIP.Positive.TripleConflict
import TrimodularIP.Positive.Midpoint
import TrimodularIP.Geometry
import TrimodularIP.Caps.Integral

/-! # Theorem 10.1 via independent sampling

Use the union bound over ordered triples to obtain the witnesses
in Step 4. Replace each witness by a cheapest corner of its full fiber.
The integral doubled readings bound the price of the combined support.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Sites Representatives Marked Negative Finset
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}
  {r : τ → Fin n → ℤ} {w : τ → ℝ} {B : Finset τ} {f : τ → ι}
  {S : Set ι} {I : Finset ι} {δ b M : ℝ} {R m N : ℕ}

def sampleBound (R : ℕ) (M b : ℝ) (N : ℕ) : ℝ :=
  max (M + 1) ((N:ℝ)^3 * (3 + pairTail R b + tripleTail M b))

theorem Family.sampling_bound (h : Family D F γ j r B S I f)
    (ha : Anchors) (hf : FiniteAt m) (hmN : m < N) (hN : 3 ≤ N)
    (hm : MassData D F γ L z) (hI : IntegralWeightBound D F γ R)
    (hM : Controls D F j L z M) (hp : Packing D z r w)
    (hMn : 0 ≤ M) (hb : 0 < b) (hb' : b < 1/12) (hd : 0 ≤ δ) (hδ : 48 * δ ≤ b)
    (hcost : (N:ℝ)^3 * (2*b) + N*δ < 1/12)
    (hcheap : ∀ i ∈ B, L (realVec (r i)) ≤ δ) :
    ∑ i ∈ B, w i ≤ sampleBound R M b N := by
  by_contra! hg
  obtain ⟨hh,hs⟩ := max_lt_iff.mp hg
  obtain ⟨ℓ,hℓ,hℓ'⟩ := loss_row hm.rows hm.price
  have hc : Context D F γ j S I L ℓ δ := by
    refine ⟨h.data,⟨hℓ,hℓ'⟩,hm.excluded,h.expensive hp hm.feasible hM hh,?_⟩
    intro i hi
    obtain ⟨k,hk,rfl⟩ := h.listed _ hi
    exact ⟨_,h.unit k hk,hcheap k hk⟩
  have ht := h.tails hc ha hm hI hM hp hb hb' hd hδ
  have hw : 0 < mass w B f I := by rw [h.mass_all]; linarith
  obtain ⟨U,hu,hcU,hall⟩ := ht.ordered_sample hw (by unfold tripleTail; positivity) N hN
    (by rw [h.mass_all]; exact hs)
  apply hc.triple_conflict hf hu (by rwa [hcU]) (by rwa [hcU])
    (show 0 < 2*b by positivity) (by rwa [hcU])
  intro p hpu k hku l hlu hpk hpl hkl
  have ht' := hall p hpu k hku l hlu hpk hpl hkl
  obtain ⟨x,hx,_,hx',hfee,_⟩ :=
    ht'.cheapest_corner h.data hc.loss (hu hpu) (hu hku) (hu hlu) hpk hpl
  exact ⟨x,hx.1,hfee.trans (by linarith)⟩

/-- Theorem 10.1, with the ordered sampling proof of the last step. -/
theorem by_sampling : PositiveGains := by
  obtain ⟨R,hR⟩ := Caps.integral
  obtain ⟨C,hC⟩ := heightOne_of_integral Caps.integral
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have ha := anchors_of_finite Obstruction.finite
  obtain ⟨m,hf⟩ := ha.finite
  let N := m+2+1
  obtain ⟨β,ε,hβ,hβ',hε,he,hcost⟩ := parameters (m+2)
  let b := β/2
  let δ := ε/2
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hb' : b < 1/12 := by unfold b; linarith
  have hδ : 48 * δ ≤ b := by unfold b δ; linarith
  have hfee : (N:ℝ)^3 * (2*b) + N*δ < 1/12 := by
    unfold N b δ
    rw [Nat.cast_add,Nat.cast_one]
    linarith [mul_nonneg (sq_nonneg (((m+2:ℕ):ℝ)+1)) hβ.le,
      mul_nonneg (show 0 ≤ (((m+2:ℕ):ℝ)+1) by positivity) hε.le]
  refine ⟨sampleBound R M b N + 2/δ,?_⟩
  intro ι κ _ _ n D F γ L z hm j τ _ r w hp hg hs
  obtain ⟨B,hw,hcheap,ht⟩ := discard hm hp hd
  apply ht.trans
  apply add_le_add _ le_rfl
  by_cases hB : B.Nonempty
  · obtain ⟨I,f,hh⟩ := family_exists hm.rows hp hB hw (fun i hi ↦ hg i (hw i hi))
      (fun x hx ↦ by simpa using hs x hx)
    have hh' : Controls D F j L z M := by
      intro v S A J τ _ r w hv hp hr
      exact (hC hm hv hp hr).trans (le_max_left _ _)
    exact hh.sampling_bound ha hf (by omega) (by omega) hm (hR _ _ _ hm.rows) hh' hp hM
      hb hb' hd.le hδ hfee hcheap
  rw [not_nonempty_iff_eq_empty.mp hB,sum_empty]
  exact le_trans (show 0 ≤ M+1 by linarith) (le_max_left _ _)

end GroupOptimization.TrimodularIP.Positive
