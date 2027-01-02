import TrimodularIP.Positive.Tangent

/-!
# Divergence and domination in Corollary 10.2
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function Filter
open scoped Classical

variable {α : Type} {ι τ : α → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (τ k)]
  {V : ∀ k, Submodule ℝ (ι k → ℝ)} {O : ∀ k, Set (ι k)}
  {s ℓ : ∀ k, ι k → ℝ} {w : ∀ k, τ k → ℝ} {r : ∀ k, τ k → ι k → ℝ}
  {f : ∀ k, (ι k → ℝ) →ₗ[ℝ] ℝ} {C ε : ℝ} {L : Filter α}
  (hv : ∀ k, UnitSpace (V k)) (hs : ∀ k, Old (O k) (s k)) (hl : ∀ k, Old (O k) (ℓ k))
  (hC : 0 ≤ C) (hε : 0 < ε ∧ ε ≤ 1)
  (hw : ∀ k, 0 ≤ w k)
  (hr : ∀ k j, 0 < w k j → ∀ i ∈ O k, r k j i = 0 ∨ 1 ≤ r k j i)
  (hsr : ∀ k j, 0 < w k j → s k ⬝ᵥ r k j = 1)
  (hcost : ∀ k, ∑ j, w k j * (ℓ k ⬝ᵥ r k j) ≤ 2)
  (hlarge : Tendsto (fun k ↦ ∑ j, w k j) L atTop)

include hv hs hl hC hε hw hr hsr hcost hlarge

/-- Corollary 10.2 along any family, with varying row and leaf types.
Only the constants C and ε are shared. -/
theorem tangent_diverges
    (hf : ∀ k, LatticeForm (V k) (f k))
    (h : ∀ k x, x ∈ V k → 0 ≤ x →
      -(1-ε) * (s k ⬝ᵥ x) ≤ f k x + C * (ℓ k ⬝ᵥ x)) :
    ∃ S : ∀ k, Finset (ι k),
      (∀ k, (S k : Set (ι k)) ⊆ O k) ∧
      (∀ k y, y ∈ V k → 0 ≤ y → survives (S k) y → 0 ≤ f k y) ∧
      Tendsto (fun k ↦ ∑ j, if survives (S k) (r k j) then w k j else 0) L atTop := by
  choose S hsub hvalid hbound using fun k ↦ tangent
    (hv k) (hf k) (hs k) (hl k) hC hε.2 (h k) (hw k) (hr k) (hsr k) (hcost k)
  refine ⟨S,hsub,hvalid,tendsto_atTop.mpr fun b ↦ ?_⟩
  filter_upwards [tendsto_atTop.mp hlarge ((b + C * 2) / ε)] with k hk
  apply le_trans _ (hbound k)
  rw [div_le_iff₀ hε.1,mul_comm _ ε] at hk
  linarith

/-- The application to t − s as a form on the tight lattice. -/
theorem tangent_dominates {t : ∀ k, (ι k → ℝ) →ₗ[ℝ] ℝ}
    (hf : ∀ k, LatticeForm (V k) (t k - row (s k)))
    (h : ∀ k x, x ∈ V k → 0 ≤ x → ε * (s k ⬝ᵥ x) ≤ t k x + C * (ℓ k ⬝ᵥ x)) :
    ∃ S : ∀ k, Finset (ι k),
      (∀ k, (S k : Set (ι k)) ⊆ O k) ∧
      (∀ k y, y ∈ V k → 0 ≤ y → survives (S k) y → s k ⬝ᵥ y ≤ t k y) ∧
      Tendsto (fun k ↦ ∑ j, if survives (S k) (r k j) then w k j else 0) L atTop := by
  have h' (k) (x) (hx : x ∈ V k) (hp : 0 ≤ x) :
      -(1-ε) * (s k ⬝ᵥ x) ≤ (t k - row (s k)) x + C * (ℓ k ⬝ᵥ x) := by
    change _ ≤ (t k x - s k ⬝ᵥ x) + _
    linarith [h k x hx hp]
  obtain ⟨S,hs',hv',hd⟩ := tangent_diverges
    hv hs hl hC hε hw hr hsr hcost hlarge hf h'
  exact ⟨S,hs',fun k y hy hn hz ↦ sub_nonneg.mp (hv' k y hy hn hz),hd⟩

end GroupOptimization.TrimodularIP.Positive
