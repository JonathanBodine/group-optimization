import TrimodularIP.Positive.Bound
import TrimodularIP.Negative.Applied

/-!
# Theorem 10.1 and completion of the mass argument

The remaining inputs are the integral decomposition theorem and the
local site clauses from §§5–6 recorded by SiteFacts and Anchors.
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

variable {R m : ℕ}

omit [Fintype κ] in
/-- Terms outside the positive cheap list have bounded total weight. -/
theorem discard (hm : MassData D F γ L z) (hp : Packing D z r w)
    (hd : 0 < δ) :
    ∃ B : Finset τ, (∀ i ∈ B, 0 < w i) ∧ (∀ i ∈ B, L (realVec (r i)) ≤ δ) ∧
      (∑ i, w i) ≤ (∑ i ∈ B, w i) + 2/δ := by
  let light := fun i ↦ 0 < w i ∧ L (realVec (r i)) ≤ δ
  let B := univ.filter light
  have he := hp.heavy_bound hm (fun i ↦ ¬light i) δ (by
    intro i hi hn
    by_contra! h
    exact hn ⟨hi,h.le⟩)
  have ht := (le_div_iff₀ hd).mpr he
  rw [← sum_filter] at ht
  refine ⟨B,fun _ hi ↦ (mem_filter.mp hi).2.1,fun _ hi ↦ (mem_filter.mp hi).2.2,?_⟩
  rw [← sum_filter_add_sum_filter_not univ light]
  exact add_le_add le_rfl ht

theorem positive (hI : IntegralDecompositions) (hH : HeightOne) (ha : Anchors) :
    PositiveGains := by
  obtain ⟨R,hR⟩ := hI
  obtain ⟨C,hC⟩ := hH
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨m,hf⟩ := ha.finite
  obtain ⟨b,δ,hb,hb',hd,hδ,hcost⟩ := parameters m
  refine ⟨cheapBound R M b m + 2/δ,?_⟩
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
    exact hh.bound ha hf hm (hR _ _ _ hm.rows) hh' hp hM hb hb' hd.le hδ hcost hcheap
  rw [not_nonempty_iff_eq_empty.mp hB,sum_empty]
  exact le_trans (show 0 ≤ M+1 by linarith) (le_max_left _ _)

end GroupOptimization.TrimodularIP.Positive

namespace GroupOptimization.TrimodularIP

open _root_.GroupOptimization.TrimodularIP.Positive Representatives

theorem positiveGains (hI : IntegralDecompositions) (hs : SiteFacts)
    (ha : Anchors) : PositiveGains :=
  positive hI (heightOne hI coloringSwitchMarks hs) ha

theorem mass_of_integral_sites (hI : IntegralDecompositions) (hs : SiteFacts)
    (ha : Anchors) : WeightOfChargedCircuits :=
  mass_of_integral_positive hI (positiveGains hI hs ha)

end GroupOptimization.TrimodularIP
