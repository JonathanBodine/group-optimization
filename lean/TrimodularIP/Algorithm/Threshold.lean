import TrimodularIP.Algorithm.OuterSearch

/-!
# Testing a threshold at a trial parameter (Lemma 3.5)

The initial optimizer is taken without a threshold constraint. An empty
face request expresses this LP. The all-tight case is a direct label
optimization. With loose rows, use the two-level search.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits
open scoped Classical

variable {ι : Type} [Fintype ι] {n T : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w ℓ : Fin n → ℤ} {p t : ℤ} {b : X.Tight v → ℝ}

theorem direct_trial (h : X.Coordinates v B D w p) (hv : X.Feasible v)
    (hb : X.OptimalPrices v ℓ b) (hl : ¬Nonempty (X.Loose v)) (t : ℤ) (T : ℕ) :
    ∃ yes, X.TrialAnswer ℓ t T yes := by
  obtain ⟨H,ht⟩ := h.congruence
  obtain ⟨o,ho⟩ := (X.vertexLabel v D w H p).answer_exists h.identity b
  have he := all_tight (t := t) hv hb h ht hl ho
  by_cases hg : UnderGap D b ℓ t o
  · exact ⟨true,trial_yes (he.mp hg)⟩
  · exact ⟨false,trial_no (he.not.mp hg)⟩

theorem vertex_trial (hf : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (hv : X.Vertex v)
    (ho : ∀ x, X.Feasible x → realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v) (t : ℤ) (T : ℕ) :
    ∃ yes, X.TrialAnswer ℓ t T yes := by
  by_cases hg : (t:ℝ) ≤ realVec ℓ ⬝ᵥ v
  · by_cases hi : IntegralPoint v
    · obtain ⟨x,rfl⟩ := hi
      rw [← cast_dot_chart] at hg
      exact ⟨true,trial_yes ⟨x,hv.1,by exact_mod_cast hg⟩⟩
    obtain ⟨⟨f,hf'⟩,hc⟩ := coordinatesAtFractionalVertex X v hm hv hi
    obtain ⟨D,w,p,h⟩ := hc f hf'
    obtain ⟨b,hb⟩ := optimalPrices_exist hv.1 ho
    by_cases hl : Nonempty (X.Loose v)
    · obtain ⟨lp,q,_,hq⟩ := loose_search hf hm h hv.1 hl hb (t := t) (sub_nonneg.mpr hg) T
      exact ⟨_,hq⟩
    · exact direct_trial h hv.1 hb hl t T
  refine ⟨false,trial_no ?_⟩
  rintro ⟨x,hx⟩
  exact hg (hx.real.trans (ho _ hx.1))

/-- Lemma 3.5. The two implications hold for all trial values, including
values below 2, and arbitrary input lengths. The subroutine implementation
and binary cost analysis are separate. -/
theorem thresholdTest (hf : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (ℓ : Fin n → ℤ) (t : ℤ) (T : ℕ) :
    ∃ yes, X.TrialAnswer ℓ t T yes := by
  obtain ⟨o,ho⟩ := face_answer_exists hf ℓ (J := ∅) (b := 0) (by simp [Pattern])
  have face (x) (hx : X.Feasible x) : X.Face ∅ 0 x := ⟨hx,by simp⟩
  cases o with
  | none =>
    refine ⟨false,trial_no ?_⟩
    rintro ⟨x,hx⟩
    exact ho _ (face _ hx.1)
  | some v => exact vertex_trial hf hm ho.2.1 (fun x hx ↦ ho.2.2 _ (face x hx)) t T

end GroupOptimization.TrimodularIP.UnitBox
