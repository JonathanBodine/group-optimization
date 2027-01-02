import TrimodularIP.Representatives.RankSwitch

/-!
# Lemma 4.5 applied to the exchange forms in Lemma 4.3
-/

namespace GroupOptimization.TrimodularIP.Representatives

open Circuits Sites Function

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q t : ι → ℤ}
  {c : ι → Fin p} {a b d : Fin p} {L : ι → ι} {i j : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {S B : Set ι}

theorem exchangeSignRatio (s : ColoringSetup V I p r) (hc : Valid V I c)
    (hab : a ≠ b) (hl : Labels V I c a b L) (hf : ExchangeForms V I c a b L F)
    (hg : ColorForms V I r c G) (hd : p = 3 → d ≠ a ∧ d ≠ b)
    (hr : ∀ z, realVec z ∈ inside (project V I) S → r ⬝ᵥ z = 0) :
    let U := inside (project V I) S
    CircuitConnected U →
    (∃ v, realVec v ∈ U ∧ ¬ (p : ℤ) ∣ G d ⬝ᵥ v) →
    Balanced U p (G d) B → Circuit U q → Circuit U t →
    support q ⊆ B → support t ⊆ B →
    F i ⬝ᵥ q ≠ 0 → F j ⬝ᵥ q ≠ 0 → F i ⬝ᵥ t ≠ 0 → F j ⬝ᵥ t ≠ 0 →
    (F i ⬝ᵥ q) * (F j ⬝ᵥ q) = (F i ⬝ᵥ t) * (F j ⬝ᵥ t) := by
  intro U conn
  exact unambiguousSignRatio (unit_inside (unit_project s.unit _) _) conn
    (hl.control s hc hab hf hg hd hr)

end GroupOptimization.TrimodularIP.Representatives
