import GeneralDeltaChallenges.CubeDegree
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Expansion on the Boolean cube by triangular substitution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V W K G : Type} [DecidableEq V] [DecidableEq W] [AddCommGroup K] [AddCommGroup G]
variable {d e : ℕ}

private def expand (f : Finset V → K) (S : Finset V) : K :=
  f S - ∑ T ∈ (S.powerset.erase S).attach, expand f T.1
termination_by S.card
decreasing_by
  obtain ⟨hne, hs⟩ := mem_erase.mp T.property
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, hne⟩)

private theorem triangular (f : Finset V → K) (S : Finset V) :
    evaluate (expand f) S = f S := by
  unfold evaluate
  rw [← add_sum_erase _ _ (mem_powerset_self S), expand, sum_attach, sub_add_cancel]

theorem localDegree : LocalDegree := by
  intro V K _ _ d R f hd hf
  refine ⟨fun T => if T ⊆ R then expand f T else 0, ?_, ?_⟩
  · intro T ht
    exact ite_eq_right fun h => (not_le.mpr ht) ((card_le_card h).trans hd)
  intro S
  have h : S.powerset.filter (· ⊆ R) = (S ∩ R).powerset := by
    ext T
    simp [subset_inter_iff]
  unfold evaluate
  rw [← sum_filter, h]
  exact (hf S (S ∩ R) fun v hv => by simp [hv]).trans (triangular f _).symm

omit [DecidableEq V] in
theorem Degree.congr {f g : Finset V → K} (hf : Degree d f)
    (h : ∀ S, f S = g S) : Degree d g := (funext h : f = g) ▸ hf

omit [DecidableEq V] in
theorem Degree.weaken {f : Finset V → K} (hf : Degree d f) (h : d ≤ e) : Degree e f := by
  obtain ⟨w, hw, r⟩ := hf
  exact ⟨w, fun T ht => hw T (h.trans_lt ht), r⟩

omit [DecidableEq V] in
theorem Degree.sum {ι : Type} {s : Finset ι} {f : ι → Finset V → K}
    (h : ∀ i ∈ s, Degree d (f i)) :
    Degree d (fun S => ∑ i ∈ s, f i S) := by
  unfold Degree at h
  choose! w hw he using h
  refine ⟨fun T => ∑ i ∈ s, w i T, fun T ht => sum_eq_zero fun i hi => hw i hi T ht, ?_⟩
  intro S
  unfold evaluate
  rw [sum_comm]
  exact sum_congr rfl fun i hi => he i hi S

theorem Degree.const (k : K) : Degree d (fun _ : Finset V => k) :=
  localDegree ∅ _ (by simp) fun _ _ _ => rfl

end GroupOptimization.GeneralDeltaIP.PolyHit
