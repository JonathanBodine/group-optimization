import GeneralDeltaIP.CubeDegree.Expansion
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Basic

/-! # Substituting constants and signed, repeated membership bits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset
open scoped Classical

variable {V W K G : Type} [DecidableEq V] [DecidableEq W] [AddCommGroup K] [AddCommGroup G]
variable {d e : ℕ}

theorem evaluate_eq [Fintype V] (w : Finset V → K) (X : Finset V) :
    evaluate w X = ∑ T : Finset V, if T ⊆ X then w T else 0 := by
  have h : univ.filter (· ⊆ X) = X.powerset := by ext; simp
  rw [← sum_filter, h, evaluate]

theorem evaluate_short [Fintype V] {w : Finset V → K} (hw : OrderBound d w) (X : Finset V) :
    evaluate w X = ∑ T : Finset V with T.card ≤ d, if T ⊆ X then w T else 0 := by
  rw [evaluate_eq, sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card ≤ d
  · simp [h]
  simp [h, hw T (lt_of_not_ge h)]

theorem substitution : Substitution := by
  intro V W K _ _ _ _ d f u hf hu
  obtain ⟨w, hw, he⟩ := hf
  choose R hr hr' using hu
  let a (T : Finset V) (X : Finset W) : K := if T ⊆ u X then w T else 0
  refine (Degree.sum (f := a) (s := univ.filter (fun T => T.card ≤ d)) ?_).congr ?_
  · intro T hT
    apply localDegree (T.biUnion R)
    · exact card_biUnion_le.trans ((sum_le_sum fun i hi => hr i).trans
        (by simpa using (mem_filter.mp hT).2))
    intro X Y h
    have ee : T ⊆ u X ↔ T ⊆ u Y := by
      have h' (v) (hv : v ∈ T) := hr' v X Y fun i hi => h i (mem_biUnion.mpr ⟨v, hv, hi⟩)
      exact ⟨fun hh v hv => (h' v hv).mp (hh hv), fun hh v hv => (h' v hv).mpr (hh hv)⟩
    simp only [a, ee]
  · intro X
    rw [he, evaluate_short hw]

omit [DecidableEq V] in
theorem Degree.add {f g : Finset V → K} (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun S => f S + g S) := by
  obtain ⟨a, ha, r⟩ := hf
  obtain ⟨b, hb, s⟩ := hg
  refine ⟨fun T => a T + b T, fun T h => by simp [ha T h, hb T h], ?_⟩
  intro S
  simp [r, s, evaluate, sum_add_distrib]

omit [DecidableEq V] in
theorem Degree.neg {f : Finset V → K} (hf : Degree d f) :
    Degree d (fun S => -f S) := by
  obtain ⟨a, ha, r⟩ := hf
  exact ⟨fun T => -a T, fun T h => by simp [ha T h],
    fun S => by simp [r, evaluate, sum_neg_distrib]⟩

omit [DecidableEq V] in
theorem Degree.pair {f : Finset V → K} {g : Finset V → G}
    (hf : Degree d f) (hg : Degree d g) : Degree d (fun S => (f S, g S)) := by
  obtain ⟨a, ha, r⟩ := hf
  obtain ⟨b, hb, s⟩ := hg
  refine ⟨fun T => (a T, b T), fun T h => by simp [ha T h, hb T h], ?_⟩
  intro S
  simp only [r, s, evaluate]
  induction S.powerset using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => simp [hi, ← ih, Prod.mk_add_mk]

omit [DecidableEq V] in
theorem Degree.pi {ι : Type} {f : ι → Finset V → K} (hf : ∀ i, Degree d (f i)) :
    Degree d (fun S i => f i S) := by
  unfold Degree at hf
  choose w hw he using hf
  refine ⟨fun T i => w i T, fun T ht => funext fun i => hw i T ht, ?_⟩
  intro S
  ext i
  simp only [he, evaluate]
  induction S.powerset using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih => simp [hj, ih]

end GroupOptimization.GeneralDeltaIP.PolyHit
