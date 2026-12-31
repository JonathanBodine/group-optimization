import GeneralDeltaChallenges.PinnedSets
import GeneralDeltaIP.StableBranch.Results
import GeneralDeltaIP.StableValue.Basic

/-! # Lifting the optimum of a residual graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A P T S : Finset V} {w : V → ℤ}

theorem pinned.compare [DecidableEq V] (h : pinned G A w P T S)
    {Y : Finset V} (sub : Y ⊆ A) (ind : Independent G Y) (pattern : Y ∩ P = T) :
    (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i := by
  have eq : (fun a b : V ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  apply h.2.2 Y sub ind
  rw [eq]
  exact pattern

theorem remainder_inside (G : Graph V) (A P T : Finset V) : remainder G A P T ⊆ A :=
  filter_subset _ _

def fillPins (G : Graph V) (T S : Finset V) := if Independent G T then T ∪ S else ∅

theorem fillPins_spec (inside : P ⊆ A) (sub : T ⊆ P)
    (best : Optimum G (remainder G A P T) w S) :
    pinned G A w P T (fillPins G T S) ∧ (Independent G T → fillPins G T S ∩ P = T) := by
  obtain ⟨ss,ind,val⟩ := best
  unfold fillPins
  by_cases ok : Independent G T
  · rw [ite_eq_left ok]
    have facts := branchFacts inside sub ok
    obtain ⟨valid,free,sep⟩ := facts.extend S ss ind
    refine ⟨⟨valid,free,?_⟩,?_⟩
    · intro Y hy stable pattern
      obtain ⟨small,clear⟩ := facts.restrict Y hy stable pattern
      have le := le_alpha (w := w) small clear
      have part : T ⊆ Y := pattern ▸ inter_subset_left
      rw [sum_sdiff_eq_sub part, ← val] at le
      rw [sum_union sep]
      omega
    intro _
    ext i
    rw [mem_inter,mem_union]
    constructor
    · rintro ⟨hi | hi,hp⟩
      · exact hi
      exact ((mem_sdiff.mp (facts.sub (ss hi))).2 hp).elim
    exact fun hi ↦ ⟨.inl hi,sub hi⟩
  rw [ite_eq_right ok]
  refine ⟨⟨empty_subset _,fun _ h ↦ (notMem_empty _ h).elim,?_⟩,fun h ↦ (ok h).elim⟩
  intro Y _ stable pattern
  have part : T ⊆ Y := pattern ▸ inter_subset_left
  exact (ok (fun _ hi _ hj ↦ stable (part hi) (part hj))).elim

end GroupOptimization.GeneralDeltaIP.Stable
