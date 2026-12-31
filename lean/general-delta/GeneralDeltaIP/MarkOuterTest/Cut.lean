import GeneralDeltaChallenges.MarkOuter
import GeneralDeltaIP.MarkLarge.Results

/-! # The exterior edge shore reached from the doors -/

namespace GroupOptimization.GeneralDeltaIP.Mark.OuterCut

open Finset Mass
open scoped Classical

variable {ι V C : Type} {G : Ends ι V} {D Y : Set ι} {X R : Set V}

/-- At a reached edge, an endpoint on the old boundary would also
belong to the sample boundary. -/
theorem closed (sub : Y ⊆ D) (step : ∀ u ∈ R \ ∅, ∀ v,
    Near G Dᶜ u v → v ∉ border G Y ∪ X → v ∈ R) :
    Mass.Closed G D (border G D ∪ X) R := by
  intro u hu v hv adj
  apply step u ⟨hu,by simp⟩ v adj
  rintro (⟨⟨i,hi,hit⟩,_⟩|x)
  · obtain ⟨j,hj,h⟩ := adj
    exact hv (.inl ⟨⟨i,sub hi,hit⟩,j,hj,h.elim (fun z ↦ .inr z.2) (fun z ↦ .inl z.1)⟩)
  exact hv (.inr x)

theorem boundary (start : doors G Y D \ X ⊆ R)
    (step : ∀ u ∈ R \ ∅, ∀ v, Near G Dᶜ u v → v ∉ border G Y ∪ X → v ∈ R) :
    border G (D ∪ edges G D R) ⊆ border G Y ∪ X := by
  rintro v ⟨⟨i,hi,hit⟩,j,hj,other⟩
  by_contra hv
  have off : j ∉ D := fun h ↦ hj (.inl h)
  have reach : v ∈ R := by
    rcases hi with a|b
    · exact start ⟨⟨⟨⟨i,a,hit⟩,j,off,other⟩,fun h ↦ hv (.inl h)⟩,fun h ↦ hv (.inr h)⟩
    exact propagate (G := G) (D := D) (K := R) (Z := border G Y ∪ X)
      (fun u hu w hw adj ↦ step u ⟨hu,by simp⟩ w adj hw) hv b hit
  exact hj (.inr ⟨off,v,reach,other⟩)

variable [Fintype C] {e : C → Fin 3 → ι} {p : C → V}

theorem few {m : ℕ} {l : Fin m → V} {K : Set V}
    (anc : Anchors G e p) (clean : Clean e univ D) (line : Spine G e p D l)
    (closed : Mass.Closed G D (border G D ∪ X) R) (stop : Disjoint R (Set.range l))
    (safe : Disjoint K (border G D ∪ X)) (joined : Joined G Dᶜ K) (big : Big e p D K) :
    minority e (D ∪ edges G D R) := by
  obtain ⟨j,hj⟩ := line.hits K (safe.mono_right Set.subset_union_left) joined big
  have away (v) (hv : v ∈ K) : v ∉ border G D ∪ X := Set.disjoint_left.mp safe hv
  have miss (v) (hv : v ∈ K) : v ∉ R := by
    intro h
    have reach := joined (fun u ↦ u ∈ R)
      (fun u _ w hw adj hu ↦ closed u hu w (away w hw) adj) v hv h _ hj
    exact Set.disjoint_left.mp stop reach ⟨j,rfl⟩
  have sub : tally e p D K ⊆ side e univ (D ∪ edges G D R)ᶜ := by
    intro c hc
    obtain ⟨mem,inside⟩ := mem_tally.mp hc
    apply voting anc
    intro i inc
    have off := (Thinning.clean_compl clean c (mem_univ _) i).mpr (mem_filter.mp mem).2
    exact fun h ↦ miss _ inside (propagate closed (away _ inside) (h.resolve_left off) inc)
  have := card_le_card sub
  have part := Thinning.partition e univ (D ∪ edges G D R)
  rw [card_univ] at part
  change Fintype.card C < 2 * (tally e p D K).card at big
  unfold minority
  omega

end GroupOptimization.GeneralDeltaIP.Mark.OuterCut
