import GeneralDeltaChallenges.BorderWidth
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.RepairCorrection.Results

/-! # The normalized chart after pinning the terminal basis -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Block PairRepair Replication Binary Function
open scoped Classical

theorem removeBorder : RemoveBorder := by
  intro I _ U A D B v frame
  let C := (D ∪ A)ᶜ
  let readIndex : (↥D ⊕ ↥C) → ↥(Aᶜ : Set I) := Sum.elim
    (fun i ↦ ⟨i.val, Set.disjoint_left.mp frame.away i.property⟩)
    (fun j ↦ ⟨j.val, fun h ↦ j.property (.inr h)⟩)
  have bij : Bijective readIndex := by
    constructor
    · rintro (i | j) (l | t) eq
      · have same : i.val = l.val := congrArg (Subtype.val : ↥(Aᶜ : Set I) → I) eq
        exact congrArg Sum.inl (Subtype.ext same)
      · have same : i.val = t.val := congrArg Subtype.val eq
        exact (t.property (.inl (same ▸ i.property))).elim
      · have same : l.val = j.val := congrArg Subtype.val eq.symm
        exact (j.property (.inl (same ▸ l.property))).elim
      have same : j.val = t.val := congrArg (Subtype.val : ↥(Aᶜ : Set I) → I) eq
      exact congrArg Sum.inr (Subtype.ext same)
    intro i
    by_cases h : i.val ∈ D
    · exact ⟨.inl ⟨i.val, h⟩, rfl⟩
    exact ⟨.inr ⟨i.val, fun mem ↦ mem.elim h i.property⟩, rfl⟩
  let p := Equiv.ofBijective readIndex bij
  refine ⟨p, ?_⟩
  obtain ⟨sectionEq, square⟩ := rowsSection U _ v frame.basis D Set.subset_union_left
  have diff : (D ∪ B) \ D = B := by
    ext i
    exact ⟨fun h ↦ h.1.resolve_left h.2,
      fun h ↦ ⟨.inr h, Set.disjoint_right.mp frame.away (frame.terminals h)⟩⟩
  rw [diff] at sectionEq
  rw [← sectionEq]
  have spec := displaySpec ⊤ (Exterior.rowMap (present A D B v).entry)
  have inside : copies (project (rows v D) Aᶜ) p ≤ normalized (present A D B v) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (spec.2.2.2 _).mpr ⟨Submodule.mem_top, ?_⟩
    funext j
    exact rowsLinear U _ v frame.basis D Set.subset_union_left x hx j.val
  refine le_antisymm ?_ inside
  intro y hy
  obtain ⟨x, hx, eq⟩ := square.1.2 (fun i ↦ if hi : i ∈ D then y (.inl ⟨i, hi⟩) else 0)
  let z := read (ZMod 2) p (restrictCoords (ZMod 2) Aᶜ x)
  have hz : z ∈ copies (project (rows v D) Aᶜ) p := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have same : phys D C z = phys D C y := by
    funext i
    change x i.val = y (.inl i)
    simpa only [dite_eq_left i.property] using eq i.val i.property
  exact (spec.1 (inside hz) hy same) ▸ hz

end GroupOptimization.GeneralDeltaIP.Border
