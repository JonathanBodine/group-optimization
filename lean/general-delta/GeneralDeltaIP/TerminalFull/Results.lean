import GeneralDeltaChallenges.TerminalWitness
import GeneralDeltaIP.CliqueComponents.Results
import GeneralDeltaIP.TerminalColumns.Basic

/-! # A component whose supported words realize the entire boundary -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Relations Clique Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E : Type} [Fintype E] {m : Bits E →ₗ[ZMod 2] K} {B : Submodule (ZMod 2) K}

private theorem component_boundary {C : Set E} (cl : ClosedOn (B.comap m) C) :
    let T := (fun i ↦ m (Pi.single i 1)) '' C
    boundary T (columns m \ T) B ≤ (center (B.comap m) Cᶜ).map m := by
  intro T
  have outside : lin (columns m \ T) ≤ (only Cᶜ).map m := by
    rw [← lin_columns]
    apply Submodule.span_mono
    rintro _ ⟨⟨i, rfl⟩, out⟩
    exact ⟨i, fun hi ↦ out ⟨i, hi, rfl⟩, rfl⟩
  intro z hz
  have loc : z ∈ (only C).map m := by rw [← lin_columns]; exact hz.1
  obtain ⟨u, hu, eu⟩ := loc
  obtain ⟨b, hb, w, hw, eq⟩ := Submodule.mem_sup.mp hz.2
  obtain ⟨v, hv, ev⟩ := outside hw
  have mem : u - v ∈ B.comap m := by
    rw [Submodule.mem_comap, map_sub, eu, ev, ← eq, add_sub_cancel_right]
    exact hb
  have same : C.indicator (u - v) = u := by
    funext i
    by_cases hi : i ∈ C
    · have zero : v i = 0 := by_contra fun ne ↦ (mem_only.mp hv ne) hi
      rw [Set.indicator_of_mem hi, Pi.sub_apply, zero, sub_zero]
    have zero : u i = 0 := by_contra fun ne ↦ hi (mem_only.mp hu ne)
    rw [Set.indicator_of_notMem hi, zero]
  exact ⟨u, ⟨same ▸ cl _ mem, hu.2⟩, eu⟩

theorem fullComponent : FullComponent := by
  intro K _ _ _ E _ m B rank strong outside
  obtain ⟨tag, _, comp⟩ := splitComponents (B.comap m)
  obtain ⟨i, hi⟩ : ∃ i, m (Pi.single i 1) ∉ B := by
    by_contra! all
    apply outside
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact all i
  let C := tag ⁻¹' {tag i}
  let T := (fun j ↦ m (Pi.single j 1)) '' C
  have sub : T ⊆ columns m := Set.image_subset_range _ _
  have le : (center (B.comap m) Cᶜ).map m ≤ B := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1
  have inside : boundary T (columns m \ T) B ≤ (center (B.comap m) Cᶜ).map m :=
    component_boundary (comp i).2.1
  have proper : whole (columns m \ T) B ≠ whole (columns m) B := by
    intro eq
    have hit : m (Pi.single i 1) ∈ T := ⟨i, rfl, rfl⟩
    apply hi
    apply le
    apply inside
    refine ⟨Submodule.subset_span hit, ?_⟩
    rw [eq]
    exact Submodule.mem_sup_right (Submodule.subset_span (sub hit))
  exact ⟨C, comp i, Submodule.eq_of_le_of_finrank_le le
    (rank.trans_le ((strong T sub proper).trans (Submodule.finrank_mono inside)))⟩

end GroupOptimization.GeneralDeltaIP.Terminal
