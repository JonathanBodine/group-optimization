module

public import GraphMinor.GM11.RegionWalk
import GraphMinor.GM12.Section4PendantAugment
import GraphMinor.GM12.Section4SplitDrawing
import GraphMinor.GM11.Walks

/-!
# Completing the geometric target replacement

For XII (4.3), page 249, first give every isolated vertex a
pendant edge. There are only finitely many original vertices.
New vertices are already incident with their pendant edges, and
subdrawing inclusion preserves every existing incidence. Then
subdivide all edges and add parallel copies, obtaining a loopless
drawing with at least two incident edges at every vertex.
-/

public section

namespace GraphMinor.GM12

open Set Surface GM11

private theorem inc_of_subdrawing
    {S : Type*} [TopologicalSpace S] {Γ H : Drawing S} (h : Γ.IsSubdrawing H)
    {e : Set S} {v : S} (he : Γ.toGraph.Inc e v) : H.toGraph.Inc e v := by
  obtain ⟨w, hl⟩ := he
  exact ⟨w, (h.isLink_iff hl.edge_mem).mp hl⟩

private theorem augment_vertices
    {S : Type*} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S)
    (Γ : Drawing S) {V : Set S} (hV : V.Finite) (hsub : V ⊆ Γ.V) :
    ∃ H : Drawing S, Γ.IsSubdrawing H ∧
      H.V.ncard ≤ Γ.V.ncard + V.ncard ∧ H.E.ncard ≤ Γ.E.ncard + V.ncard ∧
      (∀ v ∈ V, ∃ e, H.toGraph.Inc e v) ∧
      ∀ v ∈ H.V, v ∈ Γ.V ∨ ∃ e, H.toGraph.Inc e v := by
  classical
  revert hsub
  induction V, hV using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨Γ, Drawing.IsSubdrawing.refl Γ, by simp, by simp, by simp, fun v hv => Or.inl hv⟩
  | @insert v V hv hV ih =>
    intro hsub
    obtain ⟨K, hΓK, hKV, hKE, hdone, hnew⟩ := ih (fun x hx => hsub (Or.inr hx))
    have hVcard : (insert v V).ncard = V.ncard + 1 := Set.ncard_insert_of_notMem hv hV
    have hvK : v ∈ K.V := hΓK.1 (hsub (Or.inl rfl))
    by_cases hvinc : ∃ e, K.toGraph.Inc e v
    · refine ⟨K, hΓK, by omega, by omega, ?_, hnew⟩
      intro x hx
      rcases hx with hx | hx
      · exact hx ▸ hvinc
      · exact hdone x hx
    · obtain ⟨H, w, e, hKH, hHV, hHE, _, hl⟩ := exists_pendant_augmentation_edges hS K hvK
        (fun e he => hvinc ⟨e, he⟩)
      have hHVcard : H.V.ncard ≤ K.V.ncard + 1 := by
        rw [hHV]
        exact Set.ncard_insert_le w K.V
      have hHEcard : H.E.ncard ≤ K.E.ncard + 1 := by
        rw [hHE]
        exact Set.ncard_insert_le e K.E
      refine ⟨H, hΓK.trans hKH, by omega, by omega, ?_, ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hx ▸ ⟨e, hl.inc_left⟩
        · obtain ⟨f, hf⟩ := hdone x hx
          exact ⟨f, inc_of_subdrawing hKH hf⟩
      · intro x hx
        rw [hHV] at hx
        rcases hx with hx | hx
        · exact Or.inr (hx ▸ ⟨e, hl.inc_right⟩)
        · rcases hnew x hx with hxΓ | ⟨f, hf⟩
          · exact Or.inl hxΓ
          · exact Or.inr ⟨f, inc_of_subdrawing hKH hf⟩

/-- The isolated-vertex augmentation in XII (4.3), page 249, with vertex and edge bounds. -/
theorem exists_augmentation_without_isolated_vertices_bounded
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (Γ : Drawing S) :
    ∃ H : Drawing S, Γ.IsSubdrawing H ∧
      H.V.ncard ≤ 2 * Γ.V.ncard ∧ H.E.ncard ≤ Γ.E.ncard + Γ.V.ncard ∧
      ∀ v ∈ H.V, ∃ e, H.toGraph.Inc e v := by
  obtain ⟨H, hΓH, hHV, hHE, hdone, hnew⟩ := augment_vertices hS Γ Γ.finite_V subset_rfl
  refine ⟨H, hΓH, by omega, hHE, ?_⟩
  intro v hv
  rcases hnew v hv with hvΓ | hinc
  · exact hdone v hvΓ
  · exact hinc

/-- The isolated-vertex augmentation in XII (4.3), page 249.
Every original vertex remains, and every resulting vertex is incident
with an edge. -/
theorem exists_augmentation_without_isolated_vertices
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (Γ : Drawing S) :
    ∃ H : Drawing S, Γ.IsSubdrawing H ∧ ∀ v ∈ H.V, ∃ e, H.toGraph.Inc e v := by
  obtain ⟨H, hΓH, _, _, hinc⟩ := exists_augmentation_without_isolated_vertices_bounded hS Γ
  exact ⟨H, hΓH, hinc⟩

/-- The geometric construction of the loopless minimum-degree-two replacement in XII (4.3),
with explicit vertex and edge bounds in terms of `Γ`. -/
theorem exists_loopless_minimum_degree_two_replacement_bounded
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (Γ : Drawing S) :
    ∃ (Γ₀ K H : Drawing S) (A B : Set S → Set S) (m x y : Set S → S),
      Γ.IsSubdrawing Γ₀ ∧ SplitData Γ₀ K A B m x y ∧ K.IsSubdrawing H ∧
        H.V.ncard ≤ 3 * Γ.V.ncard + Γ.E.ncard ∧ H.E.ncard ≤ 4 * Γ.V.ncard + 4 * Γ.E.ncard ∧
        (∀ e z, ¬ H.toGraph.IsLink e z z) ∧
        ∀ z ∈ H.V, ∃ e f, e ≠ f ∧ H.toGraph.Inc e z ∧ H.toGraph.Inc f z := by
  obtain ⟨Γ₀, hΓ₀, hV₀, hE₀, hinc⟩ := exists_augmentation_without_isolated_vertices_bounded hS Γ
  obtain ⟨K, H, A, B, m, x, y, hd, hKH, _, hHV, hHE, hloop, htwo⟩ :=
    exists_subdivision_in_minimum_degree_two_drawing_bounded hS Γ₀ hinc
  exact ⟨Γ₀, K, H, A, B, m, x, y, hΓ₀, hd, hKH, by omega, by omega, hloop, htwo⟩

/-- The geometric construction of the loopless minimum-degree-two
replacement in XII (4.3), page 249. Pendant augmentation retains
the original as a subdrawing, subdivision records both halves of each
edge, and the final augmentation retains that subdivision. -/
theorem exists_loopless_minimum_degree_two_replacement
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (Γ : Drawing S) :
    ∃ (Γ₀ K H : Drawing S) (A B : Set S → Set S) (m x y : Set S → S),
      Γ.IsSubdrawing Γ₀ ∧ SplitData Γ₀ K A B m x y ∧ K.IsSubdrawing H ∧
        (∀ e z, ¬ H.toGraph.IsLink e z z) ∧
        ∀ z ∈ H.V, ∃ e f, e ≠ f ∧ H.toGraph.Inc e z ∧ H.toGraph.Inc f z := by
  obtain ⟨Γ₀, K, H, A, B, m, x, y, hΓ₀, hd, hKH, _, _, hloop, htwo⟩ :=
    exists_loopless_minimum_degree_two_replacement_bounded hS Γ
  exact ⟨Γ₀, K, H, A, B, m, x, y, hΓ₀, hd, hKH, hloop, htwo⟩

end GraphMinor.GM12
