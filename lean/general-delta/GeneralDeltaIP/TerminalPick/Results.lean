import GeneralDeltaChallenges.TerminalStage
import GeneralDeltaIP.CliqueComponents.Results
import GeneralDeltaIP.Binary.Projection

/-! # Choosing a minimum stage and refining its fibers to components -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Binary Clique Relations
open scoped Classical

variable {E C R J : Type} {A X : Space E} {p : E → C}
  {g : Bits E →ₗ[ZMod 2] Bits R} {c : E → J} {t : E → E}

private theorem initial [Fintype E] (A : Space E) (p : E → C)
    (g : Bits E →ₗ[ZMod 2] Bits R) : Stage A p g ⊤ id := by
  refine ⟨le_top, fun _ _ eq ↦ congrArg p eq, fun _ _ _ ↦ Submodule.mem_top, ?_⟩
  intro j
  apply (Submodule.finrank_map_le _ _).trans
  rw [piece, Set.preimage_id, Block.center, ← finrank_sectionSpace_eq_finrank_inf_ker]
  apply (Submodule.finrank_le _).trans
  simp

private theorem finer (split : Clique.Independent X c)
    (comp : ∀ i, Component X (t ⁻¹' {t i})) : Refines t c := by
  intro i j eq
  let S := t ⁻¹' {t j}
  let T := c ⁻¹' {c j}
  have cl : ClosedOn X (S ∩ T) := by
    intro x hx
    have he : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
      funext k
      by_cases hk : k ∈ S <;> simp [Set.indicator, hk]
    rw [he]
    exact (comp j).2.1 _ (split {c j} x hx)
  have same : S ∩ T = S :=
    (comp j).2.2 _ Set.inter_subset_left ⟨j, rfl, rfl⟩ cl
  exact (show i ∈ S ∩ T from same.symm ▸ (show i ∈ S from eq)).2

private theorem refined [Fintype E] (h : Stage A p g X c)
    (split : Clique.Independent X t) (comp : ∀ i, Component X (t ⁻¹' {t i})) :
    Stage A p g X t := by
  have ref := finer h.split comp
  refine ⟨h.contains, fun i j eq ↦ h.refines i j (ref i j eq), split, ?_⟩
  intro j
  have sub : ∃ k, t ⁻¹' {j} ⊆ c ⁻¹' {k} := by
    by_cases hit : j ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨c i, fun l hl ↦ ref l i hl⟩
    exact ⟨c j, fun i hi ↦ (hit ⟨i, hi⟩).elim⟩
  obtain ⟨k, hk⟩ := sub
  have le : piece X t j ≤ piece X c k := by
    intro x hx
    refine ⟨hx.1, LinearMap.mem_ker.mpr ?_⟩
    funext i
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨i.val, fun hi ↦ i.property (hk hi)⟩
  exact (Submodule.finrank_mono (Submodule.map_mono le)).trans (h.small k)

theorem pick : Pick := by
  intro E C R _ _ _ A p g
  let P (n : ℕ) := ∃ (J : Type) (_ : Fintype J) (X : Space E) (c : E → J),
    Stage A p g X c ∧ finrank (ZMod 2) X = n
  have ex : ∃ n, P n := ⟨_, E, inferInstance, ⊤, id, initial A p g, rfl⟩
  obtain ⟨J, _, X, c, h, rank⟩ := Nat.find_spec ex
  obtain ⟨t, split, comp⟩ := splitComponents X
  refine ⟨X, t, refined h split comp, ?_, comp⟩
  intro K inst Y d hy le
  have bound := rank.trans_le (Nat.find_min' ex ⟨K, inst, Y, d, hy, rfl⟩)
  exact (Submodule.eq_of_le_of_finrank_le le bound).ge

end GroupOptimization.GeneralDeltaIP.Terminal
