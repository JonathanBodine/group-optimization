import GeneralDeltaIP.SiteMotion.Layers

/-! # Supermodularity and comparison with the outward integral motion -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

variable {n : ℕ} (A : Placement n) (x z : Fin n → ℤ)
  (P N Q M : Finset (Fin n))

theorem lower_le_upper (y : Fin n → ℤ) : lower A y ≤ upper A y := by
  intro j
  simp [lower, upper, layer]
  omega

private theorem rises_union (j : Fin 3) :
    rises A x z (P ∪ Q) (N ∪ M) j ↔ rises A x z P N j ∨ rises A x z Q M j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_union]
    split <;> rfl

private theorem rises_inter (j : Fin 3) :
    rises A x z (P ∩ Q) (N ∩ M) j ↔ rises A x z P N j ∧ rises A x z Q M j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_inter]
    split <;> rfl

private theorem rises_diff (j : Fin 3) :
    rises A x z (P \ N) (N \ P) j ↔ rises A x z P N j ∧ ¬ rises A x z N P j := by
  cases h : A j with
  | none => simp [rises, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    simp only [rises, h, mem_sdiff]
    split <;> rfl

private theorem start :
    layerC A x z ∅ ∅ = lower A z ∧ layerE A x z ∅ ∅ = upper A z := by
  have never (j) : ¬ rises A x z ∅ ∅ j := by
    unfold rises
    split <;> simp
  constructor <;> funext j <;> simp [layerC, layerE, never]

/-- The C layer preserves joins and meets. The E layer reverses them. -/
private theorem lattice :
    layerC A x z (P ∪ Q) (N ∪ M) = layerC A x z P N ⊔ layerC A x z Q M ∧
    layerC A x z (P ∩ Q) (N ∩ M) = layerC A x z P N ⊓ layerC A x z Q M ∧
    layerE A x z (P ∪ Q) (N ∪ M) = layerE A x z P N ⊓ layerE A x z Q M ∧
    layerE A x z (P ∩ Q) (N ∩ M) = layerE A x z P N ⊔ layerE A x z Q M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    funext j
    have h := lower_le_upper A z j
    simp only [layerC, layerE, rises_union, rises_inter, Pi.sup_apply, Pi.inf_apply]
  · by_cases a : rises A x z P N j <;> by_cases b : rises A x z Q M j <;>
      simp [a, b, h]
  · by_cases a : rises A x z P N j <;> by_cases b : rises A x z Q M j <;>
      simp [a, b, h]
  · by_cases a : rises A x z N P j <;> by_cases b : rises A x z M Q j <;>
      simp [a, b, h]
  · by_cases a : rises A x z N P j <;> by_cases b : rises A x z M Q j <;>
      simp [a, b, h]

private theorem reduce_layers :
    layerC A x z (P \ N) (N \ P) = layerC A x z P N ⊓ layerE A x z P N ∧
    layerE A x z (P \ N) (N \ P) = layerC A x z P N ⊔ layerE A x z P N := by
  constructor <;> funext j
  all_goals
    have h := lower_le_upper A z j
    simp only [layerC, layerE, rises_diff, Pi.sup_apply, Pi.inf_apply]
    by_cases a : rises A x z P N j <;> by_cases b : rises A x z N P j <;>
      simp [a, b] <;> omega

variable {D : (Fin 3 → ℤ) → Prop} {w : (Fin 3 → ℤ) → ℤ} {x z : Fin n → ℤ}

theorem sitePairReward
    (sm : ∀ {h r}, D h → D r → D (h ⊓ r) ∧ D (h ⊔ r) ∧
      w h + w r ≤ w (h ⊓ r) + w (h ⊔ r))
    (lo : D (lower A z)) (hi : D (upper A z)) :
    Stable.Motion.PairReward (eligible A D x z) (reward A w x z) := by
  obtain ⟨c0, e0⟩ := start A x z
  constructor
  · rw [eligible, c0, e0]
    exact ⟨lo, hi⟩
  · intro P N Q M p q
    obtain ⟨c, _, e, _⟩ := lattice A x z P N Q M
    rw [eligible, c, e]
    exact ⟨(sm p.1 q.1).2.1, (sm p.2 q.2).1⟩
  · intro P N Q M p q
    obtain ⟨_, c, _, e⟩ := lattice A x z P N Q M
    rw [eligible, c, e]
    exact ⟨(sm p.1 q.1).1, (sm p.2 q.2).2.1⟩
  · intro P N p
    obtain ⟨c, e⟩ := reduce_layers A x z P N
    rw [eligible, c, e]
    exact ⟨(sm p.1 p.2).1, (sm p.1 p.2).2.1⟩
  · rw [reward, c0, e0]
    omega
  · intro P N Q M p q
    obtain ⟨cu, ci, eu, ei⟩ := lattice A x z P N Q M
    simp only [reward, cu, ci, eu, ei]
    have c := (sm p.1 q.1).2.2
    have e := (sm p.2 q.2).2.2
    omega
  · intro P N p
    obtain ⟨c, e⟩ := reduce_layers A x z P N
    simp only [reward, c, e]
    have bound := (sm p.1 p.2).2.2
    omega

theorem siteMotion : SiteMotion := by
  intro n A D w x z sm even near center lo hi
  refine ⟨sitePairReward A sm lo hi, ?_⟩
  intro P N sep
  obtain ⟨cl, eu⟩ := layers_turn A even near sep
  refine ⟨by rw [eligible, cl, eu], by rw [reward, cl, eu], ?_⟩
  intro pair
  obtain ⟨c, e, out⟩ := layers_push A even near sep
  have nested : layerC A x z P N ≤ layerE A x z P N := by
    rw [cl, eu]
    exact lower_le_upper A _
  have trim : (layerC A x z P N ⊔ lower A x) ⊔ layerE A x z P N =
      layerE A x z P N ⊔ lower A x := by
    rw [sup_assoc, sup_comm (lower A x), ← sup_assoc, sup_eq_right.mpr nested]
  obtain ⟨inward, joint, first⟩ := sm pair.1 center
  obtain ⟨outward, top, second⟩ := sm joint pair.2
  rw [trim] at top second
  refine ⟨?_, ?_, ?_⟩
  · rw [eligible, c, e]
    exact ⟨inward, top⟩
  · rwa [out]
  · simp only [reward, c, e, out]
    omega

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
