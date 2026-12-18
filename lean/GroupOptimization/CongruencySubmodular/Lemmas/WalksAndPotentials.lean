import GroupOptimization.CongruencySubmodular.Data.PotentialData
import GroupOptimization.Minimization.Shorten

/-!
# Appendix B. Integer potentials
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open Finset GroupSFM

namespace Potentials

variable {n : ℕ} {G : Type} [AddCommGroup G]

/-- Appendix B. Subtract the anchor coordinate from each incidence bit. -/
def layer (o : Fin n) (X : Finset (Fin n)) (v : Fin n) : ℤ :=
  (if v ∈ X then 1 else 0) - (if o ∈ X then 1 else 0)

/-- Appendix B. A layer containing the anchor pays f(X) − f(V). -/
def layerCost (o : Fin n) (f : Finset (Fin n) → ℚ) (X : Finset (Fin n)) : ℚ :=
  f X - if o ∈ X then f univ else 0

/-- Lemma B.1. The ordered list of members records the steps, which are available
at every a ∈ G. Starting at zero, their increments sum to the endpoint r.
The list may be empty and a member may occur more than once. -/
def Walk (L : Finset (Finset (Fin n))) (o : Fin n) (labels : Fin n → G) (r : G)
    (steps : List (Finset (Fin n))) : Prop :=
  (∀ X ∈ steps, X ∈ L) ∧ (steps.map fun X ↦ ∑ v, layer o X v • labels v).sum = r

/-- Lemma B.1. One step per integer j with min φ < j ≤ max φ, in order.
The anchor witnesses that the ground set is nonempty. -/
def levelSets (o : Fin n) (φ : Fin n → ℤ) : List (Finset (Fin n)) :=
  let lo := univ.inf' ⟨o, mem_univ o⟩ φ
  let hi := univ.sup' ⟨o, mem_univ o⟩ φ
  ((Ioc lo hi).sort (· ≤ ·)).map (level φ)

end Potentials

open Potentials

/-- Lemma B.1 (Walks and potentials). The level sets of every feasible potential
give a walk of equal cost. Conversely the sum of the layers of any walk from
zero to r is feasible and its Lovász extension is at most the walk cost. -/
theorem walksAndPotentials :
  ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (n : ℕ) (E : List (Fin n × Fin n)) (hE : E.Nodup) (o : Fin n)
    (f : Finset (Fin n) → ℚ) (_hf : SubmodularOn (domain E hE).family f) (_h0 : f ∅ = 0)
    (labels : Fin n → G) (r : G),
    let L := (domain E hE).family
    (∀ φ, Feasible E o labels r φ →
      Walk L o labels r (levelSets o φ) ∧
      ((levelSets o φ).map (layerCost o f)).sum = extension f φ) ∧
    ∀ steps, Walk L o labels r steps →
      let φ := (steps.map (layer o)).sum
      Feasible E o labels r φ ∧ extension f φ ≤ (steps.map (layerCost o f)).sum := by
  intro G _ _ n E hE o f hf h0 g r L
  have eq : L = (Height.domain E).family := by
    ext X
    rw [Height.mem_domain]
    simp [L, Description.family, domain]
  let total : (Fin n → ℤ) →+ G :=
    { toFun := fun z ↦ ∑ i, z i • g i
      map_zero' := by simp
      map_add' := by simp [add_zsmul, sum_add_distrib] }
  have hsum (l : List (Finset (Fin n))) :
      (l.map (fun X ↦ ∑ v, layer o X v • g v)).sum =
        total (l.map (layer o)).sum := by
    rw [map_list_sum, List.map_map]
    rfl
  constructor
  · rintro φ ⟨ha, hr, hl⟩
    let lo := univ.inf' ⟨o, mem_univ o⟩ φ
    let hi := univ.sup' ⟨o, mem_univ o⟩ φ
    have h : Height.Bounds φ lo hi :=
      fun v ↦ ⟨inf'_le φ (mem_univ v), le_sup' φ (mem_univ v)⟩
    have sums {A : Type} [AddCommMonoid A] (w : Finset (Fin n) → A) :
        ((levelSets o φ).map w).sum = ∑ j ∈ Ioc lo hi, w (level φ j) := by
      rw [levelSets, List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _)]
      simp [lo, hi]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro X hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      rw [eq]
      exact Height.Respects.level_mem hr j
    · rw [hsum, sums, show (∑ j ∈ Ioc lo hi, layer o (level φ j)) = φ from h.layers ha]
      exact hl
    · rw [sums]
      exact (h.cost_sum o h0).symm.trans (Height.cost_eq ha f)
  · rintro steps ⟨mem, ht⟩ φ
    have sum_steps {A : Type} [AddCommMonoid A] (w : Finset (Fin n) → A) :
        (steps.map w).sum = ∑ i, w (steps.get i) := by
      rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    have he : φ = Height.realize o univ steps.get := sum_steps (layer o)
    have hm : ∀ i ∈ univ, steps.get i ∈ (Height.domain E).family :=
      fun i _ ↦ eq ▸ mem _ (List.get_mem ..)
    have hf' : SubmodularOn (Height.domain E).family f := eq ▸ hf
    rw [hsum] at ht
    refine ⟨⟨he.symm ▸ Height.realize_anchor o univ steps.get,
      he.symm ▸ Height.realize_respects hm o, ht⟩, ?_⟩
    rw [he, sum_steps]
    exact (Height.cost_eq (Height.realize_anchor o univ steps.get) f).symm.le.trans
      (Height.cost_realize hf' h0 hm o)

end GroupOptimization.CongruencySubmodular
