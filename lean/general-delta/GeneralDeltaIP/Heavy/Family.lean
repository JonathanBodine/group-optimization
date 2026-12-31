import GeneralDeltaChallenges.DirectedPacking
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The bramble of strong sets carrying a strict majority

Intersections are forced by the weight of the family. A packing
limit will be used only to show the hitting number is large.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset BrambleWall
open scoped Classical

variable {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq V]
  (D : Digraph V) (f : ι → Finset V) (w : ι → ℝ)

def heavy : Finset (Finset V) :=
  univ.filter fun S ↦ SimpleIsStronglyConnectedSet D S ∧
    (∑ i, w i) < 2 * ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i

theorem mem_heavy {S : Finset V} : S ∈ heavy D f w ↔
    SimpleIsStronglyConnectedSet D S ∧
      (∑ i, w i) < 2 * ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i := by
  simp only [heavy,mem_filter,mem_univ,true_and]

variable {D f w}

theorem heavy_bramble (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) : SimpleIsIntersectingBramble D (heavy D f w) := by
  refine ⟨fun S h ↦ ((mem_heavy _ _ _).mp h).1,?_⟩
  intro S hS T hT
  have a := ((mem_heavy _ _ _).mp hS).2
  have b := ((mem_heavy _ _ _).mp hT).2
  by_contra empty
  have sep : Disjoint (univ.filter fun i ↦ f i ⊆ S) (univ.filter fun i ↦ f i ⊆ T) := by
    intro A h₁ h₂ i hi
    obtain ⟨v,hv⟩ := (strong i).1
    exact (empty ⟨v,mem_inter.mpr
      ⟨(mem_filter.mp (h₁ hi)).2 hv,(mem_filter.mp (h₂ hi)).2 hv⟩⟩).elim
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ
      ((univ.filter fun i ↦ f i ⊆ S) ∪ (univ.filter fun i ↦ f i ⊆ T)))
    (f := w) (fun i _ _ ↦ nn i)
  rw [sum_union sep] at le
  linarith

/-- A maximal strong set in the complement of X isolates all surviving
members it meets. No partition into all components is required. -/
theorem maximal_strong
    (join : ∀ {S T : Finset V}, SimpleIsStronglyConnectedSet D S →
      SimpleIsStronglyConnectedSet D T → (S ∩ T).Nonempty →
      SimpleIsStronglyConnectedSet D (S ∪ T))
    {A X : Finset V} (strong : SimpleIsStronglyConnectedSet D A) (free : Disjoint A X) :
    ∃ S : Finset V, SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S ∧
      ∀ T : Finset V, SimpleIsStronglyConnectedSet D T → Disjoint T X →
        T ⊆ S ∨ Disjoint S T := by
  let C := univ.filter (fun S : Finset V ↦
    SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S)
  have mem (S) : S ∈ C ↔ SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S := by
    simp [C]
  obtain ⟨S,hS,maximal⟩ := C.exists_max_image card ⟨A,(mem A).mpr ⟨strong,free,le_rfl⟩⟩
  obtain ⟨hs,ds,sub⟩ := (mem S).mp hS
  refine ⟨S,hs,ds,sub,?_⟩
  intro T ht dt
  by_cases h : Disjoint S T
  · exact Or.inr h
  obtain ⟨v,vs,vt⟩ := not_disjoint_iff.mp h
  have union := join hs ht ⟨v,mem_inter.mpr ⟨vs,vt⟩⟩
  have inC := (mem (S ∪ T)).mpr ⟨union,disjoint_union_left.mpr ⟨ds,dt⟩,
    sub.trans subset_union_left⟩
  have eq : S = S ∪ T := eq_of_subset_of_card_le subset_union_left (maximal _ inC)
  exact Or.inl (subset_union_right.trans eq.ge)

end GroupOptimization.GeneralDeltaIP.Packing
