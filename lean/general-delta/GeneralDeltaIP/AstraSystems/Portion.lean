import GeneralDeltaChallenges.AstraWhole
import GeneralDeltaIP.AstraSystems.Limit
import GeneralDeltaIP.PortRigidity.Vary

/-! # Theorem 18.2. The blocks meeting one component carry a bounded catalogue. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open PortSign PortMinor Paper.S6 Gain.Reading
open Catalogue


variable {n h t s r q : ℕ} {F : Frame n}
    {M : Matrix (Fin h) (Fin n) ℤ} {P : Matrix (Fin t) (Fin n) ℤ}

namespace Portion

variable {V : Finset (Fin F.t)} {i : Fin n} {x : Fin n → ℚ}


def Closed (F : Frame n) (V : Finset (Fin F.t)) :=
  ∀ i, F.sites i ⊆ V ∨ Disjoint (F.sites i) V

def blocks (F : Frame n) (V : Finset (Fin F.t)) := univ.filter fun i ↦ F.sites i ⊆ V
def coords (F : Frame n) (V : Finset (Fin F.t)) : Set (Fin n) := ↑((blocks F V).biUnion F.S)

theorem choose (pack : ComponentBound F q) (i : Fin n) :
    ∃ V, i ∈ blocks F V ∧ Closed F V ∧ PackOn F V q := by
  by_cases h : (F.sites i).Nonempty
  · obtain ⟨v,hv⟩ := h
    refine ⟨component F v,mem_filter.mpr ⟨mem_univ _,?_⟩,?_,pack v⟩
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.single ⟨i,hv,hw⟩⟩
    intro j
    by_cases d : Disjoint (F.sites j) (component F v)
    · exact .inr d
    obtain ⟨k,ka,kb⟩ := not_disjoint_iff.mp d
    refine .inl fun w hw ↦ mem_filter.mpr ⟨mem_univ _,?_⟩
    exact Relation.ReflTransGen.tail (mem_filter.mp kb).2 (show Systems.linked F k w from ⟨j,ka,hw⟩)
  refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [not_nonempty_iff_eq_empty.mp h]⟩,
    fun _ ↦ .inr (by simp),?_⟩
  intro k U _ empty fail
  by_cases e : k = 0
  · omega
  let j : Fin k := ⟨0,Nat.pos_of_ne_zero e⟩
  refine (fail j ⟨fun _ ↦ 1,fun _ ↦ by simp,?_⟩).elim
  exact fun _ _ mem ↦ (notMem_empty _ (empty j mem)).elim

def mask (F : Frame n) (V : Finset (Fin F.t)) :=
  Matrix.of fun i ↦ if i ∈ V then F.P i else 0

theorem masked (F : Frame n) (V : Finset (Fin F.t)) (x : Fin n → ℚ) (j : Fin F.t) :
    (overQ (mask F V) *ᵥ x) j = if j ∈ V then (overQ F.P *ᵥ x) j else 0 := by
  by_cases h : j ∈ V <;> simp [overQ,mulVec,dotProduct,mask,h]

theorem offsite {u} (hu : u ∈ F.terminals i) {j} (hj : j ∉ F.sites i) : u j = 0 := by
  rcases hu with rfl | ⟨k,m,rfl⟩
  · rfl
  exact ite_eq_right (show j ≠ k from fun h ↦ hj (h.symm ▸ m))

theorem clean (g : Coupled F) (c : Closed F V)
    (a : atom (dependencies (overQ F.M)) x) {j} (one : x j = 1) :
    (∃ i ∈ blocks F V, ∃ u ∈ F.terminals i, ∃ v ∈ F.terminals i,
      overQ (mask F V) *ᵥ x = intVec ℚ (u-v) ∧
      (coords F V).indicator x = x ∧ overQ (mask F V) *ᵥ x = overQ F.P *ᵥ x) ∨
    ((coords F V).indicator x = 0 ∧ overQ (mask F V) *ᵥ x = 0) := by
  obtain ⟨i,m,u,hu,v,hv,e⟩ := g.emit x a one
  obtain ⟨k,hk,off⟩ := g.localize x a one
  have eq : i = k := (g.partition j).unique m hk
  subst k
  have zero (l : Fin F.t) (h : l ∉ F.sites i) : (overQ F.P *ᵥ x) l = 0 := by
    simp [e,intVec,offsite hu h,offsite hv h]
  by_cases yes : F.sites i ⊆ V
  · have b : i ∈ blocks F V := mem_filter.mpr ⟨mem_univ _,yes⟩
    have ok : overQ (mask F V) *ᵥ x = overQ F.P *ᵥ x := by
      ext l
      rw [masked]
      split
      · rfl
      rename_i h
      exact (zero _ (fun z ↦ h (yes z))).symm
    refine .inl ⟨i,b,u,hu,v,hv,ok.trans e,?_,ok⟩
    ext l
    by_cases h : l ∈ F.S i
    · exact Set.indicator_of_mem (show l ∈ coords F V from mem_biUnion.mpr ⟨i,b,h⟩) _
    simp [Set.indicator,off l h]
  have no := (c i).resolve_left yes
  have bad : i ∉ blocks F V := fun h ↦ yes (mem_filter.mp h).2
  right
  constructor
  · ext l
    by_cases h : l ∈ coords F V
    · obtain ⟨k,hk,hl⟩ := mem_biUnion.mp h
      have miss : l ∉ F.S i := fun hi ↦ bad ((g.partition l).unique hl hi ▸ hk)
      simp [Set.indicator,off l miss]
    simp [h]
  ext l
  rw [masked]
  split
  · rename_i m
    exact zero _ fun h ↦ disjoint_left.mp no h m
  rfl

end Portion

end GroupOptimization.GeneralDeltaIP.Astra.Systems
