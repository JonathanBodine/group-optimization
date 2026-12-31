import GeneralDeltaChallenges.TerminalAssign
import GeneralDeltaIP.TerminalBranch.Vertices

/-! # Recording parity under vertex maps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {V : Type} {U T J S X Y : Set V} {N L : V → Set V} {u v : V}
variable {M W : Type} {z : Bits V} {g f : V → M}

theorem units_eq [Fintype V] (z : Bits V) :
    ∑ i : V, (Pi.single i (z i) : Bits V) = z := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x (mem_univ _),Pi.single_eq_same]
  exact fun i _ ne ↦ Pi.single_eq_of_ne ne.symm _

theorem send_comp [Fintype V] [Fintype M] (f : M → W) (g : V → M) (z : Bits V) :
    collapse (f ∘ g) z = collapse f (collapse g z) := by
  rw [← units_eq z]
  simp only [map_sum,collapse_single,Function.comp_apply]

theorem send_support [Fintype V] (g : V → M) (z : Bits V) :
    support (collapse g z) ⊆ g '' support z := by
  intro i hi
  by_contra hn
  apply hi
  rw [collapse_apply]
  refine sum_eq_zero fun a ha ↦ ?_
  exact by_contra fun ne ↦ hn ⟨a,ne,Set.mem_toFinset.mp ha⟩

theorem send_congr [Fintype V] (eq : ∀ i ∈ support z, g i = f i) :
    collapse g z = collapse f z := by
  rw [← units_eq z,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [collapse_single,collapse_single]
  by_cases h : z i = 0
  · simp [h]
  rw [eq i h]

theorem send_same [Fintype V] {g : V → V} (eq : ∀ i ∈ support z, g i = i) :
    collapse g z = z := by
  rw [send_congr (f := id) eq,← units_eq z]
  simp only [map_sum,collapse_single,id_eq]

theorem send_away [Fintype V] {v : M} (no : ∀ i ∈ support z, g i ≠ v) :
    collapse g z v = 0 := by
  by_contra ne
  obtain ⟨i,hi,hit⟩ := send_support g z ne
  exact no i hi hit

theorem send_fixes [Fintype V] {g : V → V} (fixes : g u = u)
    (no : ∀ i ∈ support z, g i = u → i = u) :
    collapse g z u = z u := by
  rw [collapse_apply,Finset.sum_eq_single_of_mem u (Set.mem_toFinset.mpr fixes)]
  exact fun i hi ne ↦ by_contra fun nz ↦ ne (no i nz (Set.mem_toFinset.mp hi))

theorem send_delta [Fintype V] {g : V → V} (B : Space V)
    (sub : ∀ i ∈ support z, pair i (g i) ∈ B) : z + collapse g z ∈ B := by
  rw [← units_eq z,map_sum,← Finset.sum_add_distrib]
  refine B.sum_mem fun i _ ↦ ?_
  rw [collapse_single]
  by_cases h : z i = 0
  · simp [h]
  rw [nz_one h]
  exact sub i h

end GroupOptimization.GeneralDeltaIP.Terminal
