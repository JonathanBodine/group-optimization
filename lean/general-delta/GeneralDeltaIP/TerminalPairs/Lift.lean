import GeneralDeltaChallenges.TerminalStage
import GeneralDeltaIP.TerminalLoad.Basic

/-! # Realizing a marker word by local elementary words

Each component has trace rank at most two. Replace the load of all
selected markers in that component by an elementary word with the
same trace, taking zero for a zero trace.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal.LocalLift

open Finset Function Clique Relations
open scoped Classical

variable {E J C R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R}

def part (c : E → J) (x : Bits E) (j : J) := (c ⁻¹' {j}).indicator x

theorem at_label (c : E → J) (x : Bits E) (i : E) :
    part c x (c i) i = x i := Set.indicator_of_mem rfl _

theorem reconstruct [Fintype J] (c : E → J) (x : Bits E) :
    ∑ j, part c x j = x := sum_pieces c x

theorem assemble {y : J → Bits E} (inside : ∀ j, y j ∈ piece X c j) (j : J) :
    part c (fun i ↦ y (c i) i) j = y j := by
  funext i
  by_cases eq : c i = j
  · rw [part,Set.indicator_of_mem (show i ∈ c ⁻¹' {j} from eq),eq]
  rw [part,Set.indicator_of_notMem (show i ∉ c ⁻¹' {j} from eq)]
  exact Eq.symm (by_contra fun nz ↦ eq ((mem_piece.mp (inside j)).2 nz))

abbrev tag (X : Space E) (c : E → J) : Marker X c → J := Sigma.fst

def Reduced (X : Space E) (c : E → J) (g : Bits E →ₗ[ZMod 2] Bits R) (x : Bits E) :=
  ∀ j, part c x j ≠ 0 →
    Pair.Elementary (piece X c j) (part c x j) ∧ g (part c x j) ≠ 0

variable [Fintype E] [Fintype J]

theorem load_part (w : Bits (Marker X c)) (j : J) :
    load X c (part (tag X c) w j) ∈ piece X c j := by
  rw [load_apply]
  apply Submodule.sum_mem
  intro a _
  by_cases eq : a.1 = j
  · subst j
    exact Submodule.smul_mem _ _ a.2.property
  rw [part,Set.indicator_of_notMem (show a ∉ tag X c ⁻¹' {j} from eq),zero_smul]
  exact Submodule.zero_mem _

def Matches (g : Bits E →ₗ[ZMod 2] Bits R) (w : Bits (Marker X c)) (x : Bits E) :=
  ∀ j, g (part c x j) = g (load X c (part (tag X c) w j))

theorem Matches.total {x : Bits E} {w : Bits (Marker X c)} (m : Matches g w x) :
    g x = g (load X c w) := by
  rw [← reconstruct c x,← reconstruct (tag X c) w,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun j _ ↦ m j

theorem realize [Fintype R] (stage : Stage A p g X c)
    (comp : ∀ i, Component X (c ⁻¹' {c i})) (w : Bits (Marker X c)) :
    ∃ x, Matches g w x ∧ Reduced X c g x := by
  have local_word (j : J) : ∃ y ∈ piece X c j,
      g y = g (load X c (part (tag X c) w j)) ∧
      (y ≠ 0 → Pair.Elementary (piece X c j) y ∧ g y ≠ 0) := by
    let z := load X c (part (tag X c) w j)
    have hz : z ∈ piece X c j := load_part w j
    by_cases zero : g z = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero g).trans zero.symm,fun ne ↦ (ne rfl).elim⟩
    have nz : z ≠ 0 := fun e ↦ zero (by rw [e,map_zero])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    have eq : c i = j := (mem_piece.mp hz).2 hi
    have component : Component X (c ⁻¹' {j}) := eq ▸ comp i
    obtain ⟨y,elem,same⟩ := exactTrace X _ component g (stage.small j) (g z) ⟨z,hz,rfl⟩ zero
    exact ⟨y,elem.1,same,fun _ ↦ ⟨elem,same.trans_ne zero⟩⟩
  choose y mem same small using local_word
  refine ⟨fun i ↦ y (c i) i,?_,?_⟩
  · intro j
    rw [assemble mem]
    exact same j
  intro j
  rw [assemble mem]
  exact small j

end GroupOptimization.GeneralDeltaIP.Terminal.LocalLift
