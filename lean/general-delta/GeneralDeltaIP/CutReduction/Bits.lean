import GeneralDeltaChallenges.CornerPacking

/-! # Traces of three-bit cuts

A trace is the sum of the contributions of its selected positions.
The three contributions sum to zero. In particular one can read a
nonconstant pattern from its singleton side, with the appropriate sign.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

def basis (j : Fin 3) := delta (fun p ↦ if p = j then 1 else 0)

def picked (c : Fin 3 → V) (X : Finset V) := univ.filter (fun j ↦ c j ∈ X)

@[simp] theorem mem_picked {c : Fin 3 → V} {X : Finset V} {j : Fin 3} :
    j ∈ picked c X ↔ c j ∈ X := by simp [picked]

theorem sum_basis (S : Finset (Fin 3)) :
    ∑ j ∈ S, basis j = delta (fun j ↦ if j ∈ S then 1 else 0) := by
  funext p
  simp [basis, delta, Finset.sum_apply, sum_sub_distrib]

theorem all_zero : ∑ j, basis j = 0 := by
  rw [sum_basis]
  ext
  simp [delta]

theorem read_sum (c : Fin 3 → V) (X : Finset V) :
    trace c X = ∑ j ∈ picked c X, basis j := by
  rw [sum_basis]
  simp [trace]
  rfl

theorem read_compl (c : Fin 3 → V) (X : Finset V) :
    trace c X = -(∑ j ∈ (picked c X)ᶜ, basis j) := by
  rw [read_sum, eq_neg_iff_add_eq_zero, sum_add_sum_compl, all_zero]

theorem tiny (c : Fin 3 → V) (X : Finset V) : Tiny (trace c X) := by
  intro p
  simp only [trace, delta, bits]
  split_ifs <;> decide

theorem modular (c : Fin 3 → V) (X Y : Finset V) :
    trace c (X ∩ Y) + trace c (X ∪ Y) = trace c X + trace c Y := by
  have inter : picked c (X ∩ Y) = picked c X ∩ picked c Y := by ext; simp
  have union : picked c (X ∪ Y) = picked c X ∪ picked c Y := by ext; simp
  simp only [read_sum, inter, union]
  rw [add_comm, sum_union_inter]

theorem diff (c : Fin 3 → V) (X Y : Finset V) :
    trace c X - trace c (X ∩ Y) = trace c (X \ Y) := by
  have eq : picked c (X \ Y) = picked c X \ picked c (X ∩ Y) := by
    ext
    simp
    tauto
  have le : picked c (X ∩ Y) ⊆ picked c X :=
    fun _ hj ↦ mem_picked.mpr (mem_inter.mp (mem_picked.mp hj)).1
  simp only [read_sum, eq, sum_sdiff_eq_sub le]

theorem trace_sum {m : ℕ} (c : Fin 3 → V) (X : Fin m → Finset V) :
    delta ((fun v ↦ ∑ j, if v ∈ X j then 1 else 0) ∘ c) =
      ∑ j, trace c (X j) := by
  funext p
  simp [delta, trace, bits, Finset.sum_apply, sum_sub_distrib]

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction
