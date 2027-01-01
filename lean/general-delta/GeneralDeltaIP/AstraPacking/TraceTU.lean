import GeneralDeltaIP.AstraPacking.Slots
import GeneralDeltaIP.Glue.Signing

/-! # Total unimodularity after passing to cyclic differences -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}
variable {T : J → Triple E}

namespace Triple

open Binary.Glue Polyhedra Verifier

def changed (T : J → Triple E) (M : Matrix I E ℤ) :=
  Matrix.of fun i e ↦ M i (slot T e).1 * (slot T e).2

theorem read_sign (T : J → Triple E) (M : Matrix I E ℤ) (u : I → ℤ) (e : E) :
    activity (changed T M) u e = activity M u (slot T e).1 * (slot T e).2 := by
  simp only [activity,changed,Matrix.of_apply,Finset.sum_mul]
  exact sum_congr rfl fun i _ ↦ mul_right_comm ..

theorem pick {x y z : ℤ} (a : Ternary x) (b : Ternary y) (c : Ternary z)
    (e : x+y+z = 0) (t : ℤ) :
    ∃ v : ℤ, Matches v t ∧ Ternary (z+v) ∧ Ternary (-y+v) := by
  unfold Ternary at a b c
  by_cases even : t%2 = 0
  · exact ⟨0,by unfold Matches Ternary;omega,by unfold Ternary;omega,by unfold Ternary;omega⟩
  by_cases pos : z = 1 ∨ y = -1
  · exact ⟨-1,by unfold Matches Ternary;omega,by unfold Ternary;omega,by unfold Ternary;omega⟩
  exact ⟨1,by unfold Matches Ternary;omega,by unfold Ternary;omega,by unfold Ternary;omega⟩

theorem single (sep : Separate T) (v : J → ℤ) (j : J) (e : E) (m : (T j).has e) :
    activity (chi T) v e = v j := by
  unfold activity
  rw [sum_eq_single j]
  · simp [chi,m]
  · intro i _ h
    simp [chi,show ¬ (T i).has e from fun k ↦ h (sep e i j k m)]
  simp

theorem signing (sep : Separate T) (M : Matrix I E ℤ)
    (tu : M.IsTotallyUnimodular) (zero : ∀ j, M *ᵥ chi T j = 0) :
    (fromRows (changed T M) (chi T)).IsTotallyUnimodular := by
  rw [tu_iff_rows]
  intro t
  obtain ⟨u,p,q⟩ := (tu_iff_rows M).mp tu (t ∘ Sum.inl)
  have k (j : J) : activity M u (T j).a + activity M u (T j).b + activity M u (T j).c = 0 := by
    rw [← chi_dot]
    have h : activity M u = u ᵥ* M := by ext;simp [activity,vecMul,dotProduct,mul_comm]
    rw [h,← dotProduct_mulVec,zero,dotProduct_zero]
  choose v hv g a using fun j ↦ pick (q _) (q _) (q _) (k j) (t (.inr j))
  refine ⟨Sum.elim u v,fun i ↦ ?_,?_⟩
  · cases i with
    | inl i => exact p i
    | inr i => exact hv i
  intro e
  unfold activity
  rw [Fintype.sum_sum_type]
  change Ternary (activity (changed T M) u e + activity (chi T) v e)
  rw [read_sign]
  by_cases m : ∃ j, (T j).has e
  · obtain ⟨j,h⟩ := m
    rw [single sep v j e h]
    rcases h with rfl|rfl|rfl
    · simpa [at_a sep] using g j
    · simpa [at_b sep] using a j
    simpa [at_c sep] using (hv j).1
  have z : activity (chi T) v e = 0 := by simp [activity,chi,not_exists.mp m]
  simpa [off e (not_exists.mp m),z] using q e

end Triple
end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins