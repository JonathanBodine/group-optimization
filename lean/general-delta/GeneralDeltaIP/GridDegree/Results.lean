import GeneralDeltaIP.GridDegree.Columns
import GeneralDeltaIP.GridDegree.Cover

/-! # Bounded degree of the incidence pattern

A large neighborhood supplies too many distinct columns on the first
levels of a single vertex and the first row of each private witness.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

theorem degree_of_size (col : ColumnDensity) (size : EdgeSize) : Degree := by
  intro n a _ sparse E T _ _ l U Y F r c w exc tab small levels v
  by_contra! many
  have edge := size n a sparse U Y F r c w exc tab small (by omega)
  obtain ⟨D,u,mem,centered,hit,unique⟩ := Incidence.incident v edge many
  let k := 2*a+1
  let level : Fin k → Fin l := Fin.castLE levels
  let first : Fin l := ⟨0,by omega⟩
  have on (i : Fin k) : u i ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem i) (hit i)
  have used : v ∈ ⋃₀ F := Set.subset_sUnion_of_mem (mem 0) (centered 0)
  have bound : k*k ≤ a*(k+k) := by
    apply Incidence.columns col sparse exc tab.basis tab.axes
      (fun i ↦ r (v,level i)) (fun i ↦ r (u i,first))
      (fun p ↦ c (D p.1) (level p.2))
    · exact fun i ↦ ⟨(v,level i),⟨used,Set.mem_univ _⟩,rfl⟩
    · exact fun i ↦ ⟨(u i,first),⟨on i,Set.mem_univ _⟩,rfl⟩
    · exact fun i j h ↦ Incidence.read_iff tab (mem j) (centered j) (level i) (level h)
    intro i j h
    change w (r (u i,first)) (c (D j) (level h)) = 1 ↔ i = j
    have low : first ≤ level h := Nat.zero_le _
    have iff : u i ∈ D j ↔ i = j := ⟨unique i j,fun eq ↦ eq ▸ hit i⟩
    rw [tab.bit _ (on i) _ _ (mem j)]
    simp [iff,low]
  have lt : a*(k+k) < k*k := by
    calc
      _ = 2*a*k := by ring
      _ < k*k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  exact lt.not_ge bound

end GroupOptimization.GeneralDeltaIP.Grid
