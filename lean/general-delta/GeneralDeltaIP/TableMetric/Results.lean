import GeneralDeltaChallenges.PotentialTable
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.MarkLayout.Cost

/-! # Balanced potential tables and distance between their displays -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Binary Relations Matrix Subdivision

variable {F V I : Type} [Fintype F] [Fintype V]

/-- Balance means that every potential invisible to the display is
orthogonal to all the equations in the table. -/
theorem balanced_iff (a z : I → V) (T : Relations.Rel F V) :
    Balanced a z T ↔ LinearMap.ker (emit F a z) ≤ dual T := by
  constructor
  · intro h x hx
    have zero := LinearMap.mem_ker.mp hx
    have ph : phys F V x = 0 := funext fun i ↦ congrFun zero (.inl i)
    have df : diff (ZMod 2) a z (marks F V x) = 0 :=
      funext fun i ↦ congrFun zero (.inr i)
    refine mem_dual.mpr fun t ht ↦ ?_
    rw [dotProduct,Fintype.sum_sum_type]
    change phys F V t ⬝ᵥ phys F V x + marks F V t ⬝ᵥ marks F V x = 0
    rw [ph,dotProduct_zero,zero_add]
    exact h t ht _ df
  intro sub t ht u hu
  have mem : Sum.elim (0 : Bits F) u ∈ LinearMap.ker (emit F a z) := by
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact congrFun hu j
  have eq := mem_dual.mp (sub mem) _ ht
  rw [dotProduct,Fintype.sum_sum_type] at eq
  change phys F V t ⬝ᵥ 0 + marks F V t ⬝ᵥ u = 0 at eq
  rwa [dotProduct_zero,zero_add] at eq

theorem uniqueness : Uniqueness := by
  intro F V I _ _ a z T
  rw [canonical,display,Submodule.comap_map_eq,balanced_iff]
  constructor
  · intro eq
    have same := congrArg dual eq
    rw [dual_dual] at same
    exact le_sup_right.trans_eq same
  intro sub
  rw [sup_eq_left.mpr sub,dual_dual]

theorem stability : Stability := by
  intro F V I _ _ _ a z T S
  exact (distance_map_le (dual T) (dual S) (emit F a z)).trans_eq (distance_dual T S)

theorem isometry : Isometry := by
  intro F V I _ _ _ a z T S ht hs
  refine le_antisymm (stability a z T S) ?_
  have bound := Mark.distance_comap (emit F a z) (display a z T) (display a z S)
  rw [← distance_dual] at bound
  change distance (canonical a z (display a z T)) (canonical a z (display a z S)) ≤ _ at bound
  rwa [(uniqueness a z T).mpr ht,(uniqueness a z S).mpr hs] at bound

end GroupOptimization.GeneralDeltaIP.PotentialTable
