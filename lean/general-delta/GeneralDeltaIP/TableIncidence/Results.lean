import GeneralDeltaChallenges.TableLabels
import GeneralDeltaIP.GroupLaws.Basic
import GeneralDeltaIP.Binary.Duality

/-! # The transpose of the potential display map -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Binary Relations Matrix Subdivision
open scoped Classical

theorem degreeSum : DegreeSum := by
  intro I V _ _ a z x u
  have expand : x = ∑ i, (Pi.single i (x i) : Bits I) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [expand,map_sum,sum_dotProduct,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [incidence,LinearMap.add_apply,collapse_single,collapse_single,add_dotProduct,
    single_dotProduct,single_dotProduct,single_dotProduct,← mul_add]
  exact congrArg (x i * ·) ((by decide : ∀ b c : ZMod 2, b + c = c - b) (u (a i)) (u (z i)))

theorem emit_dot {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
    (a z : I → V) (y : Bits (F ⊕ V)) (w : Bits F) (x : Bits I) :
    emit F a z y ⬝ᵥ Sum.elim w x = y ⬝ᵥ Sum.elim w (incidence a z x) := by
  rw [dotProduct,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change phys F V y ⬝ᵥ w + diff (ZMod 2) a z (marks F V y) ⬝ᵥ x =
    phys F V y ⬝ᵥ w + marks F V y ⬝ᵥ incidence a z x
  rw [dotProduct_comm (marks F V y),degreeSum,dotProduct_comm x]

theorem dualDisplay : DualDisplay := by
  intro F V I _ _ _ a z T w x
  constructor
  · intro h
    rw [← dual_dual T]
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [← emit_dot]
    exact mem_dual.mp h _ ⟨y,hy,rfl⟩
  intro h
  apply mem_dual.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [emit_dot,dotProduct_comm]
  exact mem_dual.mp hy _ h

end GroupOptimization.GeneralDeltaIP.PotentialTable
