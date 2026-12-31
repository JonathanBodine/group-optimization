import GeneralDeltaChallenges.PatchworkTable
import GeneralDeltaIP.TableEquations.Results

/-! # Pasting solutions across physical summands and grounding potentials -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Binary Relations PotentialTable TableRegion Subdivision Finset
open scoped Classical

/-- Faithfulness makes the restrictions to individual physical summands add
back to the original equation, including all of its mark coefficients. -/
theorem paste : Paste := by
  intro F V H _ _ _ T q faith parts w u localSol
  apply mem_dual.mpr
  intro t ht
  choose y mem physEq using fun h ↦ parts h t ht
  have off (h : H) (e : F) (ne : q e ≠ h) : y h (.inl e) = 0 :=
    (congrFun (physEq h) e).trans (Set.indicator_of_notMem
      (show e ∉ q ⁻¹' {h} from ne) _)
  have recover : ∑ h, y h = t := by
    apply faith (T.sum_mem fun h _ ↦ mem h) ht
    funext e
    change (∑ h, (y h : F ⊕ V → ZMod 2)) (.inl e) = t (.inl e)
    rw [Finset.sum_apply,sum_eq_single_of_mem (q e) (mem_univ _)]
    · exact (congrFun (physEq (q e)) e).trans
        (Set.indicator_of_mem (show e ∈ q ⁻¹' {q e} from rfl) _)
    exact fun h _ ne ↦ off h e ne.symm
  rw [← recover,sum_dotProduct]
  refine sum_eq_zero fun h _ ↦ ?_
  obtain ⟨x,hx,left,right⟩ := localSol h
  refine Eq.trans ?_ (mem_dual.mp hx (y h) (mem h))
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases nz : y h j = 0
  · simp [nz]
  congr 1
  rcases j with e|v
  · exact (left e (by_contra fun ne ↦ nz (off h e ne))).symm
  exact (right v ⟨y h,mem h,off h,nz⟩).symm

/-- Even mark sums allow a constant translation of the potential that
fixes its value at the specified vertex without changing any differences. -/
theorem ground : Ground := by
  rintro F V E _ _ T a z o even _ ⟨y,hy,rfl⟩
  let p := marks F V y
  let c : Bits V := fun _ ↦ p o
  refine ⟨p - c,sub_self _,?_,?_⟩
  · have orig : Sum.elim (phys F V y) p ∈ dual T := by
      rwa [show Sum.elim (phys F V y) p = y from funext fun i ↦ by cases i <;> rfl]
    apply elim_dual.mpr
    intro t ht
    change phys F V t ⬝ᵥ phys F V y = marks F V t ⬝ᵥ (p - c)
    have zero : marks F V t ⬝ᵥ c = 0 := by
      change ∑ v, t (.inr v) * p o = 0
      rw [← sum_mul,even t ht,zero_mul]
    rw [dotProduct_sub,zero,sub_zero]
    exact elim_dual.mp orig t ht
  funext i
  change p (z i) - p o - (p (a i) - p o) = p (z i) - p (a i)
  abel

end GroupOptimization.GeneralDeltaIP.Patchwork
