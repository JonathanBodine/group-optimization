import GeneralDeltaChallenges.Paper6Closure
import GeneralDeltaIP.Paper6.TableProjection
import GeneralDeltaIP.Paper6.TableScalar
import GeneralDeltaIP.FlowAnchor.Marginal

/-! # Root-preserving composition, affine price and gain shifts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns GroupConstrainedIP Ports
open Flow.Tables (same_sign)
open scoped Classical

theorem conformal_sum {D : Type} [Fintype D] (v : D → Triple)
    (same : ∀ k, (∀ i, 0 ≤ v i k) ∨ (∀ i, v i k ≤ 0)) (l : D) :
    ConformalTo (v l) (∑ i, v i) := by
  intro k
  rw [Finset.sum_apply]
  rcases same k with h | h
  · have le := single_le_sum (f := fun i ↦ v i k) (fun i _ ↦ h i) (mem_univ l)
    exact ⟨fun e ↦ le_antisymm (le.trans e.le) (h l),mul_nonneg (h l) ((h l).trans le)⟩
  have le := single_le_sum (f := fun i ↦ -v i k) (fun i _ ↦ neg_nonneg.mpr (h i)) (mem_univ l)
  rw [sum_neg_distrib,neg_le_neg_iff] at le
  exact ⟨fun e ↦ le_antisymm (h l) (e.ge.trans le),mul_nonneg_of_nonpos_of_nonpos (h l)
    (le.trans (h l))⟩

theorem root_signs {D : Type} (v : D → Triple) {d : Triple}
    (good : ∀ l, v l ∈ UnitTransferOrZero ∧ ConformalTo (v l) d)
    (M : Triple →+ Triple) (roots : ∀ u ∈ UnitTransferOrZero, M u ∈ UnitTransferOrZero)
    (k : Fin 3) : (∀ i, 0 ≤ M (v i) k) ∨ (∀ i, M (v i) k ≤ 0) := by
  by_contra! bad
  obtain ⟨⟨i,neg⟩,j,pos⟩ := bad
  have unit : v i - v j ∈ UnitTransferOrZero := by
    refine ⟨plane_sub (good i).1.1 (good j).1.1,fun a ↦ ?_⟩
    have x := abs_le.mp ((good i).1.2 a)
    have y := abs_le.mp ((good j).1.2 a)
    have same := same_sign (fun l ↦ (good l).2) a
    rw [Pi.sub_apply,abs_le]
    rcases same with h | h <;> have hi := h i <;> have hj := h j <;> omega
  have impossible := abs_le.mp ((roots _ unit).2 k)
  rw [map_sub,Pi.sub_apply] at impossible
  omega

theorem rootComposition : RootComposition := by
  intro G H _ _ T M z f g a b p t ex valid roots plane nn
  let F := transform T M z f g a b p t
  obtain ⟨U,ok⟩ := family_minimum F (fun i _ ↦ plane_add (valid _ (T.valid i)) plane)
  refine ⟨U,ok,?_⟩
  intro x y
  obtain ⟨i,_,qx,hx,cx⟩ := ok.row x
  obtain ⟨j,_,qy,hy,cy⟩ := ok.row y
  simp only [F,transform] at qx hx cx qy hy cy
  rw [qx,hx,cx,qy,hy,cy]
  obtain ⟨d,v,u,w,q,h,c,good,sub⟩ := ex i j
  have total : ∑ l, M (v l) = M (T.q j) + z - (M (T.q i) + z) := by
    rw [← map_sum,q,map_sub]; abel
  refine ⟨d,fun l ↦ M (v l),fun l ↦ f (u l) + g (v l),fun l ↦ b*w l + p (v l),
    total,?_,?_,?_,fun S ↦ ?_⟩
  · rw [sum_add_distrib,← map_sum,← map_sum,h,q,map_sub,map_sub]; abel
  · rw [sum_add_distrib,← Finset.mul_sum,c,← map_sum,q,map_sub]; ring
  · intro l
    rw [← total]
    exact ⟨roots _ (good l).1,conformal_sum (fun k ↦ M (v k)) (root_signs v good M roots) l⟩
  obtain ⟨_,⟨k,qk,hk,rfl⟩,ck⟩ := sub S
  obtain ⟨l,ql,hl,cl⟩ := ok.best k (mem_univ _)
  simp only [F,transform,qk,hk,map_add,map_sum] at ql hl cl
  refine ⟨_,⟨l,?_,?_,rfl⟩,?_⟩
  · rw [ql]; abel
  · rw [hl,sum_add_distrib]; abel
  rw [sum_add_distrib,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left ck nn]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
