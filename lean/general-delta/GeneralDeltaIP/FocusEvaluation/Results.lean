import GeneralDeltaChallenges.FocusGraph
import GeneralDeltaIP.Binary.Duality

/-! # Evaluating equations on lifts of vertex potentials -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Relations Binary Matrix
open scoped Classical

theorem evaluation : Evaluation := by
  intro E M C V _ _ _ _ U G p q f view
  have lift (i : V) : ∃ y ∈ U, f y = G.diff (Pi.single i 1) := by
    change G.diff (Pi.single i 1) ∈ U.map f
    rw [view.image]
    exact ⟨_,rfl⟩
  choose v mem val using lift
  let g := LinearMap.pi (fun i ↦ dotProductBilin (ZMod 2) (ZMod 2) (v i))
  have eval (x) (hx : x ∈ dual (U ⊓ LinearMap.ker f)) (y) (hy : y ∈ U)
      (z : Bits V) (eq : f y = G.diff z) : x ⬝ᵥ y = g x ⬝ᵥ z := by
    let w := ∑ i, z i • v i
    have hw : w ∈ U := U.sum_mem fun i _ ↦ U.smul_mem _ (mem i)
    have expand : (∑ i, z i • (Pi.single i 1 : Bits V)) = z := by
      funext i
      rw [Finset.sum_apply,Fintype.sum_eq_single i]
      · simp
      intro j ne
      rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
    have back : f w = G.diff z := by
      unfold w
      simp only [map_sum,map_smul,val]
      simp only [← map_smul G.diff,← map_sum G.diff,expand]
    have diff : y - w ∈ U ⊓ LinearMap.ker f :=
      ⟨U.sub_mem hy hw,LinearMap.mem_ker.mpr (by rw [map_sub,eq,back,sub_self])⟩
    have same := mem_dual.mp hx _ diff
    rw [sub_dotProduct,sub_eq_zero] at same
    rw [dotProduct_comm,same,dotProduct_comm (g x)]
    simp only [w,sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  refine ⟨g,le_antisymm ?_ ?_,eval⟩
  · intro x hx
    refine ⟨dual_antitone inf_le_left hx,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun i ↦ mem_dual.mp hx _ (mem i)
  rintro x ⟨hx,zero⟩
  refine mem_dual.mpr fun y hy ↦ ?_
  have tension : f y ∈ Mark.tension G := view.image ▸ (show f y ∈ U.map f from ⟨y,hy,rfl⟩)
  obtain ⟨z,hz⟩ := tension
  rw [dotProduct_comm,eval x hx y hy z hz.symm,LinearMap.mem_ker.mp zero,zero_dotProduct]

end GroupOptimization.GeneralDeltaIP.Focus
