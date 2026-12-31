import GeneralDeltaChallenges.ExchangeCoordinates
import GeneralDeltaIP.OddChart.Basic

/-! # Lifting information coordinates and solving the resulting step equations -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Matrix Module Replication Finset
open scoped Classical

theorem coordinates : Coordinates := by
  intro W I V _ _ Y D Q kill
  let n := finrank ℚ (Y.map D)
  obtain ⟨s,A,one,space,_,inj,_⟩ := OddChart.choose (Y.map D) (n := n) rfl
  have lift (j : Fin n) : ∃ w ∈ Y, D w = A.row j := by
    change A.row j ∈ Y.map D
    rw [← space]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose w mem eq using lift
  have unit (j k : Fin n) : D (w j) (s k) = if j = k then 1 else 0 := by
    rw [eq]
    change A.submatrix id s j k = _
    rw [one,Matrix.one_apply]
  let build := fun t : Fin n → ℚ ↦ ∑ j, t j • w j
  have valid (t) : build t ∈ Y := Y.sum_mem fun j _ ↦ Y.smul_mem _ (mem j)
  have prescribes (t) : D (build t) ∘ s = t := by
    funext k
    simp [build,map_sum,unit]
  refine ⟨Fin n,inferInstance,s,fun j ↦ Q (w j),?_,Fintype.card_fin n,
    fun t ↦ ⟨_,valid t,prescribes t⟩,?_⟩
  · intro j k same
    by_contra ne
    have h := unit j j
    rw [same,unit,ite_eq_right ne,ite_eq_left rfl] at h
    exact zero_ne_one h
  intro x hx v
  let t := D x ∘ s
  have same : D (build t) = D x :=
    inj (show D (build t) ∈ Y.map D from ⟨_,valid t,rfl⟩)
      (show D x ∈ Y.map D from ⟨_,hx,rfl⟩) (prescribes t)
  have h := kill _ (Y.sub_mem hx (valid t)) (by rw [map_sub,same,sub_self])
  rw [map_sub,sub_eq_zero] at h
  rw [h]
  simp [build,map_sum,t]

theorem solve : Solve := by
  intro W I V J _ _ Y D Q s C onto form u x
  have eval (w) (hw : w ∈ Y) :
      Q w ⬝ᵥ u = (D w ∘ s) ⬝ᵥ (fun i ↦ C i ⬝ᵥ u) := by
    simp only [dotProduct,form w hw,Function.comp_apply,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  constructor
  · intro h
    funext j
    obtain ⟨w,hw,eq⟩ := onto (Pi.single j 1)
    have test := (h w hw).trans (eval w hw)
    rw [eq,single_dotProduct,single_dotProduct,one_mul,one_mul] at test
    exact test
  rintro rfl w hw
  exact (eval w hw).symm

end GroupOptimization.GeneralDeltaIP.PathExchange
