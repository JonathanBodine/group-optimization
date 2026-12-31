import GeneralDeltaChallenges.TransportSphere
import GeneralDeltaIP.Binary.Duality

/-! # Orthogonality of stars and the dimension count for dual graphs -/

namespace GroupOptimization.GeneralDeltaIP.Transport

open Matrix Module Binary Relations Clique WallGraph
open scoped Classical

variable {E I : Type}

private theorem expand_stars [Fintype I] (a b : E → I) (u : Bits I) :
    cuts a b u = ∑ i, u i • star a b i := by
  have eq : (∑ i, u i • (Pi.single i 1 : Bits I)) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg (cuts a b) eq.symm).trans (by simp only [map_sum,map_smul,star])

private theorem graph_count [Fintype I] (a b : E → I) :
    finrank (ZMod 2) (graph a b) + componentCount a b = Fintype.card I := by
  rw [graph,componentCount,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

theorem sphereDual : SphereDual := by
  intro E I J _ _ _ a b c d
  have left := graph_count a b
  have right := graph_count c d
  have tot : finrank (ZMod 2) (graph c d) + finrank (ZMod 2) (dual (graph c d)) =
      Fintype.card E := finrank_add_finrank_dual (graph c d)
  have size : Fintype.card E + componentCount a b + componentCount c d ≤
      Fintype.card I + Fintype.card J ↔
      finrank (ZMod 2) (dual (graph c d)) ≤ finrank (ZMod 2) (graph a b) := by omega
  constructor
  · rintro ⟨parity,count⟩
    refine Submodule.eq_of_le_of_finrank_le ?_ (size.mp count)
    rintro _ ⟨u,rfl⟩
    apply mem_dual.mpr
    rintro _ ⟨v,rfl⟩
    rw [dotProduct_comm,expand_stars a b,expand_stars c d,sum_dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    simp [smul_dotProduct,dotProduct_sum,dotProduct_smul,parity]
  intro eq
  refine ⟨fun i j ↦ ?_,size.mpr (by rw [eq])⟩
  have hj : star c d j ∈ graph c d := ⟨_,rfl⟩
  have hi : star a b i ∈ graph a b := ⟨_,rfl⟩
  rw [eq] at hi
  rw [dotProduct_comm]
  exact mem_dual.mp hi _ hj

end GroupOptimization.GeneralDeltaIP.Transport
