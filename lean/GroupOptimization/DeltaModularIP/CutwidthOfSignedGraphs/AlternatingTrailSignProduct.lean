import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

omit [Fintype V] [Fintype E] in
private theorem alternatingTrailSignProduct_aux_interval (H : SignedGraph V E)
    (τ : AlternatingClosedTrail H) (i j : Fin τ.n) (hij : i ≤ j) :
    (∏ t ∈ Finset.Ioc i j, H.σ (τ.e t)) = τ.d i * τ.d j := by
  by_cases he : i = j
  · subst j
    simp
  let k : Fin τ.n := ⟨j.val - 1, by omega⟩
  have hk : k.val + 1 = j.val := by dsimp [k]; omega
  have hs := τ.step k
  dsimp only at hs
  rw [alternatingTrailSignProduct_aux_next hk] at hs
  have edge : H.σ (τ.e j) = τ.d k * τ.d j := by
    simp only [SignedGraph.CoverArc, SignedGraph.mate, Prod.mk.injEq] at hs
    rcases hs with ⟨⟨_, h⟩, _, h'⟩ | ⟨⟨_, h⟩, _, h'⟩ <;>
      simp [SignedGraph.σ, h, h', mul_comm]
  have hset : Ioc i j = insert j (Ioc i k) := by
    ext x
    simp only [mem_insert, mem_Ioc]
    omega
  rw [hset, prod_insert (by simp; omega), edge,
    alternatingTrailSignProduct_aux_interval H τ i k (by omega)]
  rw [mul_comm (τ.d k), mul_assoc, mul_left_comm (τ.d k), Int.units_mul_self, mul_one, mul_comm]
termination_by j.val
decreasing_by omega

/-- Equation (L.1), product of edge signs on an alternating closed trail.
Multiplying the signs of edges i + 1 through j gives dᵢdⱼ. -/
theorem alternatingTrailSignProduct (H : SignedGraph V E) (hH : Loopless H)
    (τ : AlternatingClosedTrail H) (i j : Fin τ.n) (hij : i < j) :
    (∏ t ∈ Finset.Ioc i j, H.σ (τ.e t)) = τ.d i * τ.d j := by
  exact alternatingTrailSignProduct_aux_interval H τ i j hij.le

end GroupOptimization.DeltaModularIP
end
