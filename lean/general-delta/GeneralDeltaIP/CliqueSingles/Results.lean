import GeneralDeltaChallenges.CliqueSpanning
import GeneralDeltaChallenges.RelationGroups
import GeneralDeltaIP.Binary.Duality

/-! # Singleton cells for a graphical comparison space

The vertex map adds the two endpoint units of each selected edge.
Its kernel is perpendicular to the cuts, and every individual edge
has a public reading supported on at most two vertices.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Binary Finset Function
open scoped Classical

theorem singletons : Singletons := by
  rintro E _ U W Q b le cost ⟨V,iv,a,c,rfl⟩
  let f : Bits E →ₗ[ZMod 2] Bits V :=
    ∑ i, (LinearMap.proj i : Bits E →ₗ[ZMod 2] ZMod 2).smulRight (pair (a i) (c i))
  have apply (x : Bits E) : f x = ∑ i, x i • pair (a i) (c i) := by
    simp [f,LinearMap.sum_apply]
  have dot (x : Bits E) (u : Bits V) : u ⬝ᵥ f x = cuts a c u ⬝ᵥ x := by
    rw [apply,dotProduct_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul,smul_eq_mul,pair,dotProduct_add,dotProduct_single,
      dotProduct_single,mul_one,mul_one,mul_comm]
    rfl
  refine ⟨E,V,inferInstance,iv,id,⊤,_,f,le,cost,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [top_inf_eq]
    ext x
    rw [mem_dual,LinearMap.mem_ker]
    constructor
    · intro h
      funext v
      have zero := h _ ⟨Pi.single v 1,rfl⟩
      rw [← dot,single_dotProduct,one_mul] at zero
      exact zero
    rintro zero _ ⟨u,rfl⟩
    rw [← dot,zero,dotProduct_zero]
  · exact fun _ _ _ ↦ Submodule.mem_top
  · intro x _
    have zero : cuts a c 1 = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero (1 : ZMod 2)
    have eq := dot x 1
    rw [zero,zero_dotProduct] at eq
    simpa [dotProduct] using eq
  · intro i
    refine ⟨{a i,c i},?_,?_⟩
    · rw [Nat.card_coe_set_eq]
      by_cases h : a i = c i
      · simp [h]
      rw [Set.ncard_pair h]
      decide
    intro x _ sub
    rw [apply,sum_eq_single_of_mem i (mem_univ _)]
    · intro v hv
      by_contra off
      have ha : v ≠ a i := fun eq ↦ off (.inl eq)
      have hc : v ≠ c i := fun eq ↦ off (.inr eq)
      exact hv (by simp [pair,ha,hc])
    intro j _ ne
    have zero : x j = 0 := not_ne_iff.mp fun h ↦ ne (sub h)
    rw [zero,zero_smul]
  intro i
  rw [Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard (show Q ∩ id ⁻¹' {i} ⊆ {i} from Set.inter_subset_right)).trans_eq
    (Set.ncard_singleton _)

end GroupOptimization.GeneralDeltaIP.Clique
