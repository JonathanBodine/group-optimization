import GeneralDeltaChallenges.OddPathPacking
import GeneralDeltaIP.RobustMarks.Remove
import GeneralDeltaIP.BalancePorts.Trace

/-! # Counting exposed states

At each site represented in R, adding the missing mates of its exposed
states completes the two states of that site. In particular, every odd
part has an exposed state, which stays exposed in the residual set if
the part is closed under the matching edges.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.BarrierCount

open Finset DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph (State V)} {R T : Finset (State V)}

theorem count (R : Finset (State V)) :
    (sites R).card * 2 = R.card + (exposed R).card := by
  have eq : both (sites R) = R ∪ (exposed R).image mate := by
    ext x
    rw [in_both,mem_union]
    constructor
    · intro hit
      by_cases mem : x ∈ R
      · exact .inl mem
      obtain ⟨y,hy,same⟩ := mem_image.mp hit
      have eq := (mate_cases same.symm).resolve_left (fun e ↦ mem (e.symm ▸ hy))
      exact .inr (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq ▸ mem⟩,eq.symm⟩)
    rintro (mem | hit)
    · exact mem_image_of_mem _ mem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩
  have off : Disjoint R ((exposed R).image mate) := by
    apply disjoint_left.mpr
    intro x hx hit
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    exact (mem_filter.mp hy).2 hx
  have h := congrArg Finset.card eq
  rw [card_union_of_disjoint off,BalancePorts.port_size] at h
  simpa [both] using h

theorem odd_part (odd : Odd T.card) (sub : T ⊆ R)
    (closed : ∀ x ∈ T, ∀ y ∈ R, Edge D x y → y ∈ T) :
    ∃ x ∈ T, x ∈ exposed R := by
  have pos : 0 < (exposed T).card := by
    obtain ⟨k,hk⟩ := odd
    have := count T
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨mem,out⟩ := mem_filter.mp hx
  exact ⟨x,mem,mem_filter.mpr ⟨sub mem,fun hit ↦ out (closed x mem _ hit (.inl rfl))⟩⟩

theorem stay (closed : ∀ x ∈ T, ∀ y ∈ R, Edge D x y → y ∈ T) {x z : State V}
    (mem : x ∈ T) (path : Relation.ReflTransGen (fun a b ↦ Edge D a b ∧ b ∈ R) x z) :
    z ∈ T := by
  induction path with
  | refl => exact mem
  | tail _ step ih => exact closed _ ih _ step.2 step.1

end GroupOptimization.GeneralDeltaIP.Flow.BarrierCount
