import GeneralDeltaChallenges.CliqueScalar
import GeneralDeltaIP.CliqueTogether.Results
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.CellOrder.Parity

/-! # Even readings on at most three contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Relations Block
open scoped Classical

theorem contactPairs : ContactPairs := by
  intro E M _ _ A S comp f X even small
  have supp : Pair.Supported (X.map f) (contacts X f) :=
    fun y hy _ nz ↦ ⟨y,hy,nz⟩
  have light (x : Bits E) (hx : x ∈ X) : wt (f x) ≤ 2 := by
    have le := (Set.ncard_le_ncard (supp (f x) (Submodule.mem_map_of_mem hx))).trans small
    rw [wt,← Nat.card_coe_set_eq]
    exact Pair.support_le_two (even x hx) (by rwa [Nat.card_coe_set_eq])
  refine ⟨?_,?_,?_⟩
  · have parity : ∀ y ∈ X.map f, ∑ i, y i = 0 := by
      rintro _ ⟨x,hx,rfl⟩
      exact even x hx
    refine (supp.finrank_even_le parity).trans ?_
    rw [Nat.card_coe_set_eq]
    exact Nat.sub_le_iff_le_add.mpr small
  · intro x hx nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨i,ne,eq⟩ := light_pair (even x hx) (light x hx) hj
    have inside := supp (f x) (Submodule.mem_map_of_mem hx)
    rw [eq,support_pair ne] at inside
    exact ⟨i,inside (.inl rfl),j,inside (.inr rfl),ne,eq⟩
  rintro i ⟨_,⟨u,hu,rfl⟩,hi⟩ j ⟨_,⟨v,hv,rfl⟩,hj⟩ ne
  obtain ⟨x,hx,left,right⟩ := together A S comp ((LinearMap.proj i).comp f)
    ((LinearMap.proj j).comp f) ⟨u,hu,hi⟩ ⟨v,hv,hj⟩
  change f x j ≠ 0 at right
  obtain ⟨a,_,eq⟩ := light_pair (even x hx.1) (light x hx.1) right
  have hit : i ∈ support (f x) := left
  rw [eq,mem_pair] at hit
  have same : i = a := hit.elim And.left (fun h ↦ (ne h.1).elim)
  exact ⟨x,hx,by rw [same,eq]⟩

end GroupOptimization.GeneralDeltaIP.Clique
