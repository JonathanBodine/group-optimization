import GeneralDeltaChallenges.FocusList
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.CliqueVertices.Results
import GeneralDeltaIP.CliqueScalarGraph.Basic

/-! # Potentials for the elementary tests of a pair map -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Matrix Relations
open scoped Classical

variable {E V : Type} [Fintype V] {A : Space E} {g : Bits E →ₗ[ZMod 2] Bits V}

/-- The extra vertex allows a zero test to be a loop even when the original
vertex set is empty. -/
private theorem endpoints (mapping : Pair.Mapping A g) (z : ListIndex A) :
    ∃ a b : Option V, ∀ y : Bits (Option V), g z.val ⬝ᵥ (y ∘ some) = y a + y b := by
  by_cases zero : g z.val = 0
  · refine ⟨none,none,fun y ↦ ?_⟩
    rw [zero,zero_dotProduct]
    exact (by decide : ∀ t : ZMod 2, 0 = t + t) _
  obtain ⟨v,_⟩ := Function.ne_iff.mp zero
  let : Nonempty V := ⟨v⟩
  have small : wt (g z.val) ≤ 2 := by
    rw [wt,← Nat.card_coe_set_eq]
    exact mapping.2 _ z.property
  obtain ⟨a,b,eq⟩ := Clique.Vertices.as_pair (mapping.1 _ z.property.1) small
  refine ⟨some a,some b,fun y ↦ ?_⟩
  rw [eq,Clique.ScalarChoices.pair_dot]
  rfl

theorem testGraph : TestGraph := by
  intro E V _ _ A g mapping
  choose a b read using endpoints mapping
  refine ⟨Option V,inferInstance,a,b,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    let l := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (hz : z ∈ A) (zero : g z = 0) : l z = 0 :=
      (dotProduct_comm x z).trans (mem_dual.mp hx z ⟨hz,LinearMap.mem_ker.mpr zero⟩)
    obtain ⟨y,hy⟩ := Clique.Scalar.potential kill
    let p : Bits (Option V) := fun i ↦ i.elim 0 y
    refine ⟨p,?_⟩
    funext z
    change p (a z) + p (b z) = z.val ⬝ᵥ x
    rw [← read z p,dotProduct_comm z.val x]
    exact (hy _ z.property.1).symm
  rintro _ ⟨y,rfl⟩
  let l := (dotProductBilin (ZMod 2) (ZMod 2) (y ∘ some)).comp g
  have kill (z) (_ : z ∈ A) (zero : (LinearMap.id : Bits E →ₗ[ZMod 2] Bits E) z = 0) :
      l z = 0 := by
    change z = 0 at zero
    rw [zero,map_zero]
  obtain ⟨x,hx⟩ := Clique.Scalar.potential kill
  have eq (z) (hz : z ∈ A) : z ⬝ᵥ x = g z ⬝ᵥ (y ∘ some) :=
    (hx z hz).symm.trans (dotProduct_comm _ _)
  refine ⟨x,mem_dual.mpr ?_,?_⟩
  · rintro z ⟨hz,hk⟩
    rw [eq z hz,LinearMap.mem_ker.mp hk,zero_dotProduct]
  funext z
  exact (eq z.val z.property.1).trans (read z y)

end GroupOptimization.GeneralDeltaIP.Focus
