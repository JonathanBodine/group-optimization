import GeneralDeltaIP.CriticalLift.Sites
import GeneralDeltaIP.CriticalLift.Reverse
import Mathlib.Data.Fintype.Powerset

/-! # Maximal cyclic components of the lift

Maximize among strong live sets. An intersecting strong live set
can be absorbed by a union. An intersection of physical projections
therefore gives containment after at most one mate reversal.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Critical

open Finset Packing BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {H : Finset V} {S T : Finset (State V)}

structure Block (f : I → Dart V) (H : Finset V) (S : Finset (State V)) : Prop where
  sub : sites S ⊆ H
  live : Live (directed f) S
  strong : SimpleIsStronglyConnectedSet (directed f) S
  absorb : ∀ T, sites T ⊆ H → SimpleIsStronglyConnectedSet (directed f) T →
    Live (directed f) T → ¬ Disjoint S T → T ⊆ S

theorem maximal [Fintype V] (sub : sites T ⊆ H) (live : Live (directed f) T) :
    ∃ S, Block f H S := by
  let C := univ.filter fun S ↦ sites S ⊆ H ∧ Live (directed f) S ∧
    SimpleIsStronglyConnectedSet (directed f) S
  obtain ⟨A, ha, la, sa⟩ := strong_core live
  have mem : A ∈ C := mem_filter.mpr ⟨mem_univ _, (sites_mono ha).trans sub, la, sa⟩
  obtain ⟨S, hs, best⟩ := C.exists_max_image card ⟨A, mem⟩
  obtain ⟨inside, ls, ss⟩ := (mem_filter.mp hs).2
  refine ⟨S, inside, ls, ss, ?_⟩
  intro U hu su lu meet
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp meet
  have strong := strong_union ss su ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
  have both : Live (directed f) (S ∪ U) := by
    refine ⟨strong.1, fun v hv ↦ ?_⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨w, hw, e⟩ := ls.2 v h
      exact ⟨w, mem_union_left _ hw, e⟩
    obtain ⟨w, hw, e⟩ := lu.2 v h
    exact ⟨w, mem_union_right _ hw, e⟩
  have incl := sites_sub.mpr (union_subset (sites_sub.mp inside) (sites_sub.mp hu))
  have inC : S ∪ U ∈ C := mem_filter.mpr ⟨mem_univ _, incl, both, strong⟩
  have eq := eq_of_subset_of_card_le subset_union_left (best _ inC)
  exact subset_union_right.trans eq.ge

theorem sites_reverse (S : Finset (State V)) : sites (S.image mate) = sites S := by
  rw [sites, sites, image_image]
  rfl

private theorem alternatives (x y : State V) (same : x.1 = y.1) : x = y ∨ x = mate y := by
  obtain ⟨u, b⟩ := x
  obtain ⟨v, c⟩ := y
  change u = v at same
  subst v
  cases b <;> cases c <;> simp [mate]

theorem Block.orient (block : Block f H S) (sub : sites T ⊆ H)
    (strong : SimpleIsStronglyConnectedSet (directed f) T) (live : Live (directed f) T)
    (meet : ¬ Disjoint (sites S) (sites T)) : T ⊆ S ∨ T.image mate ⊆ S := by
  obtain ⟨v, hs, ht⟩ := not_disjoint_iff.mp meet
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨y, hy, same⟩ := mem_image.mp ht
  rcases alternatives x y same.symm with rfl | eq
  · exact Or.inl (block.absorb T sub strong live (not_disjoint_iff.mpr ⟨_, hx, hy⟩))
  right
  apply block.absorb _ (by rwa [sites_reverse]) (mate_strong strong) (mate_live strong live)
  exact not_disjoint_iff.mpr ⟨x, hx, mem_image.mpr ⟨y, hy, eq.symm⟩⟩

theorem Block.stable (block : Block f H S) (bad : ¬ Sheet S) : ∀ x ∈ S, mate x ∈ S := by
  unfold Sheet at bad
  push Not at bad
  obtain ⟨x, hx, hm⟩ := bad
  have inside : sites (S.image mate) ⊆ H := by rw [sites_reverse]; exact block.sub
  have incl := block.absorb _ inside (mate_strong block.strong) (mate_live block.strong block.live)
    (not_disjoint_iff.mpr ⟨_, hm, mem_image_of_mem mate hx⟩)
  exact fun _ h ↦ incl (mem_image_of_mem mate h)

end GroupOptimization.GeneralDeltaIP.Flow.Critical
