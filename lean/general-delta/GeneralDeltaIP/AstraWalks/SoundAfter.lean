import GeneralDeltaIP.AstraWalks.RegionCover
import GeneralDeltaIP.AstraWalks.ExpandedDom

/-! # Two small deletions make every reachable link independent -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable {S Z D : Finset (Place V I P)} {w u v : Place V I P}
  {ξ : ℕ} {e : Link f p} {A B : Finset (Place V I P)}

variable [Fintype V] [Fintype I] [Fintype P]

theorem sound_after (pack : FewCycles f q)
    {Ξ : Submodule (FieldOf f p) (P → FieldOf f p)}
    (dim : Module.finrank (FieldOf f p) Ξ ≤ ξ) :
    ∃ (R : Finset (I ⊕ P)) (X : Finset V), R.card ≤ linkLimit ξ q ∧ X.card ≤ 7*q ∧
      ∀ e, Disjoint (extra f p e) X →
        Access (directed (dirs f p)) (sources I P) (both R) (leftEnd (dirs f p) e) →
        Access (directed (dirs f p)) (sources I P) (both R) (rightEnd (dirs f p) e) →
          sound f p Ξ e := by
  obtain ⟨O,o,cut⟩ := physical_dom pack dim
  let S := nodes V (sources I P)
  let Z := nodes V (both O)
  let D := nodes V (univ : Finset (Node I P))
  obtain ⟨H,X,h,s,t⟩ := region_cover pack p S Z D (dual_nodes O)
  let R := O ∪ H.image Prod.fst
  have sub : both O ⊆ both R :=
    fun _ m ↦ in_both.mpr (mem_union_left _ (in_both.mp m))
  refine ⟨R,X,(card_union_le _ _).trans (Nat.add_le_add o (card_image_le.trans h)),s,?_⟩
  intro e d a b
  by_contra n
  obtain ⟨w,m,k⟩ := cut e n (a.shrink sub) (b.shrink sub)
  have l := lifted_region m
  have r := lifted_region k
  obtain ⟨y,u,v⟩ := topDom_covers (W := D) (node_mem.mpr (mem_univ w)) (Dom.root l)
  obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_topDom.mp u).1
  have j := v.trans l
  have e' := (t z e ⟨u,j,v.trans r⟩).resolve_right (not_not.mpr d)
  apply j.2
  apply ((access_iff _ _).mpr a).shrink
  intro i g
  rcases mem_insert.mp g with rfl|g
  · exact node_mem.mpr (in_both.mpr (mem_union_right _ (mem_image_of_mem _ e')))
  obtain ⟨x,w,rfl⟩ := mem_image.mp g
  exact node_mem.mpr (sub w)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports