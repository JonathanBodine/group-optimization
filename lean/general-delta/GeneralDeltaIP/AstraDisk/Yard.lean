import GeneralDeltaIP.AstraDisk.NoTwo
import GeneralDeltaIP.Paper3.WallRural
import GeneralDeltaIP.TerraceInduced.Results

/-! # A compass is connected and all its vertices occur in its edge set -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}
    {L : Set E} {A : Set V} {h : ℕ} {g : WallGraph.Drawing a b L h}

lemma stay (a b : E → V) (s : X ⊆ A) (k : Tied a b univ X) :
    Tied a b (insideEdges a b A) X := by
  intro f t
  refine k f ?_
  rintro x m y n ⟨e,_,edge⟩
  refine t x m y n ⟨e,?_,edge⟩
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨s m,s n⟩
  exact ⟨s n,s m⟩

structure Field (a b : E → V) (A : Set V) (p : Fin 4 → V) : Prop where
  corners : range p ⊆ A
  tied : Tied a b (insideEdges a b A) A
  all : vertices a b (insideEdges a b A) = A

lemma field (len : 3 ≤ h) (odd : h%2 = 1) (corners : ∀ i, endPoint g i (p i))
    (inj : Injective p) (sub : range g.nodes ⊆ A)
    (link : Tied a b univ (A \ outline g)) : Field a b A p := by
  have c : range p ⊆ A := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,_,e⟩ := corners i
    exact sub ⟨_,e⟩
  have tied := ((shortDrawingTied a b L h g len odd).2.more (subset_univ _))
  obtain ⟨x,m,l⟩ := (shortCoreTied a b L h g len odd).1
  have eq : range g.nodes ∪ (A \ outline g) = A := by
    refine Subset.antisymm (union_subset sub sdiff_subset) ?_
    intro y n
    by_cases k : y ∈ outline g
    · exact .inl (onWall g k)
    exact .inr ⟨n,k⟩
  have t := tied.merge link ⟨_,m,sub m,l⟩
  rw [eq] at t
  have k := stay a b Subset.rfl t
  refine ⟨c,k,Subset.antisymm ?_ ?_⟩
  · rintro _ (⟨_,e,rfl⟩|⟨_,e,rfl⟩)
    · exact e.1
    exact e.2
  exact (Terrace.spread _ _ _ _ k).resolve_left
    (fun l ↦ inj.ne (by decide : (0 : Fin 4) ≠ 1) (l (c (mem_range_self 0)) (c (mem_range_self 1))))

lemma Field.divides (f : Field a b A p) (t : E → Set V)
    (data : ∀ S ∈ t '' insideEdges a b A, let L := piece (insideEdges a b A) t S
      Flap.boundary a b (insideEdges a b A) (range p) L = S ∧ S.ncard ≤ 3 ∧
      Flap.Linked a b (insideEdges a b A) S (range p) ∧ Flap.Internal a b L S) :
    Divides a b (insideEdges a b A) (range p) t :=
  ⟨range_nonempty _,f.corners.trans f.all.ge,by rw [f.all]; exact f.tied,
    fun _ m ↦ (data _ m).1,fun _ m ↦ (data _ m).2.2.2⟩

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
