import GeneralDeltaIP.FlowEquality.Arms
import GeneralDeltaIP.CriticalLift.Packing
import GeneralDeltaIP.IndependentSet.Results

/-! # Counting maximal regions with an internal edge -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset
open scoped Classical

variable {V I U : Type} {p d : ℕ} {f : I → Dart V}

theorem sparse_pack [Fintype V] (pack : (lift (Set.range f)).Pack univ p)
    (A : Finset U) (R : U → Finset V) (F : U → Finset U)
    (lim : ∀ i ∈ A, (F i).card ≤ d) (bad : ∀ i ∈ A, Negative f (R i))
    (dis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i ∉ F j → j ∉ F i → Disjoint (R i) (R j)) :
    A.card ≤ (p+1)*(2*d+1) := by
  by_contra! lt
  let e : Fin A.card ↪ U :=
    (A.equivFinOfCardEq rfl).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have ok (i) : e i ∈ A := ((A.equivFinOfCardEq rfl).symm i).property
  let T := fun i ↦ univ.filter fun j ↦ e j ∈ F (e i)
  have bound (i) : (T i).card ≤ d := by
    rw [← card_image_of_injective _ e.injective]
    exact (card_le_card (image_subset_iff.mpr fun j hj ↦ (mem_filter.mp hj).2)).trans
      (lim _ (ok i))
  obtain ⟨L,_,size,good⟩ := IndependentSet.select bound (p+1) univ (by simpa using lt.le)
  let l := (L.equivFinOfCardEq size).symm
  have miss (i j) (ne : i ≠ j) : e (l j) ∉ F (e (l i)) := fun t ↦
    good _ (l i).property _ (l j).property (fun h ↦ ne (l.injective (Subtype.ext h)))
      (mem_filter.mpr ⟨mem_univ _,t⟩)
  have no := negative_limit pack (p+1) (fun i ↦ R (e (l i))) (fun _ ↦ bad _ (ok _))
    (fun i j ne ↦ dis _ (ok _) _ (ok _)
      (fun h ↦ ne (l.injective (Subtype.ext (e.injective h)))) (miss _ _ ne.symm) (miss _ _ ne))
  omega

variable {X : Finset V} {S W : Finset (State V)}

private theorem count [Fintype V] (pack : (lift (Set.range f)).Pack univ p)
    (existsEdge : ∀ w ∈ W, ∃ x y, Edge (directed f) x y ∧
      regions f S X w x ∧ regions f S X w y) :
    (topDom (directed f) S (both X) W).card ≤ 7*(p+1) := by
  let T := topDom (directed f) S (both X) W
  have chooseArms (w) (m : w ∈ T) :
      ∃ A B, Negative f (sites (A ∪ B)) ∧
        (∃ x, Arm f S X W w x A) ∧ (∃ y, Arm f S X W w y B) := by
    obtain ⟨x,y,e,a,b⟩ := existsEdge w (mem_topDom.mp m).1
    obtain ⟨A,u⟩ := arm W a
    obtain ⟨B,v⟩ := arm W b
    exact ⟨A,B,obstruction u v e,⟨x,u⟩,⟨y,v⟩⟩
  choose! A B bad left right using chooseArms
  let hit := fun R ↦ T.filter fun j ↦ mate j ∉ R ∧ meetsOpposite f S X R j
  let root := fun i ↦ T.filter fun j ↦ regions f S X j (mate i)
  let F := fun i ↦ root i ∪ (hit (A i) ∪ hit (B i))
  have light {w x R} (a : Arm f S X W w x R) : (hit R).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ni,ti⟩ := mem_filter.mp hi
    obtain ⟨mj,nj,tj⟩ := mem_filter.mp hj
    exact a.unique i mi j mj ni nj ti tj
  have small (i) (m : i ∈ T) : (F i).card ≤ 3 := by
    have single : (root i).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨a,b⟩ := mem_filter.mp hu
      obtain ⟨c,d⟩ := mem_filter.mp hv
      exact topDom_unique a c b d
    obtain ⟨_,l⟩ := left i m
    obtain ⟨_,r⟩ := right i m
    exact (card_union_le _ _).trans (Nat.add_le_add single
      ((card_union_le _ _).trans (Nat.add_le_add (light l) (light r))))
  have dom (i) (m : i ∈ T) (x) (hx : x ∈ A i ∪ B i) : regions f S X i x := by
    obtain ⟨_,l⟩ := left i m
    obtain ⟨_,r⟩ := right i m
    exact (mem_union.mp hx).elim (l.dom x) (r.dom x)
  rw [Nat.mul_comm]
  refine sparse_pack pack T (fun i ↦ sites (A i ∪ B i)) F small bad ?_
  intro i mi j mj ne ni nj
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,e⟩ := mem_image.mp hj
  have diff : y ≠ x := fun eq ↦ ne (topDom_unique mi mj (dom i mi x hx) (eq ▸ dom j mj y hy))
  have mateEq : y = mate x := by
    obtain ⟨u,b⟩ := x
    obtain ⟨v,c⟩ := y
    change v = u at e
    subst v
    cases b <;> cases c <;> first | rfl | exact (diff rfl).elim
  have no : mate j ∉ A i ∪ B i :=
    fun h ↦ ni (mem_union_left _ (mem_filter.mpr ⟨mi,dom i mi _ h⟩))
  have opp : regions f S X j (mate x) := mateEq ▸ dom j mj y hy
  apply nj
  refine mem_union_right _ ?_
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_filter.mpr ⟨mj,mt (mem_union_left _) no,_,hx,opp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mj,mt (mem_union_right _) no,_,hx,opp⟩)

theorem dominatorGuard : DominatorGuard := by
  intro V I _ f S X p pack
  let W := univ.filter fun w ↦ ∃ x y, Edge (directed f) x y ∧
    regions f S X w x ∧ regions f S X w y
  let T := topDom (directed f) S (both X) W
  have size : T.card ≤ 7*(p+1) := count pack (fun _ m ↦ (mem_filter.mp m).2)
  refine ⟨sites T,card_image_le.trans size,?_⟩
  intro w x y edge hx hy access
  have mem : w ∈ W := mem_filter.mpr ⟨mem_univ _,x,y,edge,hx,hy⟩
  obtain ⟨b,hb,h⟩ := topDom_covers mem hx.root
  apply (h.trans hx).2
  apply access.shrink
  intro z hz
  rcases mem_insert.mp hz with rfl|a
  · exact in_both.mpr (mem_union_right _ (mem_image_of_mem _ hb))
  exact in_both.mpr (mem_union_left _ (in_both.mp a))

end GroupOptimization.GeneralDeltaIP.Flow.Equality
