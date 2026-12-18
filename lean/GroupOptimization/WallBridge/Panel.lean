module

public import GroupOptimization.WallBridge.Crossing
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Flexible clusters by disjoint access to crossing paths

A row of inputs and a row of outputs have their own disjoint access
paths. For each pair of indices it suffices to provide w disjoint
crossings. Different pairs need not choose the same crossing family.
-/

namespace GroupOptimization.WallBridge

open DirectedPaths Finset
open scoped Classical

variable {V : Type*} {D : Digraph V} {w : ℕ}

@[expose] public def withinSet (D : Digraph V) (A : Set V) : Digraph V :=
  ⟨fun x y ↦ D.Adj x y ∧ x ∈ A ∧ y ∈ A⟩

/-- The relation remembers membership of both endpoints even at length zero. -/
@[expose] public def Through (D : Digraph V) (A : Set V) (x y : V) : Prop :=
  x ∈ A ∧ Relation.ReflTransGen (withinSet D A).Adj x y

namespace Through

variable {A B : Set V} {x y z : V}

public theorem refl (hx : x ∈ A) : Through D A x x := ⟨hx,.refl⟩

public theorem trans (a : Through D A x y) (b : Through D A y z) : Through D A x z :=
  ⟨a.1,a.2.trans b.2⟩

public theorem mono (a : Through D A x y) (h : A ⊆ B) : Through D B x y :=
  ⟨h a.1,Relation.ReflTransGen.mono (r := (withinSet D A).Adj)
    (fun _ _ e ↦ ⟨e.1,h e.2.1,h e.2.2⟩) x y a.2⟩

public theorem path (P : DirPath D) (h : ∀ v ∈ P.verts, v ∈ A) : Through D A P.start P.finish := by
  have ch : P.verts.IsChain (withinSet D A).Adj :=
    P.chain.imp_of_mem_imp (fun _ _ hx hy e ↦ ⟨e,h _ hx,h _ hy⟩)
  exact ⟨h _ (List.head_mem _),ch.induction
    (Relation.ReflTransGen (withinSet D A).Adj P.start) _
      (fun _ _ e hx ↦ hx.tail e) (fun _ ↦ .refl) _ (List.getLast_mem _)⟩

public theorem avoids {X : Finset V} (a : Through D A x y)
    (h : A ⊆ B) (hh : ∀ v ∈ A, v ∉ X) :
    WalkAvoiding (withinSet D B) x y X :=
  RootedWall.avoid_iff.mpr ⟨hh _ a.1,Relation.ReflTransGen.mono (r := (withinSet D A).Adj)
    (fun _ _ e ↦ ⟨⟨e.1,h e.2.1,h e.2.2⟩,hh _ e.2.1,hh _ e.2.2⟩) x y a.2⟩

end Through

/-- Each possible input-output pair gets w crossings. Access to each
end is protected separately by disjointness within that family. -/
public structure Panel (D : Digraph V) (w : ℕ) where
  area : Set V
  src : Fin w ↪ V
  dst : Fin w ↪ V
  entering : Fin w → Set V
  leaving : Fin w → Set V
  left : ∀ i, entering i ⊆ area
  right : ∀ i, leaving i ⊆ area
  first : ∀ i, src i ∈ entering i
  last : ∀ i, dst i ∈ leaving i
  diff : ∀ i j, src i ≠ dst j
  disjointIn : Pairwise fun i j ↦ Disjoint (entering i) (entering j)
  disjointOut : Pairwise fun i j ↦ Disjoint (leaving i) (leaving j)
  crossing : ∀ i j, ∃ R : Fin w → Set V,
    (∀ a, R a ⊆ area) ∧ (Pairwise fun a b ↦ Disjoint (R a) (R b)) ∧
      ∀ a, Through D (entering i ∪ R a ∪ leaving j) (src i) (dst j)

namespace Panel

variable [DecidableEq V] [Fintype V] (P : Panel D w)

omit [Fintype V] in
private theorem choose_end {X Y : Finset V} {f : Fin w ↪ V} {S : Fin w → Set V}
    (h : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hy : Y ⊆ univ.image f) (hx : X.card < Y.card) :
    ∃ i, f i ∈ Y ∧ ∀ v ∈ S i, v ∉ X := by
  let I := univ.filter fun i ↦ f i ∈ Y
  have hs : Y ⊆ I.image f := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hy hv)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
  obtain ⟨i,hi,hh⟩ := survive S h (hx.trans_le ((card_le_card hs).trans card_image_le))
  exact ⟨i,(mem_filter.mp hi).2,hh⟩

@[expose] public def cluster : VertexCluster D w where
  nodes := P.area
  graph := withinSet D P.area
  sub _ _ h := ⟨h.2.1,h.2.2,h.1⟩
  inputs := univ.image P.src
  outputs := univ.image P.dst
  incoming v hv := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact P.left _ (P.first _)
  outgoing v hv := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact P.right _ (P.last _)
  apart := by
    rw [disjoint_left]
    rintro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hw
    exact P.diff i j he.symm
  left := by rw [card_image_of_injective _ P.src.injective,card_univ,Fintype.card_fin]
  right := by rw [card_image_of_injective _ P.dst.injective,card_univ,Fintype.card_fin]
  linked I O hi ho hc := by
    suffices ∃ L : Linkage (withinSet D P.area) I.card, L.starts ⊆ I ∧ L.ends ⊆ O by
      obtain ⟨L,hl,hr⟩ := this
      exact ⟨L,eq_of_subset_of_card_le hl (by simp),eq_of_subset_of_card_le hr (by simp [hc])⟩
    apply (setMenger ..).mpr
    intro X hx
    obtain ⟨i,hi',hs⟩ := choose_end P.disjointIn hi hx
    obtain ⟨j,ho',ht⟩ := choose_end P.disjointOut ho (hx.trans_eq hc)
    obtain ⟨R,hr,hd,hp⟩ := P.crossing i j
    have hw : X.card < (univ : Finset (Fin w)).card :=
      hx.trans_le ((card_le_card hi).trans card_image_le)
    obtain ⟨a,_,ha⟩ := survive R hd hw
    refine ⟨P.src i,hi',P.dst j,ho',(hp a).avoids
      (Set.union_subset (Set.union_subset (P.left i) (hr a)) (P.right j)) ?_⟩
    rintro v ((h|h)|h)
    · exact hs _ h
    · exact ha _ h
    exact ht _ h

end Panel
end GroupOptimization.WallBridge
