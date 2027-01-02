import GroupOptimization.DeltaModularIP.Shared.Rings.Strip
import GroupOptimization.DeltaModularIP.Shared.Torso.Chosen

/-! # Reducing the two wall configurations to graph data -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph

variable {E V C M J I F : Type} {d m n l w t k : ℕ}
  {a b : E → V} {H : Set E} {A Z K S T B U : Set V} {x y : V}

open Scenery

def GridIn (G : Scene E V) (S : Set E) (k : ℕ) :=
  ∃ R : Grid.Vertex k → Set V, Model G.a G.b (G.graph ∩ S)
    (Interior.left : Grid.Edge k → Grid.Vertex k) Interior.right R

def WideCut (G : Scene E V) (S : Set E) (k : ℕ) :=
  GridIn G S k ∧ GridIn G Sᶜ k

def Levels (G : Scene E V) (N k : ℕ) :=
  ∃ S, WideCut G S k ∧ ∃ n ≥ N, Terrace.Placed (total G) S n

def Disk (a b : E → V) (H : Set E) (U : Set V) (N k : ℕ) :=
  ∀ {I : Type} [Fintype I] (F : Scene I V), Disjoint U F.rim →
    Agrees F.a F.b F.graph U a b H →
    ∃ S, WideCut F S k ∧ Rings.Placed (total F) S N

def Either (G : Scene E V) (o : V) (Z : Set V) (N k : ℕ) :=
  Levels G N k ∨
    ∃ U ⊆ Z, Clean G (ordinary G o) {o}ᶜ Z U ∧
      Disk Prod.fst Prod.snd (roads G.a G.b (ordinary G o) {o}ᶜ Z) U N k

def Config : Prop :=
  ∀ N k : ℕ, ∃ r : ℕ, ∀ {E V : Type} [Fintype E] [Fintype V] [Nontrivial V]
    {G : Scene E V} {o : V} {h : ℕ} {W : Drawing G.a G.b (ordinary G o) h} {p : Fin 4 → V},
    r < h → CompassData G o h W p → ∀ Z, Core G o p Z → Either G o Z N k

end GroupOptimization.DeltaModularIP.Shared.Torso

end

/-! # Incidences at clean retained vertices after replacing the selected regions -/

namespace GroupOptimization.DeltaModularIP.Shared.Torso

open WallGraph

private theorem road_iff {E V : Type} {a b : E → V} {H : Set E} {A Z : Set V} {x y : V} :
    Adj Prod.fst Prod.snd (roads a b H A Z) x y ↔ (x,y) ∈ roads a b H A Z := by
  refine ⟨?_,fun h ↦ ⟨(x,y),h,Or.inl ⟨rfl,rfl⟩⟩⟩
  rintro ⟨⟨i,j⟩,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h
  refine ⟨h.2.1,h.1,Ne.symm h.2.2.1,?_⟩
  rcases h.2.2.2 with adj | ⟨T,t,hi,hj⟩
  · exact Or.inl adj.flip
  exact Or.inr ⟨T,t,hj,hi⟩

theorem agree :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    open Scenery in
    ∀ {E V M : Type} (G : Scene E V) (H : Set E) (A Z U : Set V),
      H ⊆ G.graph → vertices G.a G.b H ⊆ A → U ⊆ Z → Clean G H A Z U →
      let S := chosen G.a G.b H A Z U
      ∀ (s : M → Selected G.a G.b H A Z U) (l r : M → V)
        (F : Scene (Flaps.Out S M) V),
      Flaps.Complete (boundary G.a G.b H A Z U) s l r → Flaps.Replaced G S l r F →
      Agrees F.a F.b F.graph U Prod.fst Prod.snd (roads G.a G.b H A Z) := by
  intro E V M G H A Z U sub inside uz clean S s l r F complete repl x hx y ne
  rw [road_iff,repl.first,repl.last,repl.graph]
  constructor
  · rintro ⟨e,⟨j,rfl⟩ | ⟨j,hj,rfl⟩,edge⟩
    · have left := (complete.ends j).1
      have right := (complete.ends j).2.1
      change Interior.join l r j x y at edge
      rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨left.1,right.1,ne,Or.inr ⟨(s j).val,(s j).property.1,left,right⟩⟩
      exact ⟨right.1,left.1,ne,Or.inr ⟨(s j).val,(s j).property.1,right,left⟩⟩
    change Interior.join G.a G.b j.val x y at edge
    have hH : j.val ∈ H := by
      by_contra out
      apply Set.disjoint_left.mp clean.1 hx
      refine Or.inr ?_
      rcases edge with ⟨h,_⟩ | ⟨_,h⟩
      · exact Or.inl ⟨j.val,⟨hj,out⟩,h⟩
      exact Or.inr ⟨j.val,⟨hj,out⟩,h⟩
    have adj : Adj G.a G.b H x y := ⟨j.val,hH,edge⟩
    refine ⟨uz hx,?_,ne,Or.inl adj⟩
    by_contra out
    have ya : y ∈ A := by
      apply inside
      rcases edge with ⟨_,h⟩ | ⟨h,_⟩
      · exact Or.inr ⟨j.val,hH,h⟩
      exact Or.inl ⟨j.val,hH,h⟩
    have single : Tied G.a G.b H {y} := by
      rintro _ _ _ rfl _ rfl
      rfl
    obtain ⟨T,t,base⟩ := (maximal G.a G.b H A Z).1 {y}
      (Set.singleton_subset_iff.mpr ⟨ya,out⟩) (Set.singleton_nonempty y) single
    have yt := base (Set.mem_singleton y)
    apply j.property
    refine ⟨hH,⟨T,t,x,⟨uz hx,y,yt,adj.flip⟩,hx⟩,?_⟩
    rcases edge with ⟨_,h⟩ | ⟨h,_⟩
    · exact Or.inr (h.symm ▸ yt)
    exact Or.inl (h.symm ▸ yt)
  rintro ⟨xz,yz,_,⟨e,he,edge⟩ | ⟨T,t,xf,yf⟩⟩
  · have untouched : e ∉ S := by
      rintro ⟨_,R,h⟩
      have az : G.a e ∈ Z ∧ G.b e ∈ Z := by
        rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨xz,yz⟩
        exact ⟨yz,xz⟩
      exact h.elim (fun h ↦ (R.property.1.inside h).2 az.1)
        (fun h ↦ (R.property.1.inside h).2 az.2)
    let j : ↥Sᶜ := ⟨e,untouched⟩
    exact ⟨Sum.inr j,Or.inr ⟨j,sub he,rfl⟩,edge⟩
  obtain ⟨j,_,pairEq⟩ := complete.all ⟨T,t,x,xf,hx⟩ x xf y yf ne
  refine ⟨Sum.inl j,Or.inl ⟨j,rfl⟩,?_⟩
  change (l j = x ∧ r j = y) ∨ (l j = y ∧ r j = x)
  have left : l j ∈ ({x,y} : Set V) := pairEq ▸ Set.mem_insert _ _
  have right : r j ∈ ({x,y} : Set V) := pairEq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have diff := (complete.ends j).2.2
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at left right
  grind

end GroupOptimization.DeltaModularIP.Shared.Torso
