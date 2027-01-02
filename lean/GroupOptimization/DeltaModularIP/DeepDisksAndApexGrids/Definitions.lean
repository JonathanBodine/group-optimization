import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Appendix D.8. Deep disks and apex grids

The compass and the node graph are multigraphs. Their vertices have the same labels, so a
node on a path of the compass is literally a vertex of the node graph. Drawings use the
complex plane and its one-point compactification.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

lemma GridPathFacts.along {G : Graph α β} (P : GraphPath G) (F : α → Prop)
    (start : F P.first)
    (step : ∀ i : Fin P.length, F (P.vertex i.castSucc) → F (P.vertex i.succ)) :
    ∀ i, F (P.vertex i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact start
  | succ i ih => exact step i ih

open Relation (ReflTransGen)

lemma flapsAndNodes_aux_walk {G : Graph α β} (P : GraphPath G) :
    ReflTransGen G.Adj P.first P.last :=
  GridPathFacts.along P (ReflTransGen G.Adj P.first) .refl
    (fun i h ↦ h.tail (P.follows i).adj) (Fin.last _)

lemma GridPathFacts.rev {G : Graph α β} {x y} (h : ReflTransGen G.Adj x y) :
    ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

def flapsAndNodes_aux_trivial {G : Graph α β} (x) (hx : x ∈ G.vertexSet) :
    GraphPath G where
  length := 0
  vertex := ⟨fun _ ↦ x, by intro i j _; omega⟩
  edge := Fin.elim0
  mem := fun _ ↦ hx
  follows := fun i ↦ Fin.elim0 i

def flapsAndNodes_aux_take {G : Graph α β} (P : GraphPath G) (i : Fin (P.length+1)) :
    GraphPath G where
  length := i.val
  vertex := (Fin.castLEEmb i.isLt).trans P.vertex
  edge := fun j ↦ P.edge (j.castLE (Nat.le_of_lt_succ i.isLt))
  mem := fun j ↦ P.mem (j.castLE i.isLt)
  follows := fun j ↦ P.follows (j.castLE (Nat.le_of_lt_succ i.isLt))

lemma flapsAndNodes_aux_extend {G : Graph α β} (P : GraphPath G) {y}
    (adj : G.Adj P.last y) :
    ∃ T : GraphPath G, T.first = P.first ∧ T.last = y ∧ T.length ≤ P.length + 1 := by
  by_cases hy : y ∈ Set.range P.vertex
  · obtain ⟨i, rfl⟩ := hy
    exact ⟨flapsAndNodes_aux_take P i, rfl, rfl, i.isLt.le⟩
  obtain ⟨e, he⟩ := adj
  let T : GraphPath G := {
    length := P.length + 1
    vertex := Fin.Embedding.snoc P.vertex hy
    edge := Fin.snoc P.edge e
    mem := by
      intro j
      cases j using Fin.lastCases with
      | last => rw [Fin.Embedding.snoc_last]; exact he.right_mem
      | cast j => rw [Fin.Embedding.snoc_castSucc]; exact P.mem j
    follows := by
      intro j
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.Embedding.snoc_castSucc, Fin.succ_last, Fin.Embedding.snoc_last]
        exact he
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.Embedding.snoc_castSucc, Fin.succ_castSucc,
          Fin.Embedding.snoc_castSucc]
        exact P.follows j }
  exact ⟨T, Fin.Embedding.snoc_castSucc (x := P.vertex) (ha := hy) (i := 0),
    Fin.Embedding.snoc_last (x := P.vertex) (ha := hy), le_rfl⟩

lemma GridPathFacts.path {G : Graph α β} {x y} (hx : x ∈ G.vertexSet)
    (h : ReflTransGen G.Adj x y) : ∃ P : GraphPath G, P.first = x ∧ P.last = y := by
  induction h with
  | refl => exact ⟨flapsAndNodes_aux_trivial x hx, rfl, rfl⟩
  | tail _ h ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨T, c, d, _⟩ := flapsAndNodes_aux_extend P (b.symm ▸ h)
    exact ⟨T, c.trans a, d⟩

lemma flapsAndNodes_aux_mono {G X : Graph α β} (hX : X ≤ G) {x y}
    (h : ReflTransGen X.Adj x y) : ReflTransGen G.Adj x y :=
  Relation.ReflTransGen.mono (fun _ _ a ↦ Graph.Adj.mono hX a) _ _ h

lemma flapsAndNodes_aux_connect {G : Graph α β} (c : Connected G)
    {x y} (hx : x ∈ G.vertexSet) (hy : y ∈ G.vertexSet) : ReflTransGen G.Adj x y := by
  obtain ⟨P, rfl, rfl⟩ := c.2 _ hx _ hy
  exact flapsAndNodes_aux_walk P

private lemma flapsAndNodes_aux_horizontal {G : Graph α β} (H : Wall G) (x z y : ℕ)
    (hx : (x,y) ∈ wallPoints H.h) (hz : (z,y) ∈ wallPoints H.h) :
    ReflTransGen G.Adj (H.point (x,y)) (H.point (z,y)) := by
  wlog le : x ≤ z generalizing x z
  · exact GridPathFacts.rev (this z x hz hx (by omega))
  induction z, le using Nat.le_induction with
  | base => exact .refl
  | succ z le ih =>
    have mid : (z,y) ∈ wallPoints H.h := by
      simp [wallPoints, Prod.ext_iff] at hx hz ⊢
      omega
    let e : WallEdge H.h := ⟨(z,y), (z+1,y), mid, hz, .inl rfl⟩
    refine (ih mid).trans ?_
    simpa only [(H.ends e).1, (H.ends e).2] using flapsAndNodes_aux_walk (H.path e)

lemma flapsAndNodes_aux_compass (R : RuralCompass α β ι) :
    Connected R.K ∧ Set.range R.H.corner ⊆ R.K.vertexSet ∧
      ∀ p ∈ wallPoints R.H.h, R.H.point p ∈ R.K.vertexSet := by
  let H := R.H
  have height : 2 ≤ H.h := H.height
  have pts (y) (hy : y ≤ H.h) : (2,y) ∈ wallPoints H.h ∧ (3,y) ∈ wallPoints H.h := by
    simp [wallPoints, Prod.ext_iff]
    omega
  have row (y) (hy : y ≤ H.h) : ReflTransGen R.K.Adj (H.point (2,0)) (H.point (2,y)) := by
    induction y with
    | zero => exact .refl
    | succ y ih =>
      obtain ⟨x, hx, odd⟩ : ∃ x : ℕ, (x = 2 ∨ x = 3) ∧ Odd (x+y) := by
        by_cases h : y % 2 = 0
        · exact ⟨3, Or.inr rfl, ⟨y/2+1, by omega⟩⟩
        exact ⟨2, Or.inl rfl, ⟨y/2+1, by omega⟩⟩
      have sub (k) (hk : k ≤ H.h) : (x,k) ∈ wallPoints H.h := by
        rcases hx with rfl | rfl
        · exact (pts k hk).1
        exact (pts k hk).2
      have yl := Nat.le_of_succ_le hy
      let e : WallEdge H.h := ⟨(x,y), (x,y+1), sub y yl, sub _ hy, .inr ⟨rfl, odd⟩⟩
      have walk := flapsAndNodes_aux_walk (H.path e)
      rw [(H.ends e).1, (H.ends e).2] at walk
      exact (((ih yl).trans (flapsAndNodes_aux_horizontal H 2 x y (pts y yl).1
        (sub y yl))).trans walk).trans (flapsAndNodes_aux_horizontal H x 2 _ (sub _ hy) (pts _ hy).1)
  have point (p) (hp : p ∈ wallPoints H.h) :
      ReflTransGen R.K.Adj (H.point (2,0)) (H.point p) :=
    (row p.2 hp.2.1).trans (flapsAndNodes_aux_horizontal H 2 p.1 p.2 (pts _ hp.2.1).1 hp)
  let base : WallEdge H.h := ⟨(2,0), (3,0), (pts 0 (by omega)).1, (pts 0 (by omega)).2, .inl rfl⟩
  have root : H.point (2,0) ∈ R.K.vertexSet := (H.ends base).1 ▸ (H.path base).mem 0
  have mem (p) (hp : p ∈ wallPoints H.h) : H.point p ∈ R.K.vertexSet := by
    obtain ⟨P, _, e⟩ := GridPathFacts.path root (point p hp)
    exact e ▸ P.mem (Fin.last _)
  have inner : H.point (2,1) ∈ (R.K.deleteVerts H.C).vertexSet := by
    have h := (pts 1 (by omega)).1
    refine ⟨mem _ h, ?_⟩
    intro hc
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hc
    obtain ⟨per, he⟩ := Set.mem_iUnion.mp he
    have endpt : H.point (2,1) ∈ ({(H.path e).first, (H.path e).last} : Set α) := by
      by_contra ne
      exact Set.disjoint_left.mp (H.internal e) ⟨he, ne⟩ ⟨_, h, rfl⟩
    rw [(H.ends e).1, (H.ends e).2] at endpt
    have eq : (2,1) = e.p ∨ (2,1) = e.q :=
      endpt.imp (fun a ↦ H.distinct h e.start a) (fun a ↦ H.distinct h e.finish a)
    have step := e.step
    simp only [Prod.ext_iff, WallEdge.OnPerimeter] at step eq per
    omega
  have all (v) (hv : v ∈ R.K.vertexSet) : ReflTransGen R.K.Adj (H.point (2,0)) v := by
    by_cases hc : v ∈ H.C
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hc
      obtain ⟨_, i, rfl⟩ := Set.mem_iUnion.mp he
      have w := flapsAndNodes_aux_walk (flapsAndNodes_aux_take (H.path e) i)
      change ReflTransGen _ (H.path e).first ((H.path e).vertex i) at w
      rw [(H.ends e).1] at w
      exact (point _ e.start).trans w
    exact (row 1 (by omega)).trans (flapsAndNodes_aux_mono Graph.deleteVerts_le
      (flapsAndNodes_aux_connect R.component inner ⟨hv, hc⟩))
  refine ⟨⟨⟨_, root⟩, fun x hx y hy ↦ GridPathFacts.path hx
    ((GridPathFacts.rev (all x hx)).trans (all y hy))⟩, ?_, mem⟩
  rintro _ ⟨i, rfl⟩
  change H.corner i ∈ R.K.vertexSet
  fin_cases i <;> simp [Wall.corner] <;> apply mem <;> simp [wallPoints, Prod.ext_iff] <;> omega

lemma flapsAndNodes_aux_push {G X : Graph α β} (hX : X ≤ G)
    (P : GraphPath G) (i : Fin (P.length+1)) (h : P.first ∈ X.vertexSet)
    (step : ∀ j : Fin P.length, j.castSucc < i → P.vertex j.castSucc ∈ X.vertexSet →
      P.edge j ∈ X.edgeSet) :
    (∀ j ≤ i, P.vertex j ∈ X.vertexSet) ∧
    (∀ j : Fin P.length, j.castSucc < i → P.edge j ∈ X.edgeSet) ∧
    ReflTransGen X.Adj P.first (P.vertex i) := by
  have walk (j) (hj : j ≤ i) : P.vertex j ∈ X.vertexSet ∧
      ReflTransGen X.Adj P.first (P.vertex j) := by
    induction j using Fin.induction with
    | zero => exact ⟨h, .refl⟩
    | succ j ih =>
      have lt := lt_of_lt_of_le j.castSucc_lt_succ hj
      obtain ⟨hm, hw⟩ := ih lt.le
      have e := (Graph.IsSubgraph.isLink_iff hX (step j lt hm)).mpr (P.follows j)
      exact ⟨e.right_mem, hw.tail e.adj⟩
  exact ⟨fun j hj ↦ (walk j hj).1, fun j hj ↦ step j hj (walk _ hj.le).1, (walk i le_rfl).2⟩

lemma flapsAndNodes_aux_first {G : Graph α β} (P : GraphPath G) (N : Set α)
    (h : ¬ Disjoint P.vertices N) :
    ∃ i, P.vertex i ∈ N ∧ ∀ j < i, P.vertex j ∉ N := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.not_disjoint_iff.mp h
  let T := Finset.univ.filter fun j ↦ P.vertex j ∈ N
  have ne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨T.min' ne, (Finset.mem_filter.mp (T.min'_mem ne)).2, fun j hj h' ↦
    hj.not_ge (T.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))⟩

end GroupOptimization.DeltaModularIP
end
