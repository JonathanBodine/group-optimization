import GroupOptimization.DeltaModularIP.DeepDisksAndApexGrids.WorkingSquarePerimeterHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

/-! ## Claims in the proof of Theorem 8.16 -/

variable {R : RuralCompass α β ι}

private lemma workingSquarePerimeter_aux_wall (R : RuralCompass α β ι) (F : α → Prop)
    (corners : ∀ i, F (R.H.corner i))
    (step : ∀ x ∈ R.H.C, ∀ y ∈ R.H.C, R.K.Adj x y → F x → F y) :
    ∀ v ∈ R.H.C, F v := by
  let H := R.H
  let h := H.h
  have height : 2 ≤ h := H.height
  let X := R.K.induce H.C
  have along {x y} (w : ReflTransGen X.Adj x y) (hx : F x) : F y := by
    induction w with
    | refl => exact hx
    | tail _ e ih =>
      obtain ⟨a, ha, u, v⟩ := e
      exact step _ u _ v ha.adj ih
  have path (e : WallEdge h) (per : e.OnPerimeter) (i) :
      ReflTransGen X.Adj (H.point e.p) ((H.path e).vertex i) := by
    have mem (j) : (H.path e).vertex j ∈ H.C :=
      Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨per, j, rfl⟩⟩
    rw [← (H.ends e).1]
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨_, (H.path e).follows i, mem _, mem _⟩
  have edge (e : WallEdge h) (per : e.OnPerimeter) : F (H.point e.p) ↔ F (H.point e.q) := by
    have w := path e per (Fin.last _)
    change ReflTransGen X.Adj _ (H.path e).last at w
    rw [(H.ends e).2] at w
    exact ⟨along w, along (GridPathFacts.rev w)⟩
  have row (x y) (hw : (x,y) ∈ wallPoints h) (hy : y = 0 ∨ y = h) :
      F (H.point (x,y)) := by
    let a := if y = 0 then 1 else 0
    have ha : a ≤ x := by
      simp [wallPoints, Prod.ext_iff] at hw
      unfold a
      split <;> omega
    induction x, ha using Nat.le_induction with
    | base =>
      rcases hy with rfl | rfl
      · exact corners 0
      simp only [a, ite_eq_right (show h ≠ 0 by omega)]
      exact corners 3
    | succ x hx ih =>
      have mid : (x,y) ∈ wallPoints h := by
        simp [wallPoints, Prod.ext_iff] at hw ⊢
        unfold a at hx
        split at hx <;> omega
      let e : WallEdge h := ⟨(x,y), (x+1,y), mid, hw, .inl rfl⟩
      exact (edge e (.inl ⟨rfl,hy⟩)).mp (ih mid)
  have band (l y : ℕ) (hl : l = 0 ∨ l = 2*h) (hy : y < h) :
      ∀ x, (x = l ∨ x = l+1) → (x,y) ∈ wallPoints h → F (H.point (x,y)) := by
    induction y with
    | zero => exact fun x _ hw ↦ row x 0 hw (.inl rfl)
    | succ y ih =>
      obtain ⟨z, hz, odd⟩ : ∃ z, (z = l ∨ z = l+1) ∧ Odd (z+y) := by
        by_cases e : (l+y)%2 = 0
        · exact ⟨_, Or.inr rfl, ⟨(l+y)/2, by omega⟩⟩
        exact ⟨_, Or.inl rfl, ⟨(l+y)/2, by omega⟩⟩
      have start : (z,y) ∈ wallPoints h := by
        obtain ⟨k,hk⟩ := odd
        simp [wallPoints, Prod.ext_iff]
        omega
      have next (w) (hw : w = l ∨ w = l+1) : (w,y+1) ∈ wallPoints h := by
        simp [wallPoints, Prod.ext_iff]
        omega
      let e : WallEdge h := ⟨(z,y), (z,y+1), start, next _ hz, .inr ⟨rfl, odd⟩⟩
      have atZ : F (H.point (z,y+1)) := (edge e (by
        simp only [e, WallEdge.OnPerimeter]; omega)).mp (ih (by omega) z hz start)
      let f : WallEdge h := ⟨(l,y+1), (l+1,y+1), next _ (.inl rfl),
        next _ (.inr rfl), .inl rfl⟩
      have both : F (H.point (l,y+1)) ↔ F (H.point (l+1,y+1)) :=
        edge f (by simp only [f, WallEdge.OnPerimeter]; omega)
      rintro x (rfl | rfl) _
      all_goals rcases hz with rfl | rfl <;> tauto
  intro v hv
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨per, i, rfl⟩ := Set.mem_iUnion.mp he
  refine along (path e per i) ?_
  change F (H.point (e.p.1,e.p.2))
  have he : e.p ∈ wallPoints h := e.start
  by_cases hy : e.p.2 = 0 ∨ e.p.2 = h
  · exact row _ _ he hy
  have xmax := he.1
  have ymax := he.2.1
  have link := e.step
  simp only [WallEdge.OnPerimeter, Prod.ext_iff] at per link
  have same : R.H.h = h := rfl
  by_cases l : e.p.1 ≤ 1
  · exact band 0 e.p.2 (.inl rfl) (by omega) e.p.1 (by omega) he
  exact band (2*h) e.p.2 (.inr rfl) (by omega) e.p.1 (by omega) he

private lemma workingSquarePerimeter_aux_C (R : RuralCompass α β ι) : R.H.C ⊆ R.K.vertexSet := by
  intro v hv
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
  obtain ⟨_, i, rfl⟩ := Set.mem_iUnion.mp he
  exact (R.H.path e).mem i

/-- Theorem 8.16, claim (a). Every perimeter non-node shares a flap with a
perimeter node. The perimeter is outside every working square. A flap with a
node in its closed disk misses the perimeter, and changing potentials on that
flap leaves the extra readings unchanged. -/
theorem workingSquarePerimeter (W : WorkingSquares R) :
    (∀ v ∈ R.H.C, v ∉ R.nodes →
      ∃ A, v ∈ (R.flap A).vertexSet ∧ (R.nd A ∩ R.H.C).Nonempty) ∧
    ∀ S, W.Working S →
      R.H.C ⊆ compassVertices W.D (W.M.disk W.D S)ᶜ ∧
      ∀ A, (R.nd A ∩ nodesIn W.D (W.M.disk W.D S)).Nonempty →
        R.nd A ⊆ nodesIn W.D (W.M.disk W.D W.w) ∧
        Disjoint (R.flap A).vertexSet R.H.C ∧
        ∀ a b : Option α → ZMod 2, Set.EqOn a b (some '' (R.flap A).vertexSet)ᶜ →
          R.M a = R.M b := by
  obtain ⟨non, node, _, corners, _⟩ := flapsAndNodes R
  let F := fun x ↦ ∀ A, x ∈ (R.flap A).vertexSet → (R.nd A ∩ R.H.C).Nonempty
  have all : ∀ v ∈ R.H.C, F v := by
    have walk := workingSquarePerimeter_aux_wall R (fun x ↦ x ∈ R.H.C → F x)
    apply fun v hv ↦ walk (fun i h A ha ↦ ⟨_, node _ (corners ⟨i, rfl⟩) A ha, h⟩) ?_ v hv hv
    rintro x hx y hy ⟨e, he⟩ prev _ A ha
    by_cases hn : y ∈ R.nodes
    · exact ⟨y, node _ hn A ha, hy⟩
    have mem := (non y he.right_mem hn).2 A ha _ he.inc_right
    exact prev hx A ((Graph.IsSubgraph.isLink_iff (R.rural.subgraph A) mem).mpr he).left_mem
  have share (v) (hv : v ∈ R.H.C) : ∃ A, v ∈ (R.flap A).vertexSet ∧
      (R.nd A ∩ R.H.C).Nonempty := by
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp (R.rural.vertices (workingSquarePerimeter_aux_C R hv))
    exact ⟨A, ha, all _ hv A ha⟩
  refine ⟨fun v hv _ ↦ share v hv, ?_⟩
  intro S hs
  have nest := workingSquarePerimeter_aux_nest W hs
  constructor
  · intro v hv
    have outside {x} (hx : x ∈ R.H.C) (hn : x ∈ R.nodes) :
        W.D.pos x ∈ (W.M.disk W.D S)ᶜ := fun h ↦ (W.perimeter ⟨hx, hn⟩).2 (interior_subset (nest h))
    by_cases hn : v ∈ R.nodes
    · exact .inl ⟨hn, outside hv hn⟩
    obtain ⟨A, ha, u, hu, hc⟩ := share v hv
    exact .inr ⟨workingSquarePerimeter_aux_C R hv, hn, A, ha, u, hu,
      outside hc (Set.mem_iUnion.mpr ⟨A, hu⟩)⟩
  rintro A ⟨u, hu, hn, hi⟩
  have conf := ((squareCycles R W.D W.polygonal W.t W.height W.M W.w
    (workingSquarePerimeter_aux_valid W).1).2.2.2.1 A).resolve_right
      (fun d ↦ Set.disjoint_left.mp d hu ⟨hn, nest hi⟩)
  have dis : Disjoint (R.flap A).vertexSet R.H.C := by
    apply Set.disjoint_left.mpr
    intro v ha hv
    obtain ⟨z, hz, hc⟩ := all v hv A ha
    exact (W.perimeter ⟨hc, (conf hz).1⟩).2 (conf hz).2
  refine ⟨conf, dis, ?_⟩
  intro a b h
  apply R.reads
  · exact h (by simp)
  intro x hx
  exact h (by simpa using Set.disjoint_right.mp dis hx)

end GroupOptimization.DeltaModularIP
end
