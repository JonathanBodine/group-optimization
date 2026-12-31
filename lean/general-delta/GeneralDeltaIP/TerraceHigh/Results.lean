import GeneralDeltaChallenges.TerraceMove
import GeneralDeltaIP.TerraceInduced.Results

/-! # Preserving the deep model and the paths above the moving strip -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Scenery

variable {E V : Type} {a b : E → V} {c : V → V} {H : Set E} {x y : V}

private theorem fixed_adj (hx : c x = x) (hy : c y = y) (adj : Adj a b H x y) :
    Adj (c ∘ a) (c ∘ b) H x y := by
  obtain ⟨e,he,edge⟩ := adj
  refine ⟨e,he,?_⟩
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hy,hx⟩

theorem moveRoots : MoveRoots := by
  intro E V n G H f o t R c Z move roots
  have fixed (j) (x) (hx : x ∈ R j) : c x = x :=
    move.high x ((by omega : n ≤ 3*n).trans (roots.deep j x hx))
  refine ⟨⟨roots.model.live,roots.model.apart,?_,?_⟩,roots.apex,roots.tops,roots.deep,?_⟩
  · intro j w step
    exact roots.model.tied j w fun x hx y hy adj ↦
      step x hx y hy (fixed_adj (fixed j x hx) (fixed j y hy) adj)
  · intro e
    obtain ⟨x,hx,y,hy,adj⟩ := roots.model.crosses e
    exact ⟨x,hx,y,hy,fixed_adj (fixed _ x hx) (fixed _ y hy) adj⟩
  · rintro x ⟨touch,hx⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    have high : n ≤ f x := (by omega : n ≤ 3*n).trans (roots.deep j x hj)
    have same (u : V) (eq : c u = x) : u = x := by
      have hu : n ≤ f u := by rw [← move.level u,eq]; exact high
      exact (move.high u hu).symm.trans eq
    apply roots.touch
    refine ⟨?_,hx⟩
    rcases touch with ⟨e,he,eq⟩ | ⟨e,he,eq⟩
    · exact .inl ⟨e,he.1,same _ eq⟩
    · exact .inr ⟨e,he.1,same _ eq⟩

theorem movePaths : MovePaths := by
  rintro E V G H U f Y n c Z move ⟨P,⟨apart,cross⟩,many⟩
  let L := induced G.a G.b H {x | 2*n ≤ f x}
  have fixed (x : V) (hx : 2*n ≤ f x) : c x = x := move.high x (by omega)
  refine ⟨P,⟨apart,?_⟩,many⟩
  intro A hA
  obtain ⟨whole,⟨x,⟨xu,hx⟩,xa⟩,meet⟩ := cross A hA
  refine ⟨?_,⟨x,⟨⟨x,xu,fixed x hx.ge⟩,hx⟩,xa⟩,meet⟩
  apply (restricted _ _ _ _).mpr
  intro w step
  apply (restricted G.a G.b L A).mp whole w
  rintro u hu v hv ⟨e,he,edge⟩
  have ha : 2*n ≤ f (G.a e) := he.2.1
  have hb : 2*n ≤ f (G.b e) := he.2.2
  have keep : e ∈ H \ Z := by
    refine ⟨he.1,fun hz ↦ ?_⟩
    have low := move.dropped e hz
    omega
  apply step u hu v hv
  rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨e,keep,.inl ⟨fixed _ ha,fixed _ hb⟩⟩
  · exact ⟨e,keep,.inr ⟨fixed _ ha,fixed _ hb⟩⟩

end GroupOptimization.GeneralDeltaIP.Terrace
