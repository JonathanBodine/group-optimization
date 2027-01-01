import GeneralDeltaIP.AstraDisk.PathsToGrid
import GeneralDeltaIP.AstraDisk.Collapse

/-! # The contracted graph contains all apex spokes and the ordinary paths -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}


variable {R : Option (Grid.Vertex n) → Set V} {H : Set E}
    {p : Fin (m+1) → V} {t : Fin (n+1) → V} {B : Set V}

lemma adj_map {a b : E → V} {x y : V} (u : V → V) (h : Adj a b S x y) :
    Adj (u ∘ a) (u ∘ b) S (u x) (u y) := by
  obtain ⟨e,m,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨e,m,.inl ⟨rfl,rfl⟩⟩
  exact ⟨e,m,.inr ⟨rfl,rfl⟩⟩

lemma realizeModel {j : Option (Grid.Vertex n) → V} {u : V → V}
    {Y : Fin (n+1) → Set V} (c : Collapse R j u)
    (model : Model G.a G.b S Cylinder.src Cylinder.dst R)
    (apex : R none = {o}) (tops : ∀ i, t i ∈ R (Terrace.top i))
    (apart : Pairwise fun i l ↦ Disjoint (Y i) (Y l))
    (route : ∀ i, RouteTo G R t f i (Y i)) :
    Contracted G S (plain R) f o u j Y := by
  have atO := c.shrink none o (apex.ge rfl)
  have stay : EqOn u id (insert o (plain R)) := by
    rintro x (rfl|m)
    · exact atO.trans (apex.le (c.pick _))
    exact c.keep x m
  refine ⟨c.fibers model,fun _ m _ n e ↦ (stay m).symm.trans (e.trans (stay n)),c.injective model,fun k ↦
    ⟨_,c.shrink _ _ (c.pick k)⟩,atO,?_,?_,apart,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x,l,rfl⟩
    rw [c.keep x l]
    exact c.only l
  · intro e
    obtain ⟨x,p,y,q,h⟩ := model.crosses e
    rw [←c.shrink _ _ p,←c.shrink _ _ q]
    exact adj_map u h
  · exact fun i ↦ disjoint_left.mpr (fun _ l ↦ c.only ((route i).off l))
  · intro i
    obtain ⟨x,m,l⟩ := (route i).start
    exact ⟨_,(route i).off m,l,by rw [c.keep _ ((route i).off m)]; exact m⟩
  · intro i
    have k := Terrace.push G.a G.b G.graph G.graph (Y i) u (route i).tied (fun _ l ↦ .inl l)
    have e : u '' Y i = Y i := by
      rw [show u '' Y i = id '' Y i from image_congr (fun x m ↦ c.keep _ ((route i).off m)),image_id]
    rwa [e] at k
  · intro i x m
    have e := c.pre (u x) ((route i).off m) (x := x) rfl
    exact (route i).high _ (by rw [e]; exact m)
  intro i
  obtain ⟨z,m,h⟩ := (route i).last
  have edge := adj_map u h
  rw [c.keep z ((route i).off m),c.shrink _ _ (tops i)] at edge
  exact ⟨_,m,edge⟩

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk
