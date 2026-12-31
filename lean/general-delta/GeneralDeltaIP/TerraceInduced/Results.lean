import GeneralDeltaChallenges.TerraceInduced
import GeneralDeltaIP.WallGraphSector.Results

/-! # Transporting connected sets and graph models on induced strips -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open WallGraph Traversal

theorem adjacent : Adjacent := by
  intro E V a b H x y
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i.val,i.property,h⟩
  rintro ⟨e,he,h⟩
  exact ⟨⟨e,he⟩,Set.mem_univ _,h⟩

theorem restricted : Restricted := by
  intro E V a b H A
  simp only [whole,Tied,adjacent a b H]

private theorem induced_adj {E V : Type} {a b : E → V} {H : Set E} {X : Set V}
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (edge : Adj a b H x y) :
    Adj a b (induced a b H X) x y := by
  obtain ⟨e,he,h⟩ := edge
  refine ⟨e,⟨he,?_⟩,h⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

theorem lift : Lift := by
  intro E V a b H X A sub tied w eq
  exact tied w fun x hx y hy h ↦ eq x hx y hy (induced_adj (sub hx) (sub hy) h)

theorem retain : Retain := by
  intro E V F I a b H X l r R model sub
  refine ⟨model.live,model.apart,fun i ↦ lift a b H X (R i) (sub i) (model.tied i),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,edge⟩ := model.crosses e
  exact ⟨x,hx,y,hy,induced_adj (sub _ hx) (sub _ hy) edge⟩

theorem read : Read := by
  intro E V F I a b H l r R model
  refine ⟨model.live,model.apart,fun i ↦ (restricted a b H (R i)).mpr (model.tied i),?_⟩
  intro e
  obtain ⟨x,hx,y,hy,edge⟩ := model.crosses e
  exact ⟨x,hx,y,hy,(adjacent a b H x y).mpr edge⟩

theorem spread : Spread := by
  intro E V a b H A tied
  by_cases sub : A ⊆ vertices a b H
  · exact Or.inr sub
  obtain ⟨v,hv,miss⟩ := Set.not_subset.mp sub
  have single : A ⊆ {v} := by
    apply tied.closed _ hv (Set.mem_singleton v)
    rintro i _ (rfl : i = v) j _ ⟨e,he,h⟩
    rcases h with ⟨ha,_⟩ | ⟨_,hb⟩
    · exact (miss (.inl ⟨e,he,ha⟩)).elim
    exact (miss (.inr ⟨e,he,hb⟩)).elim
  left
  intro x hx y hy
  exact (show x = v from single hx).trans (show y = v from single hy).symm

theorem push : Push := by
  intro E V a b H L A c tied keep w eq
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine tied (w ∘ c) ?_ x hx y hy
  rintro i hi j hj ⟨e,he,h⟩
  rcases keep e he with stay | same
  · apply eq _ (Set.mem_image_of_mem c hi) _ (Set.mem_image_of_mem c hj)
    refine ⟨e,stay,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact congrArg w same
  exact congrArg w same.symm

end GroupOptimization.GeneralDeltaIP.Terrace
