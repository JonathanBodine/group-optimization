import GeneralDeltaIP.CliqueStart.Graph

/-! # All the potentials on one representative in each class suffice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

theorem toGraph_of_vertices : AllPairs → FreeVertices → ToGraph := by
  intro pairs vertices E M _ _ _ B det const gen
  have light : Generated (dual (B.map (marks E M))) := by
    rw [only_marks]
    exact gen _
  obtain ⟨p,eq⟩ := vertices _ (show 1 ∈ B.map (marks E M) from ⟨_,const,rfl⟩) light
  choose a b read using pairs B det const gen
  refine ⟨M,inferInstance,p ∘ a,p ∘ b,?_⟩
  have lift (x) (hx : x ∈ B) (y) (h : Replication.read (ZMod 2) p y = marks E M x) :
      cuts (p ∘ a) (p ∘ b) y = phys E M x := by
    funext e
    change y (p (a e)) + y (p (b e)) = x (.inl e)
    rw [read e x hx]
    exact congrArg₂ (·+·) (congrFun h (a e)) (congrFun h (b e))
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have mem : marks E M x ∈ B.map (marks E M) := ⟨x,hx,rfl⟩
    rw [eq] at mem
    obtain ⟨y,_,h⟩ := mem
    exact ⟨y,lift x hx y h⟩
  rintro ⟨y,rfl⟩
  have mem : Replication.read (ZMod 2) p y ∈ B.map (marks E M) := by
    rw [eq]
    exact ⟨y,trivial,rfl⟩
  obtain ⟨x,hx,h⟩ := mem
  exact ⟨x,hx,(lift x hx y h.symm).symm⟩

end GroupOptimization.GeneralDeltaIP.Clique
