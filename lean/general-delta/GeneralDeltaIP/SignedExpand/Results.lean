import GeneralDeltaIP.SignedExpand.Basic
import GeneralDeltaIP.SignedEars.Results

/-! # Pulling clique branches back across connected fibers -/

namespace GroupOptimization.GeneralDeltaIP.Signed

namespace Expansion

variable {V I : Type} {G : Net V} {π : V → I} {p : I → ZMod 2}
    {A B : Set I} {b : ZMod 2} {x : V} {i : I}

theorem lift_join (h : Joins ((G.image π).shift p) A B b) :
    Joins (G.shift (p ∘ π)) (π ⁻¹' A) (π ⁻¹' B) b := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  obtain ⟨u,v,rfl,rfl,edge⟩ := lift_edge adj
  exact ⟨u,hi,v,hj,edge⟩

/-- At each step, lift the edge and then travel inside the fiber of
its destination to reach any specified representative. -/
theorem lift_route (conn : ∀ i, Connected G.clean (π ⁻¹' {i})) (hx : π x ∈ A)
    (reach : Reaches ((G.image π).shift p).clean A (π x) i) :
    ∀ y, π y = i → Joined (G.shift (p ∘ π)).clean (π ⁻¹' A) x y := by
  have fiber (j : I) (hj : j ∈ A) (u v : V) (hu : π u = j) (hv : π v = j) :
      Joined (G.shift (p ∘ π)).clean (π ⁻¹' A) u v :=
    (branch (p := p) conn j u hu v hv).mono
      (Set.preimage_mono (Set.singleton_subset_iff.mpr hj))
  induction reach with
  | refl => exact fun y hy ↦ fiber _ hx x y rfl hy
  | @tail i j _ step ih =>
    intro y hy
    obtain ⟨⟨b,edge,zero⟩,hj⟩ := step
    obtain ⟨u,v,hu,hv,adj⟩ := lift_edge edge
    have hop : (G.shift (p ∘ π)).clean.adj u v b := ⟨adj,zero⟩
    exact ((ih u hu).extend hop (show π v ∈ A from hv.symm ▸ hj)).trans
      (fiber _ hj v y hv hy)

theorem lift_connected (conn : ∀ i, Connected G.clean (π ⁻¹' {i}))
    (h : Connected ((G.image π).shift p).clean A) :
    Connected (G.shift (p ∘ π)).clean (π ⁻¹' A) :=
  fun x hx y hy ↦ lift_route conn hx (h (π x) hx (π y) hy).reaches y rfl

end Expansion

theorem liftExtra : LiftExtra := by
  intro V I G π k conn extra
  obtain ⟨p,B,model,odd⟩ := extra
  refine ⟨p ∘ π,fun i ↦ π ⁻¹' B i,⟨?_,?_,?_,?_⟩,fun i ↦ Expansion.lift_join (odd i)⟩
  · rintro ⟨i,t⟩
    obtain ⟨x,hx,_⟩ := Expansion.lift_join (model.link (i,t) (i,!t) (by cases t <;> simp))
    exact ⟨x,hx⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (model.apart ne) hx hy
  · exact fun i ↦ Expansion.lift_connected conn (model.tree i)
  · exact fun i j ne ↦ Expansion.lift_join (model.link i j ne)

end GroupOptimization.GeneralDeltaIP.Signed
