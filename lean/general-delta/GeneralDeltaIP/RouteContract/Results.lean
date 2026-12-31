import GeneralDeltaIP.RouteContract.Pull

/-! # Expanding a routed clique through an eligible contraction -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

namespace Contraction

variable {V I : Type} {G : Net V} {C : I → Set V} {Z A B : Set V}
    {u v x y : V} {b : ZMod 2} {t : ℕ}

theorem fiber (edge : G.adj u v b) (hx : sink u v x ∈ A) (eq : sink u v y = sink u v x) :
    Joined G (sink u v ⁻¹' A) x y := by
  have hy : sink u v y ∈ A := eq.symm ▸ hx
  rcases collision eq.symm with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Signed.Joined.refl hx
  · exact Signed.Joined.single edge hx hy
  exact Signed.Joined.single (G.symm edge) hx hy

theorem lift_reach (edge : G.adj u v b) (hx : sink u v x ∈ A)
    (reach : Reaches (G.image (sink u v)) A (sink u v x) y) :
    ∀ z, sink u v z = y → Joined G (sink u v ⁻¹' A) x z := by
  induction reach with
  | refl => exact fun _ h ↦ fiber edge hx h
  | @tail i j _ step ih =>
    intro z hz
    obtain ⟨⟨_,_,a,d,ha,hd,adj⟩,hj⟩ := step
    have here : sink u v d ∈ A := hd.symm ▸ hj
    exact ((ih a ha).extend adj here).trans (fiber edge here (hz.trans hd.symm))

theorem lift_link (π : V → V) (h : ∃ c, Joins (G.image π) A B c) :
    ∃ c, Joins G (π ⁻¹' A) (π ⁻¹' B) c := by
  obtain ⟨c,_,ha,_,hb,_,x,y,rfl,rfl,e⟩ := h
  exact ⟨c,x,ha,y,hb,e⟩

theorem lift_routed (edge : G.adj u v b) (ok : Eligible C Z u v)
    (h : Routed (G.image (sink u v)) Z t) : Routed G Z t := by
  obtain ⟨L,⟨_,apart,conn,link⟩,root⟩ := h
  -- A single spare branch can occupy the isolated vertex left by contraction.
  -- Use a singleton in the original graph in this degenerate case.
  rcases subsingleton_or_nontrivial (↥Z ⊕ Fin t) with small|many
  · let r : ↥Z ⊕ Fin t → V := Sum.elim Subtype.val (fun _ ↦ u)
    refine ⟨fun i ↦ {r i},⟨fun i ↦ ⟨_,rfl⟩,?_,?_,?_⟩,fun z ↦ rfl⟩
    · exact fun i j ne ↦ (ne (small.allEq i j)).elim
    · rintro i _ rfl _ rfl
      exact Signed.Joined.refl rfl
    exact fun i j ne ↦ (ne (small.allEq i j)).elim
  let π := sink u v
  refine ⟨fun i ↦ π ⁻¹' L i,⟨?_,?_,?_,fun i j ne ↦ lift_link π (link i j ne)⟩,?_⟩
  · intro i
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨_,x,hx,_⟩ := lift_link π (link i j ne.symm)
    exact ⟨x,hx⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (apart ne) hx hy
  · intro i x hx y hy
    exact lift_reach edge hx (conn i (π x) hx (π y) hy).reaches y rfl
  intro z
  change sink u v z.val ∈ L (.inl z)
  rw [terminal ok z.property]
  exact root z

end Contraction

theorem contract : Contract := by
  intro V I _ G C Z D u v b ready cover edge ok
  by_cases free : Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z
  · exact .inr ⟨Contraction.ready_image ready ok free,Contraction.covers_image cover edge ok,
      fun _ ↦ Contraction.lift_routed edge ok⟩
  exact .inl (Contraction.failed ready.free edge ok free)

end GroupOptimization.GeneralDeltaIP.Routing
