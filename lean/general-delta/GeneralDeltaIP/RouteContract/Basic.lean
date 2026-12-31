import GeneralDeltaChallenges.RouteCut
import GeneralDeltaIP.SignedEars.Basic

/-! # Following paths through an eligible edge contraction -/

namespace GroupOptimization.GeneralDeltaIP.Routing.Contraction

open Signed
open scoped Classical

variable {V I : Type} {G : Net V} {C : I → Set V} {Z D A : Set V}
    {x y u v : V} {b : ZMod 2}

theorem fixed (u : V) (ne : x ≠ v) : sink u v x = x := ite_eq_right ne

theorem moved (u v : V) : sink u v v = u := ite_eq_left rfl

theorem terminal (ok : Eligible C Z u v) (hx : x ∈ Z) : sink u v x = x :=
  fixed u (fun e ↦ ok.1 (e ▸ hx))

theorem collision (eq : sink u v x = sink u v y) :
    x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · exact .inl hy.symm
    rw [moved,fixed u hy] at eq
    exact .inr (.inr ⟨rfl,eq.symm⟩)
  by_cases hy : y = v
  · subst y
    rw [fixed u hx,moved] at eq
    exact .inr (.inl ⟨eq,rfl⟩)
  rw [fixed u hx,fixed u hy] at eq
  exact .inl eq

theorem distinct (ready : Ready G C Z) (ok : Eligible C Z u v) {i j : I}
    (ne : i ≠ j) (hx : x ∈ C i) (hy : y ∈ C j) : sink u v x ≠ sink u v y := by
  intro eq
  rcases collision eq with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Set.disjoint_left.mp (ready.apart ne) hx hy
  · exact ne (ok.2 i j hx hy)
  exact ne (ok.2 j i hy hx).symm

theorem push (π : V → V) (h : Joined G A x y) :
    Joined (G.image π) (π '' A) (π x) (π y) := by
  have hx := h.left
  have reach := h.reaches
  clear h
  induction reach with
  | refl => exact Signed.Joined.refl (Set.mem_image_of_mem π hx)
  | @tail a z _ step ih =>
    obtain ⟨⟨c,edge⟩,hz⟩ := step
    by_cases eq : π a = π z
    · exact eq ▸ ih
    exact ih.extend (b := c) ⟨eq,a,z,rfl,rfl,edge⟩ (Set.mem_image_of_mem π hz)

theorem ready_image (ready : Ready G C Z) (ok : Eligible C Z u v)
    (free : Free (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z) :
    Ready (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z := by
  refine ⟨fun i ↦ (ready.active i).image _,?_,?_,?_,free⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact distinct ready ok ne hx hy eq.symm
  · intro i
    rcases ready.branch i with conn|meet
    · left
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact push _ (conn x hx y hy)
    right
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,path⟩ := meet x hx
    exact ⟨sink u v z,(terminal ok hz).symm ▸ hz,push _ path⟩
  intro i away j ne
  have dis : Disjoint (C i) Z := by
    apply Set.disjoint_left.mpr
    intro z hz h
    exact Set.disjoint_left.mp away ⟨z,hz,terminal ok h⟩ h
  obtain ⟨c,x,hx,y,hy,edge⟩ := ready.link i dis j ne
  exact ⟨c,_,Set.mem_image_of_mem _ hx,_,Set.mem_image_of_mem _ hy,
    distinct ready ok ne hx hy,x,y,rfl,rfl,edge⟩

theorem covers_image (cover : Covers D G C Z) (edge : G.adj u v b) (ok : Eligible C Z u v) :
    Covers (D ∩ {v}ᶜ) (G.image (sink u v)) (fun i ↦ sink u v '' C i) Z := by
  have inside (x : V) (hx : x ∈ D) : sink u v x ∈ D ∩ {v}ᶜ := by
    by_cases e : x = v
    · rw [e,moved]
      exact ⟨cover.2.2 edge,G.ne edge⟩
    rw [fixed u e]
    exact ⟨hx,e⟩
  refine ⟨fun _ h ↦ (terminal ok h) ▸ inside _ (cover.1 h),?_,?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    exact inside x (cover.2.1 i hx)
  rintro _ _ _ ⟨_,x,y,rfl,rfl,e⟩
  exact inside x (cover.2.2 e)

end GroupOptimization.GeneralDeltaIP.Routing.Contraction
