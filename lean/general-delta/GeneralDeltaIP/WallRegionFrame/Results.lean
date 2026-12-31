import GeneralDeltaChallenges.WallRegionWindow
import GeneralDeltaIP.WallRegionPlace.Results

/-! # Placing a translated window around a deep site -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Subdivision Tracks Wall PortCut
open scoped Classical

variable {a m t s x y k : ℕ} {P : Panel a m t}
    {p : Site s → Site P.r} {l : Link s → Link P.r}

/-- Both endpoints of each smaller link lie in the original panel wall,
so all steps of the corresponding path were retained. -/
private theorem keep_steps (placed : Placed x y p l) (sub : Set.range p ⊆ Set.range P.p)
    (i : Steps (P.D ∘ l)) : Sum.inr (step P.D l i) ∈ P.labels := by
  have link (j : Link s) : l j ∈ Set.range P.l :=
    (fill _ _ _ _ _ _ P.shift).2 _ (sub ⟨_,(placed.left j).symm⟩)
      (sub ⟨_,(placed.right j).symm⟩)
  refine .inr ⟨_,?_,rfl⟩
  have all (e : Steps P.D) (he : e.1 ∈ Set.range P.l) : e ∈ Set.range (step P.D P.l) := by
    obtain ⟨j,n⟩ := e
    change j ∈ Set.range P.l at he
    obtain ⟨f,rfl⟩ := he
    exact ⟨⟨f,n⟩,rfl⟩
  exact all _ (link i.1)

/-- One extra lattice spacing covers the far endpoint of any link
whose first endpoint is in the requested square. -/
private theorem near_nodes (placed : Placed x y p l) (c : Site P.r)
    (inside : ∀ Q, far (k+1) c Q → Q ∈ Set.range p) :
    ∀ v, far k c (P.own v) → v ∈ Set.range (node P.D p l) := by
  rintro (Q|⟨e,i⟩) near
  · change far k c Q at near
    obtain ⟨u,rfl⟩ := inside Q (by unfold far within close at near ⊢; omega)
    exact ⟨.inl u,rfl⟩
  change far k c (lo P.r e) at near
  have step := (wallSteps P.r _ _).mp ⟨e,rfl,rfl⟩
  have hit : e ∈ Set.range l := by
    apply (fill _ _ _ _ _ _ placed).2 <;> apply inside <;>
      unfold far within close at near ⊢ <;> omega
  obtain ⟨j,rfl⟩ := hit
  exact ⟨.inr ⟨j,i⟩,rfl⟩

theorem frame : Frame := by
  intro a m t P c k size deep
  have bounds := deep.1
  unfold depth at bounds
  -- Adjust the horizontal translation by at most one to preserve parity.
  let y := row c - 3*k
  let x := col c - 6*k + (col c - 6*k + y)%2
  have parity : (x+y)%2 = 0 := by unfold x; omega
  obtain ⟨p,l,placed⟩ := place P.r (6*k) x y (by unfold x; omega) (by unfold y; omega)
    (by unfold x; omega) (by unfold y; omega) parity
  have inside (Q : Site P.r) (near : far (k+1) c Q) : Q ∈ Set.range p := by
    unfold far within close at near
    apply (fill _ _ _ _ _ _ placed).1 <;> dsimp only [x,y] <;> omega
  have outside : ∀ Q ∈ Set.range p, far (10*k) c Q := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨lx,hx,ly,hy,_⟩ := (wallPoints _).1 u
    unfold far within close
    rw [placed.column,placed.level]
    unfold x y
    omega
  have sub : Set.range p ⊆ Set.range P.p := by
    intro Q hQ
    have member := deep.2 Q (outside Q hQ)
    have high := P.high
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at member
    apply (fill _ _ _ _ _ _ P.shift).1 <;> omega
  refine ⟨⟨6*k,x,y,p,l,by omega,placed,sub,keep_steps placed sub⟩,?_,?_,
    outside,near_nodes (P := P) placed c inside⟩
  · change k ≤ 6*k
    omega
  intro Q near
  apply inside
  unfold far within close at near ⊢
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
