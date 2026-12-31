import GeneralDeltaChallenges.HeightContract
import GeneralDeltaIP.Mirror.Basic

/-! # Quotient by the comparisons with no live coordinate

Identify both endpoints and their reverses. Keep the original tests,
including those whose endpoints become equal. Fixed classes are
isolated and every other adjacency comes from the original graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Collapse

open Finset Gain
open scoped Classical

variable {n : ℕ} (D : Atlas n) (F : Finset (Fin n))

inductive Joined : D.V → D.V → Prop
  | refl (v) : Joined v v
  | edge (j) (pin : D.live F j = ∅) : Joined (D.left j) (D.right j)
  | opposite (j) (pin : D.live F j = ∅) : Joined (D.G.rev (D.left j)) (D.G.rev (D.right j))
  | symm {v w} (p : Joined v w) : Joined w v
  | trans {v w u} (p : Joined v w) (q : Joined w u) : Joined v u

def classes : Setoid D.V where
  r := Joined D F
  iseqv := ⟨Joined.refl,Joined.symm,Joined.trans⟩

abbrev Label := Quotient (classes D F)

def label : D.V → Label D F := Quotient.mk (classes D F)

theorem onto : Function.Surjective (label D F) := Quotient.mk_surjective

theorem same {x y} : label D F x = label D F y ↔ Joined D F x y :=
  ⟨Quotient.exact,@Quotient.sound D.V (classes D F) x y⟩

theorem Joined.flip {D : Atlas n} {F : Finset (Fin n)} {v w}
    (p : Joined D F v w) : Joined D F (D.G.rev v) (D.G.rev w) := by
  induction p with
  | refl => exact .refl _
  | edge j pin => exact .opposite j pin
  | opposite j pin =>
    rw [Mirror.rev_rev,Mirror.rev_rev]
    exact .edge j pin
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij

def turn : Label D F → Label D F :=
  Quotient.lift (fun v ↦ label D F (D.G.rev v))
    (fun _ _ h ↦ (same D F).mpr (Joined.flip h))

theorem inv : Function.Involutive (turn D F) := by
  intro u
  obtain ⟨v,rfl⟩ := onto D F u
  exact congrArg (label D F) (D.G.inv v)

theorem flip_ne {u} (ne : turn D F u ≠ u) : turn D F (turn D F u) ≠ turn D F u :=
  (inv D F).injective.ne ne

def graph : Mirror (Label D F) where
  rev := turn D F
  inv := inv D F
  adj u v := turn D F u ≠ u ∧ turn D F v ≠ v ∧
    ∃ x y, label D F x = u ∧ label D F y = v ∧ D.G.adj x y
  symm := by
    rintro _ _ ⟨hu,hv,x,y,rfl,rfl,edge⟩
    exact ⟨hv,hu,y,x,rfl,rfl,D.G.symm edge⟩
  flip := by
    rintro _ _ ⟨hu,hv,x,y,rfl,rfl,edge⟩
    exact ⟨flip_ne D F hu,flip_ne D F hv,D.G.rev x,D.G.rev y,rfl,rfl,D.G.flip edge⟩
  free := fun h ↦ h.1

def atlas : Atlas n where
  I := D.I
  J := D.J
  V := Label D F
  finite := Fintype.ofSurjective _ (onto D F)
  G := graph D F
  owner := D.owner
  block := D.block
  left := label D F ∘ D.left
  right := label D F ∘ D.right
  z := D.z
  sites i u := ∃ v, label D F v = u ∧ D.sites i v

theorem clean : (atlas D F).Clean F :=
  fun j pin ↦ (same D F).mpr (.edge (D := D) j pin)

theorem free {v} (ne : turn D F (label D F v) ≠ label D F v) : D.G.rev v ≠ v :=
  fun h ↦ ne (congrArg (label D F) h)

theorem localTests (ok : D.Local) : (atlas D F).Local := by
  refine ⟨ok.unit,ok.support,?_,?_,?_⟩
  · intro j
    exact ⟨⟨_,rfl,(ok.ends j).1⟩,⟨_,rfl,(ok.ends j).2⟩⟩
  · intro j left right
    rcases ok.link j (free D F left) (free D F right) with eq | edge
    · exact .inl (congrArg (label D F) eq)
    exact .inr ⟨left,right,_,_,rfl,rfl,edge⟩
  rintro i _ _ ⟨v,rfl,hv⟩ ⟨w,rfl,hw⟩ left right
  rcases ok.clique i v w hv hw (free D F left) (free D F right) with eq | eq | edge | edge
  · exact .inl (congrArg (label D F) eq)
  · exact .inr (.inl (congrArg (label D F) eq))
  · exact .inr (.inr (.inl ⟨left,right,v,w,rfl,rfl,edge⟩))
  exact .inr (.inr (.inr ⟨left,flip_ne D F (u := label D F w) right,v,D.G.rev w,rfl,rfl,edge⟩))

end GroupOptimization.GeneralDeltaIP.Terrain.Collapse
