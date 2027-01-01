import GeneralDeltaIP.Paper3.SubwallBags
import GeneralDeltaIP.Paper3.SubwallCompose

/-!
# Balancing inside an explicitly supplied grid model
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

open Grid WallGraph Interior

open Wall Subdivision

variable {R : I → Set V} {l h : J → I}

open Diamond in
theorem physical {m n : ℕ} (wide : 8*m < n) (z : Bits (Grid.Edge (2*n))) :
    ∃ (p : Bits (Vertex (2*n))) (R : Vertex m → Set (Vertex (2*n))),
      Model left right {e | difference (2*n) p e = z e} (left : Edge m → Vertex m) right R := by
  obtain ⟨u,⟨H⟩,⟨V⟩⟩ := mesh (z ∘ labels) wide
  obtain ⟨p,lift⟩ := Diamond.extend u
  let S := {e | difference (2*n) p e = z e}
  have selected (e : Tile n) (ok : fitted (z ∘ labels) u e) : labels e ∈ S := by
    have c := lift (Diamond.corner e) (by
      simp [Diamond.corner,edgeCoord]; split_ifs <;> omega)
    have s := lift (middle e) (by simp [middle,midCoord]; omega)
    have eq : p (point (Diamond.corner e)) + p (point (middle e)) = z (labels e) := by
      rw [c,s]
      exact (fitted_iff _ _ _).mp ok
    change difference (2*n) p (labels e) = z (labels e)
    rw [show difference (2*n) p (labels e) = p (left (labels e)) + p (right (labels e)) from
      GridBasis.value _ _]
    rcases link_spec e with ⟨l,r⟩|⟨l,r⟩
    · rwa [l,r]
    rwa [l,r,add_comm]
  let F : Placement (z ∘ labels) u left right S :=
    ⟨site n,site_separate,fun e ok ↦ ⟨labels e,selected e ok,link_spec e⟩⟩

  exact ⟨p,_,F.model H V⟩

theorem balancing [Fintype E] {R : Vertex (2*n) → Set V}
    (G : Model a b Set.univ left right R) (wide : 8*m < n) (z : Bits E) :
    ∃ S : Set E, (∃ y ∈ graph a b, Set.EqOn y z S) ∧
      ∃ R', Model a b S (left : Edge m → Vertex m) right R' := by
  obtain ⟨p,ok⟩ := internal G z
  choose x hx y hy bridge using G.crosses
  choose t _ ht using bridge
  let w : Bits (Edge (2*n)) := fun e ↦ z (t e) + (p (x e) + p (y e))
  obtain ⟨u,P,H⟩ := physical wide w
  obtain ⟨q,constant⟩ := adjust G u
  let S := fits a b z (p+q)
  refine ⟨S,⟨_,⟨p+q,rfl⟩,fun _ h ↦ h⟩,_,combine G H ?_ ?_⟩
  · intro i g equal
    apply ok i g
    rintro v hv v' hv' ⟨e,he,join⟩
    apply equal _ hv _ hv'
    refine ⟨e,?_,join⟩
    have eq : q (a e) = q (b e) := by
      rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (constant i _ hv).trans (constant i _ hv').symm
      exact (constant i _ hv').trans (constant i _ hv).symm
    change p (a e) + q (a e) + (p (b e) + q (b e)) = z e
    rwa [eq,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  intro e agree
  refine ⟨x e,hx e,y e,hy e,t e,?_,ht e⟩
  have read : u (left e) + u (right e) = w e := (GridBasis.value u e).symm.trans agree
  have exact' : (p+q) (x e) + (p+q) (y e) = z (t e) := by
    rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,constant _ _ (hx e),constant _ _ (hy e),read]
    unfold w
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  change (p+q) (a (t e)) + (p+q) (b (t e)) = _
  rcases ht e with ⟨l,r⟩|⟨l,r⟩
  · rwa [l,r]
  rwa [l,r,add_comm]

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
