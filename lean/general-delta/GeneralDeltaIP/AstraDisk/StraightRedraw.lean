import GeneralDeltaIP.AstraDisk.Bend

/-! # Redraw arbitrary consecutive pairs without moving any other edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

theorem straightRedraw : StraightRedraw := by
  intro A N y poly _ off inj clear ε pos
  change PolySet A at poly
  have ne : ∀ x ∈ N, y ≠ x := fun _ m h ↦ off (h.symm ▸ m)
  have one : ∀ e, Turn N y e → ∃ p, Center y e p ∧ p ∈ ball y ε ∧
      seg e.1 p ∩ A ⊆ {e.1} ∧ seg e.2 p ∩ A ⊆ {e.2} := by
    intro e s
    let B := {p | p ∈ ball y ε ∧ seg e.1 p ∩ A ⊆ {e.1} ∧ seg e.2 p ∩ A ⊆ {e.2}}
    have good : B ∈ 𝓝 y := (eventually_mem_set.mpr (Metric.ball_mem_nhds y pos)).and
      ((poly.sight (ne _ s.1) (clear _ s.1)).and (poly.sight (ne _ s.2.1) (clear _ s.2.1)))
    obtain ⟨p,hp,c⟩ := wedgeChoice (sight.norm (ne _ s.1)) (sight.norm (ne _ s.2.1))
      s.2.2.2.2.1 good
    exact ⟨p,c,hp⟩
  choose! f h using one
  refine ⟨f,?_,fun e e' s s' hne ↦ s.apart s' off inj hne (h e s).1 (h e' s').1⟩
  intro e s
  obtain ⟨c,hp,l,r⟩ := h e s
  have no := s.out off c.angle
  refine ⟨⟨c.angle,hp⟩,?_,no,c.meet,l,r⟩
  intro mem
  have eq : f e = e.1 := l ⟨right_mem_segment ..,mem⟩
  exact no (eq.symm ▸ s.1)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
