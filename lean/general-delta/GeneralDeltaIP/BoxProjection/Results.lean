import GeneralDeltaChallenges.BoxProjection
import GeneralDeltaIP.BoxSelect.Results
import GeneralDeltaIP.BoxRead.Results
import GeneralDeltaIP.InteriorLift.Results
import GeneralDeltaIP.InteriorOpp.Results
import GeneralDeltaIP.MosaicProjection.Results
import GeneralDeltaIP.GridOpp.Results
import GeneralDeltaIP.Triangular.Bounds
import GeneralDeltaIP.Triangular.Duality

/-! # Grid projections with a prescribed subcubic pattern -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

open Triangular

theorem Patterns.inside [Fintype E] (h : Patterns (project U S) m) : Patterns U m :=
  fun X thin ↦ seriesInside U S X (h X thin)

theorem chordPatterns : ChordPatterns := by
  intro p d m
  obtain ⟨n,clean⟩ := localSquare p (d+1) m
  refine ⟨n,?_⟩
  rintro E _ U ⟨S,a,z,eq,ord⟩ no
  have sub : HasMinor (dual U) (LinearMap.range (Clique.cuts a z)) := by
    rw [← eq]
    exact (Minor.refl.has.project S).dual
  rcases clean a z ord (fun h ↦ no (sub.trans h)) with ⟨B,good⟩|cone
  · left
    apply Patterns.inside (S := S)
    intro I _ X thin
    have out := drawLocal _ _ _ _ ord good thin
    rwa [← eq,dual_dual] at out
  exact .inr (sub.trans cone)

theorem graphicPatterns : GraphicPatterns := by
  intro E _ U m graph minor I _ X
  exact lift U m X graph minor

theorem conePatterns : ConePatterns := by
  intro k m
  obtain ⟨n,keep⟩ := Mosaic.apex k (m+4)
  refine ⟨n,?_⟩
  intro E _ U count minor
  obtain ⟨S,cone,graph⟩ := keep U count minor
  obtain ⟨P,f,inj,off,read⟩ := (readMinor _ _).mp cone
  exact Patterns.inside (graphicPatterns _ m graph ((readMinor _ _).mpr
    ⟨P,_,inj.comp Sum.inl_injective,fun i ↦ off _,Mosaic.ordinary read⟩))

theorem eitherPatterns : EitherPatterns := by
  intro k p m
  obtain ⟨q,force⟩ := conePatterns k m
  obtain ⟨d,draw⟩ := chordPatterns p m q
  obtain ⟨n,retain⟩ := Mosaic.plain k (max (m+4) (d+5))
  refine ⟨n,?_⟩
  intro E _ U count no minor
  obtain ⟨S,grid,graph|co⟩ := retain U count minor
  · exact .inl (Patterns.inside (graphicPatterns _ m graph
      (grid.trans (gradient_minor (le_max_left _ _)))))
  have chord := opposite _ d co (grid.trans (gradient_minor (le_max_right _ _)))
  exact (draw U (chordsInside U S d chord) no).imp_right (force _ (by rwa [tau_dual]))

theorem capPatterns : CapPatterns := by
  intro D p m
  obtain ⟨n,build⟩ := eitherPatterns (Nat.log 2 D) p m
  exact ⟨n,fun L cap ↦ build _ ((tau_modTwo_le_log_rho L).trans (Nat.log_mono_right cap))⟩

end GroupOptimization.GeneralDeltaIP.BoxGrid
