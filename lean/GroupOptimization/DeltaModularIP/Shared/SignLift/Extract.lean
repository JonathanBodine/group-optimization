import GroupOptimization.DeltaModularIP.Shared.CapPrune.Vector
import GroupOptimization.DeltaModularIP.Shared.SignLift.Unit
import GroupOptimization.DeltaModularIP.Shared.Wall.Selection

/-! # A wall projection or a cone minor in the dual -/

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Binary Saturation Grid BoxGrid Interior Triangular Wall
open scoped Classical

theorem fork :
    open Finset Matrix Module Function Cap in
    open Relations Replication Subdivision in
    open CapPrune in
    ∀ p r k : ℕ, ∃ n, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ 1 → ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
      HasMinor (modTwo L) (Grid.gradient n) →
        WallOn (modTwo L) r ∨ HasMinor (dual (modTwo L)) (Prune.cone k) := by
  intro p r k
  obtain ⟨d,draw⟩ := chordPatterns p (2*r) k
  obtain ⟨n,retain⟩ := Mosaic.plain 0 (max (2*r+4) (d+5))
  refine ⟨n,?_⟩
  intro E _ L cap ban minor
  have count : tau (modTwo L) ≤ 0 := by
    simpa only [Nat.log_one_right] using
      (tau_modTwo_le_log_rho L).trans (Nat.log_mono_right cap)
  obtain ⟨S,grid,graph|co⟩ := retain _ count minor
  · have pattern : Patterns (project (modTwo L) S) (2*r) :=
      graphicPatterns _ (2*r) graph (grid.trans (gradient_minor (le_max_left _ _)))
    exact .inl (fromPatterns (Patterns.inside pattern))
  have chord := opposite _ d co (grid.trans (gradient_minor (le_max_right _ _)))
  exact (draw _ (chordsInside _ S d chord) ban).imp_left fromPatterns

end GroupOptimization.DeltaModularIP.Shared.SignLift

/-! # An oriented rational wall in one of the two polarities -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

open CapPrune Wall BoxGrid Triangular

private theorem inside {f : I → E} {r : ℕ} (inj : Injective f)
    (h : RationalWall.On (copies L f) r) : RationalWall.On L r := by
  obtain ⟨D,s,g,gi,eq⟩ := h
  exact ⟨D,s,f ∘ g,inj.comp gi,by rwa [← copies_comp]⟩

private theorem dualLoss [Fintype E] [Fintype I] {d : ℕ} {f : I → E}
    (inj : Injective f) (cap : rho L ≤ d) :
    distance (dual (modTwo (copies L f))) (dual (copies (modTwo L) f)) ≤ Nat.log 2 d := by
  rw [distance_dual]
  exact (SignLift.read L f inj).2.trans (Nat.log_mono_right cap)

private theorem opposite [Fintype E] [Fintype I] {f : I → E} (inj : Injective f) :
    HasMinor (dual (modTwo L)) (dual (copies (modTwo L) f)) :=
  (Minor.refl.has.read_inj inj).dual

theorem dualCone :
    open Grid in
    ∀ d m : ℕ, ∃ n : ℕ, ∀ {E I : Type} [Fintype E] [Fintype I]
      (L : Submodule ℚ (E → ℚ)) (f : I → E), Injective f → rho L ≤ d →
      HasMinor (dual (modTwo (copies L f))) (Prune.cone n) →
        HasMinor (modTwo (dual L)) (Prune.cone m) := by
  intro d m
  obtain ⟨n,keep⟩ := stableCone (Nat.log 2 d) m
  refine ⟨n,?_⟩
  intro E I _ _ L f inj cap hit
  rw [modTwo_dual]
  exact (opposite inj).trans (keep _ _ (dualLoss inj cap) hit)

theorem cone :
    open Grid in
    ∀ d r : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ d → HasMinor (modTwo L) (Prune.cone n) → RationalWall.On L r := by
  intro d r
  obtain ⟨k,force⟩ := conePatterns 0 (2*r)
  obtain ⟨n,choose⟩ := coneCase d k
  refine ⟨n,?_⟩
  intro E _ L cap hit
  obtain ⟨I,inst,f,inj,one,minor⟩ := choose L cap hit
  have bound : tau (modTwo (copies L f)) ≤ 0 := by
    simpa only [Nat.log_one_right] using
      (tau_modTwo_le_log_rho _).trans (Nat.log_mono_right one)
  exact inside inj (onOne _ _ one (fromPatterns (force _ bound minor)))

theorem extract :
    open Grid in
    ∀ d p r : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ d → ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
      HasMinor (modTwo L) (Grid.gradient n) →
        RationalWall.On L r ∨ RationalWall.On (dual L) r := by
  intro d p r
  obtain ⟨q,force⟩ := cone d r
  obtain ⟨k,keep⟩ := dualCone d q
  obtain ⟨m,draw⟩ := fork ((2 * Nat.log 2 d + 1)*p) r k
  obtain ⟨n,choose⟩ := gridCase d m
  refine ⟨n,?_⟩
  intro E _ L cap ban hit
  obtain ⟨I,inst,f,inj,one,minor⟩ := choose L cap hit
  have no : ¬ HasMinor (dual (modTwo (copies L f))) (Clique.gradient ((2*Nat.log 2 d+1)*p)) := by
    intro bad
    exact ban ((opposite inj).trans (RationalWall.nearClique _ _ _ _ (dualLoss inj cap) bad))
  rcases draw _ one no minor with wall|apex
  · exact Or.inl (inside inj (onOne _ _ one wall))
  exact Or.inr (force (dual L) (by rwa [rho_dual]) (keep L f inj cap apex))

end GroupOptimization.DeltaModularIP.Shared.SignLift

end
