import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Brick.Hex
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall
open Shared.Tracks (col wallPoints wallSteps) in
open Shared.Brick (place cover dx dy) in
theorem brickIncidences_aux_cover {h : ℕ} (hh : 2 ≤ h) {l : Point × Point}
    (hl : l ∈ links h) : ∃ a : Brick h, l ∈ brickLinks a := by
  have lift (u : Point) (hu : u ∈ sites h) : ∃ P : Shared.Wall.Site h,
      col P = u.1 ∧ Shared.Tracks.row P = u.2 := by
    apply (wallPoints h).2.1
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun e ↦ hu.2.2.2.2.1 (Prod.ext e.1 e.2),
      fun e ↦ hu.2.2.2.2.2 (Prod.ext e.2 e.1)⟩
  obtain ⟨P,hx,hy⟩ := lift l.1 hl.1
  obtain ⟨Q,hx',hy'⟩ := lift l.2 hl.2.1
  obtain ⟨e,he,he'⟩ := (wallSteps h P Q).mpr (by
    rw [hx,hy,hx',hy']
    rcases hl.2.2 with hs | ⟨hs,ho⟩
    · rw [hs]
      exact .inl ⟨rfl,rfl⟩
    · rw [hs]
      exact .inr ⟨rfl,rfl,Nat.odd_iff.mp ho⟩)
  obtain ⟨v,f,hv,hf⟩ := place h
  obtain ⟨a,i,rfl⟩ := cover h hh v f hv hf e
  have corner (j : Fin 6) (u : Point) (ha : col (v a j) = u.1) (hb : Shared.Tracks.row (v a j) = u.2) :
      u ∈ brickSites a := by
    have hd := (by decide : ∀ j, dx j ≤ 2 ∧ dy j ≤ 1) j
    rw [(hv a j).1] at ha
    rw [(hv a j).2] at hb
    unfold Shared.Brick.x at ha
    unfold Shared.Brick.y at hb
    simp only [brickSites, Set.mem_prod, Set.mem_Icc]
    omega
  rw [(hf a i).1] at he
  rw [(hf a i).2] at he'
  exact ⟨a,hl,corner _ _ ((congrArg col he).trans hx) ((congrArg Shared.Tracks.row he).trans hy),
    corner _ _ ((congrArg col he').trans hx') ((congrArg Shared.Tracks.row he').trans hy')⟩

theorem brickIncidences_aux_step {V E : Type} {G : PlaneWall.Graph V E} (H : Wall G)
    {l : Point × Point} {e : E} (he : e ∈ H.path l) {v : V} (hv : v ∈ Set.range (G e)) :
    ∃ i, i ≤ H.length l ∧ H.atStep l i = v := by
  obtain ⟨hl,i,hi,rfl⟩ := he
  obtain ⟨b,rfl⟩ := hv
  obtain ⟨c,hc,hc'⟩ := H.incident l hl i hi
  rcases (show b = c ∨ b = !c by cases b <;> cases c <;> simp) with rfl | rfl
  · exact ⟨i,hi.le,hc.symm⟩
  · exact ⟨i+1,hi,hc'.symm⟩

end GroupOptimization.DeltaModularIP
end
