import GeneralDeltaIP.CliqueSurvive.Basic
import GeneralDeltaIP.CliqueRainbow.Results

/-! # Keeping a large subclique with one distinguished edge per cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ} {s : ℕ} {q : Edge n → E}

open Replication

theorem survives : Survives := by
  intro E _ U W n s k q P enough spec le dw
  let V := (copies (center W P) q).comap (difference n)
  have bd : distance (⊤ : Space (Fin n)) V ≤ k := by
    have dist : distance (center U P) (center W P) ≤ k :=
      (distance_inf_le U W _).trans dw
    have images : distance (copies (center U P) q) (copies (center W P) q) ≤ k :=
      (distance_map_le (center U P) (center W P) (Replication.read (ZMod 2) q)).trans dist
    have top : (copies (center U P) q).comap (difference n) = ⊤ := by
      rw [spec.2.2]
      exact top_unique (fun x _ ↦ ⟨x,rfl⟩)
    rw [← top]
    exact (Mark.distance_comap (difference n) (copies (center U P) q) (copies (center W P) q)).trans images
  rw [distance_comm,distance_of_le le_top,finrank_top,finrank_pi,Fintype.card_fin] at bd
  obtain ⟨a,ok⟩ := selectCoords V (s := s) (by omega)
  exact ⟨a,spec.restrict_of_potentials le a ok⟩

theorem Specified.thin (spec : Specified U q P) (a : Fin s ↪o Fin n) :
    Specified U (q ∘ onEdges a) P := by
  apply spec.restrict_of_potentials le_rfl
  intro y
  rw [spec.2.2]
  exact ⟨extend a y 0,⟨_,rfl⟩,a.injective.extend_apply y 0⟩

theorem markedSurvival : MarkedSurvival := by
  intro s l k
  obtain ⟨r,get⟩ := rainbow s l
  refine ⟨r+k,?_⟩
  intro n hn E C _ U W q P t spec le dw mark
  obtain ⟨a,sub⟩ := survives U W n r k q P hn spec le dw
  let f := q ∘ onEdges a
  have few (c : C) : ((t ∘ f) ⁻¹' {c}).ncard ≤ l := by
    have bound := mark c
    rw [Nat.card_coe_set_eq] at bound
    refine (Set.ncard_le_ncard_of_injOn f ?_ sub.1.injOn).trans bound
    exact fun i hi ↦ ⟨⟨onEdges a i,rfl⟩,hi⟩
  obtain ⟨b,good⟩ := get r le_rfl (t ∘ f) few
  exact ⟨b.trans a,sub.thin b,good⟩

end GroupOptimization.GeneralDeltaIP.Clique
