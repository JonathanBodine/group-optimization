import GeneralDeltaIP.Paper3.KpClose
import GeneralDeltaIP.CliqueSeam.Results

/-! # Quotient relations determined by the interior and the terminal differences -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {a c : Bits E → T ⊕ V} {H : Space E} {P : Set E}

/-- Restricting the physical relation commutes with a family of tests whose
values depend only on the interior and the terminal scores. -/
theorem restrict_seam (seam : Seam U I X a c B) (pot : Potentials (center U P) B q)
    (H : Space E) (agree : ∀ x z v, z ∈ B → Fits I X a c x z v →
      (x ∈ dual H ↔ phys E T z ∈ dual H)) :
    ∃ B' : Relations.Rel E T, Seam (U ⊓ dual H) I X a c B' ∧
      Potentials (center (U ⊓ dual H) P) B' q ∧
      finrank (ZMod 2) (B.map (marks E T)) ≤
        finrank (ZMod 2) (B'.map (marks E T)) + finrank (ZMod 2) H := by
  let B' := B ⊓ (dual H).comap (phys E T)
  refine ⟨B',⟨seam.exterior,?_,fun z hz ↦ seam.extend z hz.1⟩,
    ⟨?_,⟨pot.constant,(dual H).zero_mem⟩,fun z hz ↦ pot.edges z hz.1⟩,?_⟩
  · intro x
    rw [Submodule.mem_inf,seam.rows]
    constructor
    · rintro ⟨⟨z,hz,v,h⟩,hx⟩
      exact ⟨z,⟨hz,(agree _ _ _ hz h).mp hx⟩,v,h⟩
    rintro ⟨z,⟨hz,mem⟩,v,h⟩
    exact ⟨⟨z,hz,v,h⟩,(agree _ _ _ hz h).mpr mem⟩
  · ext x
    rw [mem_center_iff,Submodule.mem_inf]
    constructor
    · rintro ⟨z,⟨hz,mem⟩,rfl⟩
      have h : phys E T z ∈ center U P := by rw [← pot.columns]; exact ⟨z,hz,rfl⟩
      exact ⟨⟨h.1,mem⟩,(mem_center_iff ..).mp h |>.2⟩
    rintro ⟨⟨hx,mem⟩,zero⟩
    have h : x ∈ B.map (phys E T) := by rw [pot.columns]; exact (mem_center_iff ..).mpr ⟨hx,zero⟩
    obtain ⟨z,hz,rfl⟩ := h
    exact ⟨z,⟨hz,mem⟩,rfl⟩
  have rank : distance B' B ≤ finrank (ZMod 2) H := by
    let f := phys E T
    have same : B' ⊓ LinearMap.ker f = B ⊓ LinearMap.ker f := by
      apply le_antisymm (inf_le_inf inf_le_left le_rfl)
      intro z hz
      refine ⟨⟨hz.1,?_⟩,hz.2⟩
      change f z ∈ dual H
      rw [LinearMap.mem_ker.mp hz.2]
      exact Submodule.zero_mem _
    have image : B'.map f = B.map f ⊓ dual H := by
      ext x
      constructor
      · rintro ⟨z,⟨hz,mem⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,mem⟩
      rintro ⟨⟨z,hz,rfl⟩,mem⟩
      exact ⟨z,⟨hz,mem⟩,rfl⟩
    have a := finrank_map_add_finrank_inf_ker B' f
    have b := finrank_map_add_finrank_inf_ker B f
    rw [image,same] at a
    have c := Submodule.finrank_sup_add_finrank_inf_eq (B.map f) (dual H)
    have d := Submodule.finrank_le (B.map f ⊔ dual H)
    rw [Module.finrank_pi] at d
    have e : finrank (ZMod 2) H + finrank (ZMod 2) (dual H) = Fintype.card E := finrank_add_finrank_dual H
    rw [distance_of_le (show B' ≤ B from inf_le_left)]
    omega
  have loss := (distance_map_le B' B (marks E T)).trans rank
  rw [distance_of_le (Submodule.map_mono (show B' ≤ B from inf_le_left))] at loss
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
