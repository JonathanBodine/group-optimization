import GeneralDeltaChallenges.PortLift
import GeneralDeltaIP.PortMap.Results
import GeneralDeltaIP.ThreeRead.Basic
import GeneralDeltaIP.Replication.Spectrum

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix Binary PortMinor PortSign Replication ThreeRead

private theorem allowed_of_respects {I Y : Type} {E : I → Type} {p : I → ℕ}
    {D : Boards E p} {N : ℕ} (σ : Fin N ≃ Ports I Y)
    {U V : Submodule ℚ (Fin N → ℚ)}
    (h : allowed ℚ D (copies U σ.symm)) (add : respects U V) :
    allowed ℚ D (copies V σ.symm) := by
  rintro _ ⟨v, hv, rfl⟩ i
  have rule (u) (hu : u ∈ U) := h (read ℚ σ.symm u) ⟨u, hu, rfl⟩ i
  refine ⟨?_, fun ha ↦ ?_, fun hb ↦ ?_⟩
  · exact (add (σ.symm (.inl (i,0))) (σ.symm (.inl (i,1))) (σ.symm (.inl (i,2)))
      (fun u hu ↦ (rule u hu).1.symm) v hv).symm
  · exact add.zero (σ.symm (.inl (i,0))) (fun u hu ↦ (rule u hu).2.1 ha) v hv
  · exact add.zero (σ.symm (.inl (i,1))) (fun u hu ↦ (rule u hu).2.2 hb) v hv

theorem finish : Finish := by
  intro I Y _ _ E _ p D N n h k t valid σ e L A fit ans
  obtain ⟨admiss, back⟩ := roundTrip valid L fit
  have undo : copies (code ℚ D σ L) σ.symm = coefficients ℚ D L :=
    copies_leftInverse _ σ.apply_symm_apply
  have ok := allowed_of_respects (D := D) σ (by rw [undo]; exact admiss) ans.exactAdd
  refine ⟨signed valid A σ.symm e ok ans.simple ans.packing, ?_, ?_⟩
  · rw [output, rho_copies e.surjective, (preserve valid _ ok).2,
      rho_copies σ.symm.surjective]
    exact ans.cap
  have dist := (distance_map_le _ _ (read ℚ σ.symm)).trans ans.near
  change distance (copies (code ℚ D σ L) σ.symm)
    (copies (Actual.readings ℚ A) σ.symm) ≤ radius h k at dist
  rw [undo] at dist
  have lift := ((near (D := D)).1 _ _).trans dist
  rw [back] at lift
  exact (distance_map_le _ _ (read ℚ e)).trans lift

end GroupOptimization.GeneralDeltaIP.PortMap
