import GeneralDeltaChallenges.EnvelopeError
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.Binary.Metric

/-! # Rank and support of discrepancies on a binary coordinate basis -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Matrix Module BinaryCode

theorem errorSpace : ErrorSpace := by
  intro r n A W
  obtain ⟨span, pivot, _, card⟩ := basisResult A
  have read (c : Fin (keys A).card → ZMod 2) : takeKeys A (c ᵥ* basis A) = c := by
    change c ᵥ* (basis A).submatrix id (order A) = c
    rw [pivot, vecMul_one]
  have reconstruct (c : Fin (keys A).card → ZMod 2) : c ᵥ* basis A ∈ space A := by
    rw [← span, mem_space_iff]
    exact ⟨c, rfl⟩
  have ker : LinearMap.ker (delta A) = space A := by
    ext x
    rw [LinearMap.mem_ker]
    change x - takeKeys A x ᵥ* basis A = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro eq
      exact eq.symm ▸ reconstruct (takeKeys A x)
    intro hx
    rw [← span, mem_space_iff] at hx
    obtain ⟨c,rfl⟩ := hx
    rw [read]
  refine ⟨ker, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_right hx)
      (Submodule.mem_sup_left (reconstruct (takeKeys A x)))
  · have rank := Binary.finrank_map_add_finrank_inf_ker W (delta A)
    rw [ker] at rank
    unfold miss Binary.deficit
    omega
  have zero : (space A ⊓ W) ⊓ LinearMap.ker (takeKeys A) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have mem : x ∈ space A := hx.1.1
    have key : takeKeys A x = 0 := hx.2
    rw [← span, mem_space_iff] at mem
    obtain ⟨c,rfl⟩ := mem
    rw [read] at key
    rw [key, zero_vecMul]
    exact Submodule.zero_mem _
  have rank := Binary.finrank_map_add_finrank_inf_ker (space A ⊓ W) (takeKeys A)
  rw [zero, finrank_bot, add_zero] at rank
  have mono := Submodule.finrank_mono (Submodule.map_mono (f := takeKeys A)
    (inf_le_right : space A ⊓ W ≤ W))
  have dim : (keys A).card = finrank (ZMod 2) (space A) :=
    card.trans (rank_eq_finrank_span_row A)
  unfold Binary.deficit
  omega

end GroupOptimization.GeneralDeltaIP.Envelope
