import GeneralDeltaIP.AstraHost.Balance

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The local transfer at the final host -/

variable {v m : ℕ} {B : Block v (m+1)} {C : Config m} {N : Network C.toBoard}

namespace Network.Valid

variable (h : N.Valid)

include h in
theorem lift {x : Fin C.d → ℚ}
    (z : overQ (outside N.p) *ᵥ overQ N.U *ᵥ x = 0) :
    ∃ ξ : Fin (m+1) → ℚ, ∑ i, ξ i = 0 ∧ x = overQ C.W *ᵥ ξ := by
  let ξ := overQ (place N.p)ᵀ *ᵥ overQ N.U *ᵥ x
  have e : overQ N.U *ᵥ x = overQ (place N.p) *ᵥ ξ := (outside_zero _ _).mp z
  have a : ∑ i, ξ i = 0 := by rw [← place_sum N.p ξ,← e]; exact h.balanced _
  exact ⟨ξ,a,h.injective (e.trans (h.action ξ a).symm)⟩

include h in
theorem push {x ξ} (a : ∑ i, ξ i = 0) (c : C.rel x ξ) :
    overQ (deploy B.D C N).M *ᵥ x = 0 ∧
    overQ (deploy B.D C N).Q *ᵥ x = 0 ∧
    overQ (deploy B.D C N).P *ᵥ x = overQ B.D *ᵥ ξ := by
  have s := h.action ξ a
  change overQ N.U *ᵥ overQ C.W *ᵥ ξ = _ at s
  have e : overQ (N.U * C.P) *ᵥ x = overQ (place N.p) *ᵥ ξ := by
    rw [mapZ,← mulVec_mulVec,c.2,s]
  refine ⟨c.1,?_,?_⟩
  · change overQ (outside N.p * (N.U * C.P)) *ᵥ x = 0
    rw [mapZ,← mulVec_mulVec,e,outside_zero,place_left h.pins]
  change overQ (B.D * (place N.p)ᵀ * (N.U * C.P)) *ᵥ x = _
  rw [mapZ,← mulVec_mulVec,e,mapZ,← mulVec_mulVec,place_left h.pins]

include h in
theorem transfers (rel : ∀ x ξ, ∑ i, ξ i = 0 → (C.rel (Family.zeroExtend C.e x) ξ ↔ B.rel x ξ)) :
    (deploy B.D C N).Transfers B := by
  intro x
  let y := Family.zeroExtend C.e x
  have f (ok : overQ B.M *ᵥ x = 0) :
      overQ (deploy B.D C N).M *ᵥ y = 0 ∧ overQ (deploy B.D C N).Q *ᵥ y = 0 ∧
      overQ (deploy B.D C N).P *ᵥ y = overQ B.P *ᵥ x := by
    obtain ⟨ξ,⟨a,r⟩,_⟩ := B.unique x ok
    have b := h.push (B := B) a ((rel x ξ a).mpr r)
    rw [← r.2] at b
    exact b
  refine ⟨⟨?_,fun ok ↦ ⟨(f ok).1,(f ok).2.1⟩⟩,fun ok ↦ (f ok).2.2⟩
  rintro ⟨a,b⟩
  change overQ (outside N.p * (N.U * C.P)) *ᵥ y = 0 at b
  rw [mapZ,mapZ N.U,← mulVec_mulVec,← mulVec_mulVec] at b
  obtain ⟨ξ,s,e⟩ := h.lift b
  exact ((rel x ξ s).mp ⟨a,e⟩).1

end Network.Valid

end GroupOptimization.GeneralDeltaIP.Astra.Host
