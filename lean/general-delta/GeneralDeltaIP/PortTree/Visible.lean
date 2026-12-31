import GeneralDeltaIP.PortTree.Detection
import GeneralDeltaIP.TraceUnits.Results

/-! # A ternary feasible centre for each surviving visible circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

variable {h n e : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {ρ : Coordinates N k ≃ Fin n}

private theorem integral {y : Fin n → ℝ} (unit : ∀ i, y i = 0 ∨ |y i| = 1) :
    ∃ v : Fin n → ℤ, y = realGain v := by
  have ex (i) : ∃ a : ℤ, y i = (a : ℝ) := by
    rcases unit i with he|he
    · exact ⟨0, by simpa⟩
    rcases abs_cases (y i) with h|h
    · exact ⟨1, by push_cast; linarith [h.1]⟩
    · exact ⟨-1, by push_cast; linarith [h.1]⟩
  choose v hv using ex
  exact ⟨v, funext hv⟩

theorem visible (tree : SignedModel T S) (extn : TreeExtension T S E ρ H.J)
    (y : Fin n → ℝ) (hy : AtBag S T E ρ H.home H.F H.u y ∧ ∀ j ∈ H.discard ρ, y j = 0) :
    ∃ z, (H.ports ρ).Feasible (S.display H.u) z ∧
      (∀ i, Tiny ((H.ports ρ).read z i)) ∧
      ∀ i j, (H.ports ρ).read z i j ≠ 0 → |y ((H.ports ρ).tag i j)| = 1 := by
  obtain ⟨⟨ker, vis, x, hx, proj⟩, clean⟩ := hy
  have unit := extn.coupled.unit_lift hx ker proj
  obtain ⟨v, hv⟩ := integral unit
  have hk : E *ᵥ v = 0 := by
    rw [hv, real_image] at ker
    ext i
    simpa [realGain] using congrFun ker i
  let w := v ∘ ρ
  have hw (d) : y (ρ d) = (w d : ℝ) := by rw [hv]; rfl
  have eq : x = w ∘ Sum.inl := by
    ext i
    have hi : y (ρ (.inl i)) = (x i : ℝ) := congrFun proj i
    exact_mod_cast (hi.symm.trans (hw (.inl i)))
  rw [active_eq proj, eq] at vis
  rw [eq] at hx
  obtain ⟨joint, pins⟩ := (extn.int v).mp hk
  obtain ⟨z, hz, lab, trace⟩ := joint H.u (mem_univ _)
  have src : H.Source w z :=
    ⟨joint, pins, hx.1.1, fun a ↦ by
      change 0 ≤ (w ∘ Sum.inl) a
      rcases hx.1.2.1 a with e|e <;> rw [e]; decide, hz, lab, trace⟩
  refine ⟨z, ⟨hz, src.offers ρ hw clean, src.detect tree hx vis⟩, ?_, ?_⟩
  · intro r i
    have le : |y (tag ρ r i)| ≤ 1 := by
      rcases unit (tag ρ r i) with h|h <;> simp [h]
    have hi : |(((H.ports ρ).read z r i : ℤ) : ℝ)| ≤ 1 :=
      (src.bound ρ hw r i).trans le
    exact_mod_cast hi
  · intro r i nz
    apply (unit _).resolve_left
    intro h
    have le := src.bound ρ hw r i
    change y (tag ρ r i) = 0 at h
    rw [h, abs_zero] at le
    exact nz (by change (H.slot r).trace z i = 0; simpa using le)

end GroupOptimization.GeneralDeltaIP.Packing.Hub
