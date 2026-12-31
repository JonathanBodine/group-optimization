import GeneralDeltaIP.ExchangeConstraint.Results
import GeneralDeltaIP.ExchangeCoordinates.Results
import GeneralDeltaIP.ExchangeSum.Results

/-! # Identifying the rational minor on the original and exchanged labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem toModel : ToModel := by
  intro F E V J _ _ _ _ a z D f L H s C inj proj ind rows
  have iff (u : Survive V D f → ℚ) (x : J → ℚ) :
      Sum.elim (diff ℚ (first a D f) (last z D f) u) x ∈ exchange L H f s ↔
      x = fun i ↦ C i ⬝ᵥ u :=
    (constraint a z D f L H s u x).trans
      (solve (off F (Steps D) ℚ (dual L) H) (along F ℚ D f) (rhs F ℚ a z D f) s C ind rows u x)
  constructor
  · intro i
    have zero : Sum.elim (diff ℚ (first a D f) (last z D f) 1) (0 : J → ℚ) = 0 := by
      funext j
      cases j <;> simp [diff]
    have van := (iff 1 0).mp (by rw [zero]; exact Submodule.zero_mem _)
    simpa [dotProduct] using congrFun van.symm i
  apply le_antisymm
  · intro y hy
    obtain ⟨u,main,_⟩ := telescopes a z D f L H s inj proj y hy
    have form : Sum.elim (diff ℚ (first a D f) (last z D f) u) (y ∘ Sum.inr) = y := by
      funext j
      cases j with
      | inl e => exact congrFun main.symm e
      | inr i => rfl
    have readings := (iff u (y ∘ Sum.inr)).mp (by rwa [form])
    rw [readings] at form
    exact ⟨u,form⟩
  rintro _ ⟨u,rfl⟩
  exact (iff u _).mpr rfl

end GroupOptimization.GeneralDeltaIP.PathExchange
