import GeneralDeltaChallenges.DeviceFrame
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.Replication.Read

/-! # Scalar readings supported by a singleton or a triangle -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Block Function Finset
open scoped Classical

variable {E M C : Type} {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Pins

open Replication

/-- Restrict the scalar reading to a chosen list of mark coordinates.
Only the kernel condition on the list is needed. -/
theorem reading {n : ℕ} (e : Fin n → M) {S : Set M} (cover : S ⊆ Set.range e)
    {a : Bits E →ₗ[ZMod 2] ZMod 2}
    (kill : ∀ x ∈ Y, (∀ j ∈ S, f x j = 0) → a x = 0) :
    ∃ σ : Bits (Fin n), ∀ x ∈ Y, a x = (f x ∘ e) ⬝ᵥ σ := by
  apply Clique.Scalar.potential (f := (read (ZMod 2) e).comp f)
  intro x hx eq
  apply kill x hx
  intro j hj
  obtain ⟨i,rfl⟩ := cover hj
  exact congrFun eq i

theorem three (σ : Bits (Fin 3)) :
    (∀ v : Bits (Fin 3), v 0 + v 1 + v 2 = 0 → v ⬝ᵥ σ = 0) ∨
    ∃ j, ∀ v : Bits (Fin 3), v 0 + v 1 + v 2 = 0 → v ⬝ᵥ σ = v j := by
  simp only [dotProduct,Fin.sum_univ_three]
  revert σ
  decide

end Pins

theorem oneReading : OneReading := by
  intro E M _ _ Y f S a shape kill
  rcases shape with small | ⟨e,_,rfl,even⟩
  · by_cases pos : S.Nonempty
    · obtain ⟨j,hj⟩ := pos
      let e : Fin 1 → M := fun _ ↦ j
      obtain ⟨σ,dot⟩ := Pins.reading e (fun i hi ↦ ⟨0,small hj hi⟩) kill
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (σ 0) with zero | one
      · exact .inl fun x hx ↦ by simp [dot x hx,dotProduct,zero]
      exact .inr ⟨j,hj,fun x hx ↦ by simp [dot x hx,dotProduct,one,e]⟩
    exact .inl fun x hx ↦ kill x hx fun j hj ↦ (pos ⟨j,hj⟩).elim
  obtain ⟨σ,dot⟩ := Pins.reading e Set.Subset.rfl kill
  rcases Pins.three σ with zero | ⟨j,eq⟩
  · exact .inl fun x hx ↦ (dot x hx).trans (zero _ (even _ ⟨x,hx,rfl⟩))
  exact .inr ⟨e j,⟨j,rfl⟩,fun x hx ↦ (dot x hx).trans (eq _ (even _ ⟨x,hx,rfl⟩))⟩

end GroupOptimization.GeneralDeltaIP.Device
