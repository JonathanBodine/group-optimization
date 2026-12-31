import GeneralDeltaIP.DeviceRegular.Basic
import GeneralDeltaIP.MarkStar.Results

/-! # Regularity under the star and triangle operations on three fixed labels -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Function
open scoped Classical

variable {E : Type} {e : Fin 3 → E}

open Replication

namespace Star

abbrev Rest (e : Fin 3 → E) := ↥(Set.range e)ᶜ

def input (e : Fin 3 → E) : Rest e ⊕ Fin 3 → E :=
  Sum.elim Subtype.val e

/-- The differences are ordered by the pairs 01, 02, 12, so the
corresponding omitted indices are 2, 1, 0. -/
def output (e : Fin 3 → E) : Rest e ⊕ Fin 3 → E :=
  Sum.elim Subtype.val (fun j ↦ e j.rev)

theorem surj (e : Fin 3 → E) : Surjective (output e) := by
  intro i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact ⟨.inr j.rev,congrArg e (Fin.rev_rev j)⟩
  exact ⟨.inl ⟨i,h⟩,rfl⟩

theorem free (e : Fin 3 → E) :
    read (ZMod 2) (input e) (shift e) =
      Sum.elim (0 : Bits (Rest e)) (1 : Bits (Fin 3)) := by
  funext i
  cases i with
  | inl i => exact Set.indicator_of_notMem i.property _
  | inr j => exact shift_on _ _

theorem intertwine (e : Fin 3 → E) (x : Bits E) :
    read (ZMod 2) (output e) (omitOne e x) =
      Mark.deltaMap (Rest e) (read (ZMod 2) (input e) x) := by
  funext i
  cases i with
  | inl i =>
    change omitOne e x i.val = x i.val
    rw [omitOne_apply,shift,Set.indicator_of_notMem i.property,mul_zero,add_zero]
  | inr j =>
    change omitOne e x (e j.rev) = Mark.differences (x ∘ e) j
    rw [omitOne_apply,shift_on,mul_one]
    exact (by decide : ∀ (v : Bits (Fin 3)) (l : Fin 3),
      v l.rev + (v 0 + v 1 + v 2) = Mark.differences v l) (x ∘ e) j

theorem commute (U : Space E) (e : Fin 3 → E) :
    copies (U.map (omitOne e)) (output e) =
      (copies U (input e)).map (Mark.deltaMap (Rest e)) := by
  unfold copies
  rw [← Submodule.map_comp,← Submodule.map_comp]
  exact congrArg (fun h ↦ U.map h) (LinearMap.ext (intertwine e))

end Star

theorem starRegular : StarRegular := by
  intro E _ U e _ free reg
  have h := Mark.starToTriangle _ (regular (Star.input e) reg) ⟨_,free,Star.free e⟩
  rw [← Star.commute] at h
  obtain ⟨σ,right⟩ := (Star.surj e).hasRightInverse
  rw [← copies_leftInverse (U.map (omitOne e)) right]
  exact regular σ h

theorem triangleRegular : TriangleRegular := by
  intro E _ U e inj even reg
  have free : shift e ∈ dual U := by
    refine mem_dual.mpr fun x hx ↦ ?_
    rw [dotProduct_comm,shift_dot inj,even x hx]
  have eq : dual ((dual U).map (omitOne e)) = U.comap (omitOne e) := by
    ext x
    rw [mem_dual,Submodule.mem_comap]
    conv_rhs => rw [← dual_dual U,mem_dual]
    constructor
    · intro h y hy
      rw [← omitOne_symmetric inj]
      exact h _ ⟨y,hy,rfl⟩
    rintro h _ ⟨y,hy,rfl⟩
    rw [omitOne_symmetric inj]
    exact h y hy
  rw [← eq]
  exact (starRegular _ e inj free reg.dual).dual

end GroupOptimization.GeneralDeltaIP.Device
