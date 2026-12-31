import GeneralDeltaIP.ExteriorPin.Basic
import GeneralDeltaIP.ExteriorVertex.Results
import GeneralDeltaIP.RepairVertical.Results

/-! # Reindexing marks pinned to the selected gaps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

private theorem push_on_range [Fintype M] [Fintype N] [Nonempty N] (u : N → M)
    (one : Injective u) (x : Bits M) (pin : ∀ i ∉ Set.range u, x i = 0) :
    push (invFun u) x = Replication.read (ZMod 2) u x := by
  have same (z : Bits N) : push (invFun u) x ⬝ᵥ z = Replication.read (ZMod 2) u x ⬝ᵥ z := by
    rw [pushDot]
    symm
    refine Fintype.sum_of_injective u one _ _ ?_ ?_
    · intro i hi
      rw [pin i hi,zero_mul]
    intro j
    change x (u j) * z j = x (u j) * z (invFun u (u j))
    rw [leftInverse_invFun one j]
  exact funext fun i ↦ by simpa using same (Pi.single i 1)

private theorem map_same (W : Space M) (a b : Bits M →ₗ[ZMod 2] Bits N)
    (eq : ∀ x ∈ W, a x = b x) : W.map a = W.map b := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(eq x hx).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,eq x hx⟩

theorem pinReadRepair : PinReadRepair := by
  intro E M N _ _ _ _ u T k one h
  let D : Set (E ⊕ M) := Sum.inr '' (Set.range u)ᶜ
  have near : repair (center T D) k := by
    obtain ⟨R,ev,gen,cost⟩ := h
    exact ⟨center R D,fun x hx ↦ ev x (mem_cut.mp hx).1,pinMarks R _ gen,
      (distance_inf_le T R _).trans cost⟩
  have eq : pinRead u T = gaps (center T D) (push (invFun u)) := by
    apply map_same
    intro x hx
    have pin (i) (hi : i ∉ Set.range u) : marks E M x i = 0 :=
      (mem_cut.mp hx).2 _ ⟨i,hi,rfl⟩
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (congrFun (push_on_range u one (marks E M x) pin) j).symm
  rw [eq]
  exact pushRepair _ _ _ near

theorem restrictBoth : RestrictBoth := by
  intro E _ m n u p T k spec h
  rcases h with h|h
  · exact Or.inl (restrictVertex p T k h)
  right
  rw [restrictGaps u p T spec]
  exact pinReadRepair u _ _ u.injective h

end GroupOptimization.GeneralDeltaIP.Exterior
