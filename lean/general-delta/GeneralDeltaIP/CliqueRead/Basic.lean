import GeneralDeltaChallenges.CliqueClassModel
import GeneralDeltaIP.CliqueScalar.Basic
import GeneralDeltaIP.WingCost.Basic
import GeneralDeltaIP.Pair.Restrict

/-! # A dual description of the allowed public potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

variable [Fintype E] [Fintype M] {f : Bits E →ₗ[ZMod 2] Bits M}
    {tag : E → C} {p : M → M} {x : Bits E}

theorem on_pins (h : x ∈ center W P) {z : Bits E} (sub : support z ⊆ P) :
    z ⬝ᵥ x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz : z i = 0
  · rw [hz,zero_mul]
  rw [(Wing.mem_center_iff.mp h).2 i (sub hz),mul_zero]

theorem readPins : ReadPins := by
  intro E M _ _ A W P f duality
  constructor
  · intro x hx
    let g := dotProductBilin (ZMod 2) (ZMod 2) x
    have kill (z) (hz : z ∈ A) (zero : f z = 0) : g z = 0 := by
      have mem : z ∈ dual W := duality.ge ⟨hz,LinearMap.mem_ker.mpr zero⟩
      exact mem_dual.mp mem _ hx.1
    obtain ⟨y,hy⟩ := Scalar.potential kill
    have reads : Reads A f x y := fun z hz ↦ (dotProduct_comm z x).trans (hy z hz)
    refine ⟨y,mem_dual.mpr ?_,reads⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [← reads z hz.1]
    exact on_pins hx (Pair.mem_onSet.mp hz).2
  intro y hy
  let cut : Bits E →ₗ[ZMod 2] Bits E :=
    { toFun := fun v ↦ Pᶜ.indicator v
      map_add' := fun v w ↦ by ext i; by_cases hi : i ∈ P <;> simp [hi]
      map_smul' := fun a v ↦ by ext i; by_cases hi : i ∈ P <;> simp [hi] }
  let g := (dotProductBilin (ZMod 2) (ZMod 2) y).comp f
  have kill (v) (hv : v ∈ A) (zero : cut v = 0) : g v = 0 := by
    have sub : support v ⊆ P := by
      intro i hi
      by_contra out
      exact hi (by simpa [cut,out] using congrFun zero i)
    exact (dotProduct_comm y (f v)).trans
      (mem_dual.mp hy _ ⟨v,Pair.mem_onSet.mpr ⟨hv,sub⟩,rfl⟩)
  obtain ⟨x,hx⟩ := Scalar.potential kill
  have reads : Reads A f (cut x) y := by
    intro v hv
    rw [dotProduct_comm (f v) y,show y ⬝ᵥ f v = cut v ⬝ᵥ x from hx v hv]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ P <;> simp [cut,hi]
  refine ⟨cut x,Wing.mem_center_iff.mpr ⟨?_,fun i hi ↦ by simp [cut,hi]⟩,reads⟩
  rw [← dual_dual W,duality]
  apply mem_dual.mpr
  intro z hz
  rw [reads z hz.1,LinearMap.mem_ker.mp hz.2,zero_dotProduct]

end GroupOptimization.GeneralDeltaIP.Clique
