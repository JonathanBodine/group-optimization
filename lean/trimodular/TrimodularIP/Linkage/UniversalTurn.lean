import TrimodularIP.Linkage.Forced
import TrimodularIP.Sites.Shift

/-! # Recession rays at a lift with a universal hit -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem universal_turn (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i)
    (hu : Universal D I (centered F k) i) (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (he : centered F k (realVec r) = -1) : Turn D I x (realVec r) := by
  have hc : Corner D I x :=
    fun y hy hz ↦ (pivot_lift h hi hx).2 y hz (mem_kernel.mp hy _ hi)
  obtain ⟨d,hd,hm,hn⟩ := hc.turn hk (fun i _ ↦ hr.nonneg i)
    (show centered F k (realVec r) < 0 by linarith)
  have hd' := (hd.ternary h k).resolve_right (by rintro (e|e) <;> linarith)
  have hpos : 0 ≤ realMat D *ᵥ d := by
    obtain ⟨q,hq,rfl⟩ := hx
    exact (hd.recession h hi hq hu hn).1
  have hav := hd.avoids h hi hx (fun _ he ↦ he) (universal_apply hu hx) hd' hpos
  rw [hd.align h hm hr hav]
  exact hd

theorem universal_miss (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i)
    (hu : Universal D I (centered F k) i) (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (he : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = 1) :
    centered F l x = -1/3 := by
  have ht := universal_turn h hi hx hu hr hk he
  exact (lift_value h hx l).resolve_left fun hh ↦
    ht.not_opposite h hi hx (fun _ he ↦ he) (universal_apply hu hx) hh he hl

end GroupOptimization.TrimodularIP.Linkage
