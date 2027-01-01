import GeneralDeltaIP.AstraPlanar.Partition
import GeneralDeltaIP.FlowScalar.Rectangle

/-! # The unique staircase over a rectangle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

theorem route {A B : ℕ} {H} (hA : A ≤ m) (hB : B ≤ p) (h : Admissible p m (rect p B A) H)
    (e : Arc p m) : wire H e = 1 ↔ ∃ s, 1 ≤ s ∧ s ≤ min A B ∧ bend A B s e := by
  rcases e with ⟨r,a,k⟩
  fin_cases k <;> simp [wire,rect_height hB hA h,bend] <;> constructor
  · intro h
    exact ⟨B-r.val,by omega⟩
  · rintro ⟨s,g⟩; omega
  · intro h
    exact ⟨A-a.val,by omega⟩
  · rintro ⟨s,g⟩; omega
  · intro h
    exact ⟨min (B-r.val) (A-a.val),by omega⟩
  · rintro ⟨s,g⟩; omega

theorem forced : Forced := by
  intro p m A B hA hB
  have s := rect_slots hB hA
  have ha := canonical_admissible s
  obtain ⟨hx,sel⟩ := wire_binary s ha
  refine ⟨_,hx,sel,?_,route hA hB ha⟩
  intro y hy sy
  have eq := (boundary hy).2
  rw [sy] at eq
  obtain ⟨H,h,rfl⟩ := (gridFlows y s).mp ⟨hy.1,eq⟩
  have he : H = canonical p (rect p B A) := by
    funext r a
    rw [rect_height hB hA h,rect_height hB hA ha]
  rw [he]

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
