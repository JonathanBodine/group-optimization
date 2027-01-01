import GeneralDeltaIP.AstraPacking.Band
import GeneralDeltaIP.AstraPacking.Useful
import GeneralDeltaIP.AstraPacking.Net

/-! # Within a strip all useful pins are at bounded distance -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}
open CutSystem

variable {a b r C d : ℝ}

omit [Fintype G] in
theorem tests (mono : Monotone h) (le : a ≤ b) (lo : Safe h f S H a) (hi : Safe h f S H b) :
    let g := fun x : band h a b ↦ f x
    value g univ ∈ H ∧ ∀ X, Up X → value g X ∈ S ∧ -value g Xᶜ ∈ S := by
  let g := fun x : band h a b ↦ f x
  have total : value f (cap h a) = value f (cap h b) + value g univ := by
    simpa [trim] using split (h := h) le univ f
  refine ⟨?_,?_⟩
  · have m := lo.1
    rw [total] at m
    simpa using H.sub_mem m hi.1
  intro X up
  obtain ⟨v,e⟩ := joins (f := f) mono le up
  constructor
  · have m := hi.2 a b _ v (Or.inl le_rfl)
    rw [e,add_sub_cancel_left] at m
    exact m
  · have m := lo.2 a b _ v (Or.inr le_rfl)
    rw [e,total,add_sub_add_left_eq_sub] at m
    change value g X - value g univ ∈ S at m
    unfold value at m
    rw [← sum_add_sum_compl X g] at m
    simpa [value,g] using m

omit [Fintype G] in
theorem distance (ctl : Control X w f H h r C) (nn : ∀ i, 0 ≤ w i)
    (pos : 0 ≤ C) (width : b - a ≤ d)
    {x y z t : V} (hx : x ∈ band h a b) (hy : y ∈ band h a b)
    (hz : z ∈ band h a b) (ht : t ∈ band h a b)
    (zx : z ≤ x) (yt : y ≤ t) (mz : f z ∉ H) (mt : f t ∉ H) :
    cutDistance X w x y ≤ 4*d + r + C*d := by
  have between (u v) (hu : u ∈ band h a b) (hv : v ∈ band h a b) :
      |h u - h v| ≤ d := by
    have h1 := band_mem.mp hu
    have h2 := band_mem.mp hv
    rw [abs_le]
    constructor <;> linarith
  have mid := (ctl.essential z t mz mt).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (between _ _ hz ht) pos))
  have head := ctl.compare _ _ zx
  have tail := ctl.compare _ _ yt
  rw [CutSystem.dist_comm z x] at head
  rw [CutSystem.dist_comm y t] at tail
  linarith [between _ _ hz hx,between _ _ hy ht,
    dist_triangle (S := X) nn x z y,dist_triangle (S := X) nn z t y]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
