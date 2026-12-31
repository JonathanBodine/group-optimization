import GeneralDeltaIP.Augment.Coordinates
import GeneralDeltaIP.Augment.Matrix

/-! # Exact binary recovery from a single marker

For the augmented chart the marker reads the first coefficient. Forgetting
it gives all the projected rows and loses no parameter. Setting it to zero
leaves precisely the private rows.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Matrix Module Saturation Cap

namespace Augment

variable {ι : Type} {n : ℕ} {A : Matrix (Fin n) ι ℤ} {w : ι → ℤ}

theorem projection (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) :
    Replication.copies (Binary.rowSpace (marked w A)) Sum.inl = Binary.rowSpace (stack w A) := by
  rw [Replication.copies, Binary.rowSpace, Submodule.map_span, ← Set.range_comp]
  rfl

theorem nonloop (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) :
    Binary.Nonloop (Binary.rowSpace (marked w A)) (.inr ()) := by
  intro c
  let M := (marked w A).map (Int.castRingHom (ZMod 2))
  refine ⟨c • M.row 0, (Binary.rowSpace (marked w A)).smul_mem c
    (Submodule.subset_span ⟨0, rfl⟩), ?_⟩
  simp [M, marked]

theorem zero_marker (w : ι → ℤ) (A : Matrix (Fin n) ι ℤ) (x : ι → ZMod 2) :
    Sum.elim x (0 : Unit → ZMod 2) ∈ Binary.rowSpace (marked w A) ↔
      x ∈ Binary.rowSpace A := by
  simp only [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, ht⟩
    have h0 : t 0 = 0 := by
      simpa [Fin.sum_univ_succ, Finset.sum_apply, marked] using congrFun ht (.inr ())
    refine ⟨fun i => t i.succ, ?_⟩
    funext j
    simpa [Fin.sum_univ_succ, Finset.sum_apply, h0, marked] using congrFun ht (.inl j)
  · rintro ⟨t, ht⟩
    refine ⟨Fin.cons 0 t, ?_⟩
    funext j
    cases j with
    | inl j =>
      simpa [Fin.sum_univ_succ, Finset.sum_apply, marked] using congrFun ht j
    | inr j => simp [Finset.sum_apply, marked]

theorem no_coloop [Fintype ι] (hu : ¬ 2 ∣ content (stack w A)) (b : Unit → ZMod 2)
    (hb : Sum.elim (0 : ι → ZMod 2) b ∈ Binary.rowSpace (marked w A)) : b = 0 := by
  rw [Binary.rowSpace, Submodule.mem_span_range_iff_exists_fun] at hb
  obtain ⟨t, ht⟩ := hb
  have hz : ∑ i, t i • ((stack w A).map (Int.castRingHom (ZMod 2))).row i = 0 := by
    funext j
    simpa [marked, Finset.sum_apply] using congrFun ht (.inl j)
  have h0 := Fintype.linearIndependent_iff.mp (binary_independent_of_odd_content hu) t hz
  funext j
  simpa [h0] using (congrFun ht (.inr j)).symm

theorem odd_of_unit [Fintype ι] {J : Fin n → ι} (hu : magnitude A J = 1) :
    ¬ 2 ∣ content A := by
  intro h
  have hd := h.trans (content_dvd A J)
  rw [hu] at hd
  omega

end Augment

open Augment

theorem orderOneAugmentation : OrderOneAugmentation := by
  intro ι _ S P h hs hp hd
  obtain ⟨n, A, J, hA, _, hJ⟩ := exists_tu_presentation_of_atMost_one hs
  have hu : magnitude A J = 1 := by simp [magnitude, hJ]
  obtain ⟨w, e, hw, he, hj⟩ := residual_row (J := J) ⟨A, hA, by omega⟩ hs hp h hd
  have hv := stack_unit hJ he hj
  have hP := stack_presents hA h hw hd hv
  have ht := marked_tu hJ hj (full_bound hA hs hu) (full_bound hP hp hv)
  refine ⟨Binary.rowSpace (marked w A), ⟨_, _, ht, rfl⟩, nonloop w A, ?_, ?_,
    no_coloop (odd_of_unit hv)⟩
  · rw [projection, rowSpace_eq_modTwo_of_odd_content hP (odd_of_unit hv)]
  · intro x
    rw [zero_marker, rowSpace_eq_modTwo_of_odd_content hA (odd_of_unit hu)]

end GroupOptimization.GeneralDeltaIP
