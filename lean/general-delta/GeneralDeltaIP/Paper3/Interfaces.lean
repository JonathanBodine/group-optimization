import GeneralDeltaChallenges.Paper3Attachment
import GeneralDeltaIP.Glue.Results

/-! # Matching an even interface of size at most three -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations

variable {X Y : Type} {n : ℕ} {V : Space (Fin n ⊕ X)}

theorem evenInterface.sum (h : evenInterface V) {v : Bits (Fin n ⊕ X)} (hv : v ∈ V) :
    ∑ j, v (.inl j) = 0 :=
  (h (v ∘ Sum.inl)).mp ⟨v,hv,fun _ ↦ rfl⟩

theorem sum_two (x : Bits (Fin 2)) (h : ∑ i, x i = 0) : x 0 = x 1 := by
  have he : x 0 + x 1 = 0 := by simpa [Fin.sum_univ_succ] using h
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ he

theorem sum_three (x : Bits (Fin 3)) : (∑ i, x i = 0) ↔ x 2 = x 0 + x 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (by decide : ∀ a b c : ZMod 2, a + (b + c) = 0 ↔ c = a + b) _ _ _

theorem marker_triangle {V : Space (Fin 3 ⊕ X)} (h : evenInterface V) :
    Triangle V Sum.inl := by
  refine ⟨Sum.inl_injective, ?_⟩
  intro x y z
  constructor
  · rintro ⟨v, hv, rfl, rfl, rfl⟩
    exact (sum_three (v ∘ Sum.inl)).mp (h.sum hv)
  intro hz
  let w : Bits (Fin 3) := ![x, y, z]
  obtain ⟨v, hv, he⟩ := (h w).mpr ((sum_three w).mpr hz)
  exact ⟨v, hv, he 0, he 1, he 2⟩

theorem match_even [Fintype X] [Fintype Y] {U : Space Y} (a : Fin n → Y)
    (hV : Regular V) (hU : Regular U) (size : n ≤ 3) (hv : evenInterface V)
    (hu : ∀ x ∈ U, ∑ i, x (a i) = 0) :
    Regular (matching V U Sum.inl a) := by
  interval_cases n
  · have eq : matching V U Sum.inl a = Binary.directSum V U := by
      ext x
      simp [mem_matching]
    rw [eq]
    exact hV.directSum hU
  · have eq : matching V U Sum.inl a =
        matching V U (fun _ : Unit ↦ .inl 0) (fun _ : Unit ↦ a 0) := by
      ext x
      simp [mem_matching, Fin.forall_fin_one]
    rw [eq]
    exact hV.matching_edge hU _ _
  · have eq : matching V U Sum.inl a =
        matching V U (fun _ : Unit ↦ .inl 0) (fun _ : Unit ↦ a 0) := by
      ext x
      rw [mem_matching, mem_matching]
      refine ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2 0⟩, fun h ↦ ⟨h.1, ?_⟩⟩
      obtain ⟨hx, hy⟩ := mem_directSum.mp h.1
      intro i
      fin_cases i
      · exact h.2 ()
      have left := sum_two (fun j ↦ x (.inl (.inl j))) (hv.sum hx)
      have right := sum_two (fun j ↦ x (.inr (a j))) (hu _ hy)
      exact left.symm.trans ((h.2 ()).trans right)
    rw [eq]
    exact hV.matching_edge hU _ _
  exact hV.matching_triangle_weak hU (marker_triangle hv)
    (fun x hx ↦ (sum_three (x ∘ a)).mp (hu x hx))

end GroupOptimization.GeneralDeltaIP.Paper.S3
