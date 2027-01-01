import GeneralDeltaIP.Paper6.SignedLoss

/-! # Component formula for a signed catalogue of full rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open Stable.Box (act atLit)
open scoped Classical
open private opposite from GeneralDeltaIP.Paper6.SignedUpper

variable {t m c : ℕ} {A : Mat ℤ m t} {B : Fin c → Finset (Fin t)} {p : Fin c → ℕ}
  (h : Components A B)

include h in
theorem bad_unmarked (s : ∀ e, Simple (A e)) (li : LinearIndependent ℚ (overQ A).col)
    (k : Fin c) (u : ¬ Marked A (B k)) : ¬ Balanced (physical A) (B k) := by
  obtain ⟨J,nz,_⟩ := minimum li
  rintro ⟨d,ok⟩
  let x := fun i ↦ if i ∈ B k then act (d i) (1 : ℤ) else 0
  have hx : A.submatrix J id *ᵥ x = 0 := by
    funext r
    change A (J r) ⬝ᵥ x = 0
    rcases s (J r) with z | ⟨i,e⟩ | ⟨i,j,ne,e⟩
    · rw [z,zero_dotProduct]
    · have hi : i.1 ∉ B k := fun hi ↦ u ⟨J r,i,hi,e⟩
      rw [e,unit_dot]
      simp [x,atLit,act,hi]
    rw [e,add_dotProduct,unit_dot,unit_dot]
    have link : (physical A).ban i j := ⟨ne,(J r,true),e⟩
    have eq := h.closed k i j link
    by_cases hi : i.1 ∈ B k
    · have hj := eq.mp hi
      simp only [atLit,x,ite_eq_left hi,ite_eq_left hj]
      exact opposite (ok i j hi hj link)
    have hj := mt eq.mpr hi
    simp [atLit,x,hi,hj,act]
  have zero : x = 0 := (mulVec_injective_of_det_ne_zero nz) (hx.trans (mulVec_zero _).symm)
  obtain ⟨i,hi⟩ := h.live k
  have z := congrFun zero i
  simp [x,hi,act] at z
  split at z <;> norm_num at z

include h in
theorem unmarked_pos (s : ∀ e, Simple (A e)) (li : LinearIndependent ℚ (overQ A).col)
    (q : ∀ i, Maximum A (B i) (p i)) (k : Fin c) (u : ¬ Marked A (B k)) : 0 < p k :=
  (q k).2 (fun _ : Fin 1 ↦ B k)
    ⟨fun _ _ ne ↦ False.elim (ne (Subsingleton.elim ..)),
      fun _ ↦ ⟨Subset.rfl,bad_unmarked h s li k u⟩⟩

include h in
theorem loss_sum (s : ∀ e, Simple (A e)) (li : LinearIndependent ℚ (overQ A).col)
    (q : ∀ i, Maximum A (B i) (p i)) : loss A = ∑ i, eta A (B i) (p i) := by
  rw [loss_count h s]
  unfold Unmarked
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases mark : Marked A (B i)
  · simp [eta,mark]
  simp [eta,mark,unmarked_pos h s li q i mark]

theorem componentSpectrum : ComponentSpectrum := by
  intro m t c A s li B p h q
  rw [(rawSpectrum A s li (pack_sum h q)).2.2,loss_sum h s li q]
  congr 1
  apply Nat.sub_eq_of_eq_add
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (Nat.sub_add_cancel (show eta A (B i) (p i) ≤ p i by
    unfold eta
    split
    · exact ‹0 < p i ∧ _›.1
    exact Nat.zero_le _)).symm

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
