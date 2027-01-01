import GeneralDeltaChallenges.AstraWalksImprove
import GeneralDeltaIP.Paper6.ShoreSteps

/-! # Extract a steepest change from the tilted LP -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone Flow.Cone.Tariff FiniteLP Paper.S6.Shore
open Moves
open scoped Classical

variable {n m : ℕ} {f : Fin m → Dart (Fin n)} {c x y z : Fin m → ℤ}

theorem alternative (f : Fin m → Dart (Fin n)) (c : Fin m → ℤ)
    (hx : bits x) (hy : bits y) (eq : flux f y = flux f x) :
    bits (toggle x y) ∧ flux (turn f x) (toggle x y) = 0 ∧
    cost c x ⬝ᵥ toggle x y = c ⬝ᵥ y - c ⬝ᵥ x := by
  have a := Moves.flux_add f x (toggle x y) hx
  have b := Moves.cost_add c x (toggle x y) hx
  rw [toggle_twice,eq] at a
  rw [toggle_twice] at b
  refine ⟨toggle_bits _ _ hy,?_,?_⟩
  · exact add_left_cancel ((add_zero (flux f x)).trans a).symm
  exact eq_sub_iff_add_eq'.mpr b.symm

theorem improvement : Improvement := by
  intro n m f c x hx
  refine ⟨trial_ok _ _,ternary _ _ _,?_⟩
  intro Z cert
  let z := extract (usage Z.y) (rate Z.x)
  have h := optimalDensity _ _ _ cert
  obtain ⟨b,flow,_,best⟩ := improving h
  rcases le_or_gt 0 (cost c x ⬝ᵥ z) with ge|neg
  · left
    refine ⟨ge,fun y by' eq ↦ ?_⟩
    obtain ⟨bu,fu,pr⟩ := alternative f c hx by' eq
    have bound := best _ bu fu
    rw [pr] at bound
    exact sub_nonneg.mp ((mul_nonneg (Int.natCast_nonneg _) ge).trans bound)
  right
  refine ⟨⟨b,flow,neg,?_⟩,toggle_bits x z b,?_,Moves.cost_add c x z hx⟩
  · intro u hu fu
    have a : rate Z.x < 0 := by
      by_contra! nn
      have ze : z = 0 := by funext; simp [z,extract,not_lt.mpr nn]
      simp [ze] at neg
    obtain ⟨_,_,_,eq⟩ := Tariff.choose h a
    exact average h b eq hu fu
  change flux f (toggle x z) = _
  rw [Moves.flux_add _ _ _ hx]
  exact (congrArg (flux f x + ·) flow).trans (add_zero _)

theorem Steep.gap (h : Steep f c x z) (hx : bits x)
    (hy : bits y) (eq : flux f y = flux f x) :
    c ⬝ᵥ x - c ⬝ᵥ y ≤ m * (c ⬝ᵥ x - c ⬝ᵥ flip x z) := by
  obtain ⟨bu,fu,pr⟩ := alternative f c hx hy eq
  have d := h.2.2.1
  have b := mul_le_mul_of_nonpos_right (mass_bound bu).2 d.le
  have a := h.2.2.2 _ bu fu
  have pos : (1 : ℤ) ≤ gain z := by
    by_contra! he
    have ze : z = 0 := by
      ext i
      rcases h.1 i with l|l
      · exact l
      exact False.elim (by have := mass_pos h.1 l; omega)
    simp [ze] at d
  have l : (m : ℤ) * (cost c x ⬝ᵥ z) ≤ cost c x ⬝ᵥ toggle x y := by
    rcases le_total 0 (cost c x ⬝ᵥ toggle x y) with g|g
    · exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) d.le).trans g
    exact (b.trans a).trans (by simpa using mul_le_mul_of_nonpos_right pos g)
  rw [pr] at l
  have e : c ⬝ᵥ flip x z = c ⬝ᵥ x + cost c x ⬝ᵥ z := Moves.cost_add _ _ _ hx
  rw [e]
  linarith

end GroupOptimization.GeneralDeltaIP.AstraWalks
