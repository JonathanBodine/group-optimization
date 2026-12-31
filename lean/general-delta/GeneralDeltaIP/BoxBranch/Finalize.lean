import GeneralDeltaIP.BoxBranch.Translate
import GeneralDeltaIP.GridDigits.Results
import GeneralDeltaIP.BoxCover.Results
import GeneralDeltaIP.BoxLP.Model

/-! # The branch that captures a perturbed optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open Matrix GroupSFM GroupSFM.Machine
open Clause (Literal)

variable {n m : ℕ} {C : System (Fin n)} {x t w : Fin n → ℤ} {L : Labelling.{0} n}

theorem bounds (h : holds C x) (i : Fin n) : -(C.k : ℤ) ≤ x i ∧ x i ≤ C.k := by
  have up (j) : atLit x j ≤ C.k := (h.1 j).trans (C.box j)
  exact ⟨neg_le.mp (up (i,false)), up (i,true)⟩

theorem lifted_region (h : holds C x) : region C (allLimits x) (lifted x) := by
  have he (j) : atLit (lifted x) j = ((atLit x j : ℤ) : ℚ) := by
    unfold atLit lifted act; split <;> simp
  refine ⟨fun j ↦ ?_,fun i j e ↦ ?_,fun j ↦ ?_⟩
  · rw [he]
    exact_mod_cast h.1 j
  · rw [he,he]
    exact_mod_cast h.2 i j e
  rw [he,allLimits]
  push_cast
  linarith

theorem tilted (w : Fin n → ℤ) (hx : feasible C L x) :
    ∃ y, feasible C L y ∧ wins C (tilt C.k w) L.γ y ∧ w ⬝ᵥ x ≤ w ⬝ᵥ y := by
  have finite : {z | feasible C L z}.Finite :=
    (Set.Finite.pi (fun _ : Fin n ↦ Set.finite_Icc (-(C.k : ℤ)) (C.k : ℤ))).subset
      (fun _ h i _ ↦ bounds h.1 i)
  have mem (y) : y ∈ finite.toFinset ↔ feasible C L y := Set.Finite.mem_toFinset _
  have xx := (mem x).mpr hx
  obtain ⟨y,hy,opt⟩ := exists_max_image finite.toFinset (fun z ↦ tilt C.k w ⬝ᵥ z) ⟨x,xx⟩
  have ok := (mem y).mp hy
  have small (z) (hz : holds C z) : restricts C.k z := by
    intro i
    have h := bounds hz i
    rw [abs_le]
    omega
  refine ⟨y,ok,⟨ok.1,?_⟩,?_⟩
  · exact fun z h g ↦ opt z ((mem z).mpr ⟨h,g.trans ok.2⟩)
  exact le_of_not_gt fun gt ↦ (opt x xx).not_gt
    ((gridDigits C.k w).2 _ _ (small _ ok.1) (small _ hx.1) gt)

theorem finalize : Finalize := by
  intro n m C w L g d t v a size enum lp localOpt win
  constructor
  · intro ha
    obtain ⟨j,hj⟩ := win.1 ha
    rw [← hj] at ha ⊢
    exact (localOpt j).1 ha
  intro x ok
  obtain ⟨y,good,top,le⟩ := tilted w ok
  have card : Fintype.card L.G ≤ g := by
    rw [Fintype.card_congr L.e.symm, Fintype.card_fin]
    exact size
  have feasibleY := lifted_region good.1
  obtain ⟨P,bound,hit⟩ := cover _ _ _ _ (gridDigits C.k w).1 top
    (bestExists _ _ _ ⟨_,feasibleY⟩)
  obtain ⟨j,hj⟩ := enum _ good.1 P (by omega)
  have branch : best C (limits C y P) (tilt C.k w) (grid (t j)) := by
    rw [← hj]
    exact lp j ⟨_,hj.symm ▸ relax feasibleY P⟩
  obtain ⟨yes,bd⟩ := (localOpt j).2 y good (hit _ branch)
  obtain ⟨ha,cmp⟩ := win.2 j yes
  exact ⟨ha,le.trans (bd.trans cmp)⟩

end GroupOptimization.GeneralDeltaIP.Stable.Box
