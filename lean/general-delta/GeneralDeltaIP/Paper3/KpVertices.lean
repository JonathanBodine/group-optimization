import GeneralDeltaIP.Paper3.KpTable

/-! # Terminal representatives modulo a common error space -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open PairRepair

variable {t : Fin r → T} {p : Bits E →ₗ[ZMod 2] Bits (Fin r)} {u : T → Bits (Fin r)}

open Finset

omit [Fintype M] in
theorem unit_support [DecidableEq M] (i : M) :
    support (Pi.single i (1 : ZMod 2)) = {i} := by
  ext j
  by_cases h : j = i <;> simp [h]

omit [Fintype M] in
theorem unit_weight [DecidableEq M] (i : M) : wt (Pi.single i (1 : ZMod 2)) = 1 := by
  rw [wt,unit_support,Set.ncard_singleton]

theorem mod_unit (x : Bits (Fin r)) (W : Space (Fin r)) (size : 2^k*3 < r)
    (bound : finrank (ZMod 2) W ≤ k)
    (light : ∀ i, ∃ v ∈ W, wt (x + Pi.single i 1 - v) = 0 ∨ wt (x + Pi.single i 1 - v) = 2) :
    ∃ j, x - Pi.single j 1 ∈ W := by
  choose v mem hv using light
  let g (i) : W := ⟨v i,mem i⟩
  have count : (univ : Finset W).card * 3 < (univ : Finset (Fin r)).card := by
    rw [card_univ,card_univ,Fintype.card_fin,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bound)).trans_lt size
  obtain ⟨w,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := g) (fun _ _ ↦ mem_univ _) count
  let F := univ.filter fun i ↦ g i = w
  let y := x-w.val
  have small (i) (hi : i ∈ F) : wt (y + Pi.single i 1) = 0 ∨ wt (y + Pi.single i 1) = 2 := by
    have eq : v i = w.val := congrArg Subtype.val (mem_filter.mp hi).2
    rw [show y + Pi.single i 1 = x + Pi.single i 1 - v i by rw [eq]; unfold y; abel]
    exact hv i
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < F.card by change 3 < F.card at many; omega)
  have low := small a ha
  have dist := weight_triangle (y + Pi.single a 1) (Pi.single a 1)
  rw [add_assoc,twice,add_zero,unit_weight] at dist
  obtain ⟨i,hi,off⟩ : ∃ i ∈ F, i ∉ support y := by
    by_contra! all
    have le := Set.ncard_le_ncard (show (F : Set (Fin r)) ⊆ support y from fun i hi ↦ all i hi)
    rw [Set.ncard_coe_finset] at le
    change F.card ≤ wt y at le
    change 3 < F.card at many
    omega
  have h := small i hi
  have dis : Disjoint (support y) {i} := Set.disjoint_singleton_right.mpr off
  rw [weight_add,unit_support,sdiff_eq_self_iff_disjoint.mpr dis,sdiff_eq_self_iff_disjoint.mpr dis.symm,
    Set.ncard_singleton] at h
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show (support y).ncard = 1 by omega)
  have eq : y = Pi.single j 1 := Relations.bits_equal (hj.trans (unit_support j).symm)
  refine ⟨j,?_⟩
  rw [← eq,show x-y = w.val by unfold y; abel]
  exact w.property

theorem representatives (pot : Potentials L B q) (sc : Scores B t p u)
    (flag : nonregularity L ≤ k) (size : 2^cliqueBound k*3 < r) :
    ∃ (W : Space (Fin r)) (j : T → Fin r), finrank (ZMod 2) W ≤ cliqueBound k ∧
      ∀ a, u a - Pi.single (j a) 1 ∈ W := by
  obtain ⟨J,_,ch,_⟩ := chartOn (insideWords B) Set.univ
    (fun w _ h ↦ funext fun i ↦ h i trivial)
  obtain ⟨W,dim,_,light⟩ := charged_tables pot sc flag ch
  choose j hj using fun a ↦ mod_unit (u a) W size dim (light a)
  exact ⟨W,j,dim,hj⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
