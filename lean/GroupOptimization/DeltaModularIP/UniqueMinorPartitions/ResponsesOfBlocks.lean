import GroupOptimization.DeltaModularIP.Shared.Border.Cycle
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-! ## Statements in paper order -/

section

open Shared Shared.Border

private theorem responsesOfBlocks_aux_toeplitz (S T : Type) : BlockToeplitzZero S T := by
  intro d hd B U V hu hv
  let X := B + U
  let Y := B + V
  let Q := X⁻¹ * Y
  have ux : IsUnit X.det := isUnit_iff_ne_zero.mpr hu
  have ix := vecMul_injective_of_isUnit (X.isUnit_iff_isUnit_det.mpr ux)
  have uq : IsUnit Q := by
    apply (isUnit_iff_exists_inv).mpr
    refine ⟨Y⁻¹ * X, ?_⟩
    rw [show Q = _ from (rfl : Q = X⁻¹ * Y), ← mul_assoc, mul_assoc X⁻¹,
      Y.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hv), mul_one, X.nonsing_inv_mul ux]
  dsimp only
  constructor
  · change 1 ≤ 2 * orderOf Q ∧ ∑ j ∈ Finset.range (2 * orderOf Q), Q ^ j = 0
    have pos := uq.isOfFinOrder.orderOf_pos
    refine ⟨by omega, ?_⟩
    rw [two_mul, Finset.sum_range_add]
    simp only [pow_add, pow_orderOf_eq_one, one_mul]
    ext i j
    exact CharTwo.add_self_eq_zero _
  intro t ht zero
  change ∑ j ∈ Finset.range t, Q ^ j = 0 at zero
  obtain _ | n := t
  · omega
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let M := blockMatrix (n+1) B U V
  have obs (out : Matrix T (Fin d) (ZMod 2)) (inp : Matrix (Fin d) S (ZMod 2)) :
      obstruction (tile (asBand (⟨B,U,V,inp,out⟩ : UniqueMinor.Blocks d d S T)) (n+1)) := by
    let L := asBand (⟨B,U,V,inp,out⟩ : UniqueMinor.Blocks d d S T)
    apply bandZero L (n+1) ht rfl
    · exact fun x hx ↦ ix (hx.trans (zero_vecMul X).symm)
    intro x same
    let y (i : Fin (n+1)) := slice x i ᵥ* X
    have recur (i : Fin n) : y i.castSucc = y i.succ ᵥ* Q := by
      have e := difference L x i
      dsimp only at e
      rw [same i.castSucc i.succ, CharTwo.add_self_eq_zero] at e
      change 0 = y i.castSucc + slice x i.succ ᵥ* Y at e
      have xy : X * Q = Y := by rw [show Q = X⁻¹ * Y from rfl, ← mul_assoc, X.mul_nonsing_inv ux, one_mul]
      rw [show y i.succ = _ from (rfl : y i.succ = slice x i.succ ᵥ* X),
        vecMul_vecMul, xy]
      exact add_right_cancel (e.symm.trans (CharTwo.add_self_eq_zero _).symm)
    have form (i : Fin (n+1)) : y i = y (Fin.last n) ᵥ* Q ^ i.rev.val := by
      induction i using Fin.reverseInduction
      · simp
      · rename_i i ih
        have rev : i.castSucc.rev.val = i.succ.rev.val + 1 := by
          simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
          omega
        rw [recur, ih, vecMul_vecMul, rev, pow_succ]
    apply ix
    dsimp only
    rw [zero_vecMul, sum_vecMul]
    change ∑ i, y i = 0
    rw [← Equiv.sum_comp Fin.revPerm y]
    simp only [Fin.revPerm_apply]
    have f (i : Fin (n+1)) : y i.rev = y (Fin.last n) ᵥ* Q ^ i.val := by
      simpa only [Fin.rev_rev] using form i.rev
    simp_rw [f]
    rw [← vecMul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ Q ^ i), zero, vecMul_zero]
  have inj : Injective M.vecMul := by
    intro x y eq
    apply sub_eq_zero.mp
    apply (obs 0 0).2.2.1
    change (x - y) ᵥ* M = 0
    rw [sub_vecMul]
    exact sub_eq_zero.mpr eq
  have unit := M.isUnit_iff_isUnit_det.mp (vecMul_injective_iff_isUnit.mp inj)
  refine ⟨unit.ne_zero, ?_⟩
  intro out inp
  let Z := out.submatrix id (Prod.snd : Fin (n+1) × Fin d → _)
  ext t s
  obtain ⟨x, hx, silent⟩ := (obs out inp).2.2.2 t
  have eq : (Z * M⁻¹).row t = x := inj
    ((congrArg (fun A ↦ Matrix.row A t) (M.nonsing_inv_mul_cancel_right Z unit)).trans hx.symm)
  change ((Z * M⁻¹).row t ᵥ* inp.submatrix Prod.snd id) s = 0
  rw [eq]
  exact congrFun silent s

/-- Lemma D.27 (Responses of blocks). The block-Toeplitz criterion gives zero
response. The directed graph of a sufficiently long homogeneous family is acyclic,
with each entry of B₀ agreeing with B₊ or B₋. Monochromatic blocks are Ferrers. -/
theorem responsesOfBlocks {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (h : ℕ) (_hh : 1 ≤ h) (B : ChartData R C S T) (_hB : BorderedChart h B) :
    BlockToeplitzZero S T ∧
    (∀ {p q t : ℕ} (L : Blocks p q S T) (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C),
      2 * min p q ≤ t → Homogeneous B L rows cols →
        (∀ v, ¬ Relation.TransGen L.arc v v) ∧
        ∀ i j, L.B₀ i j = L.Bplus i j ∨ L.B₀ i j = L.Bminus i j) ∧
    MonochromaticFerrers B := by
  have validB : valid (asChart B) := validChart B _hB.2.2
  refine ⟨responsesOfBlocks_aux_toeplitz S T, ?_, ?_⟩
  · intro p q t L rows cols many fam
    have validL : valid (tile (asBand L) t) := by
      rw [← show pick (asChart B) (uncurry rows) (uncurry cols) = tile (asBand L) t from
        recurringBlocks B L rows cols fam]
      exact pickValid _ _ _ validB fam.1 fam.2.1
    obtain ⟨f, _, up, down⟩ := acyclic (asBand L) t (by simpa using many) validL
    have edge {i j} (a : L.arc i j) : f i < f j := by
      cases i <;> cases j
      · contradiction
      · exact up _ _ a
      · exact down _ _ a
      · contradiction
    have path {i j} (a : Relation.TransGen L.arc i j) : f i < f j := by
      induction a with
      | single e => exact edge e
      | tail _ e ih => exact ih.trans (edge e)
    refine ⟨fun v e ↦ (lt_irrefl _) (path e), ?_⟩
    intro i j
    by_contra! ne
    have bit : ∀ a b : ZMod 2, a ≠ b → a + b = 1 := by decide
    exact (up i j (bit _ _ ne.1)).not_ge (down i j (bit _ _ ne.2)).le
  · intro η θ i j hi hj
    have nest := ferrers (asChart B) θ i j validB (hi.trans hj.symm)
    refine ⟨?_, nest⟩
    rintro c d hc hd ⟨a,b,u,v⟩
    rcases nest with nest | nest
    · exact zero_ne_one (u.symm.trans (nest (a := c) ⟨hc,a⟩).2)
    · exact zero_ne_one (b.symm.trans (nest (a := d) ⟨hd,v⟩).2)

end
end GroupOptimization.DeltaModularIP
end
