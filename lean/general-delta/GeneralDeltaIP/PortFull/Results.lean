import GeneralDeltaChallenges.PortChart
import GeneralDeltaIP.Regularity.Lift

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Binary PortMinor PortSign Saturation

variable {E : Type} {r : ℕ}

private theorem rational [Fintype E] {T : Matrix (Fin r) E ℤ} (tu : T.IsTotallyUnimodular)
    (h : LinearIndependent Bin (T.map (Int.castRingHom Bin)).row) :
    LinearIndependent ℚ (rat T).row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank]
  change _ = finrank ℚ (Cap.rowSpace T)
  rw [← finrank_modTwo, (tu_lift tu).2, Binary.rowSpace, finrank_span_eq_card h]

private theorem zero_row {U : Matrix (Fin r) E ℤ} (tu : U.IsTotallyUnimodular)
    {i : Fin r} (h : (U.map (Int.castRingHom Bin)).row i = 0) : U.row i = 0 := by
  funext j
  have eq : (U i j : Bin) = 0 := congrFun h j
  change U i j = 0
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs] at eq ⊢
  cases s <;> revert eq <;> decide

private theorem tail {B : Table E r Bin} (v : B.valid)
    (x y : Bin) (c : Fin r → Bin)
    (h : x • B.a + (y • B.b + ∑ i, c i • B.T.row i) = 0) : ∀ j, c j = 0 := by
  obtain ⟨J, piv, ha, hb⟩ := v.1
  have entry (i j : Fin r) : B.T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) piv
  intro j
  simpa [ha, hb, sum_apply, entry] using congrFun h (J j)

private theorem both {B : Table E r Bin} (v : B.valid) (hb : B.b ≠ 0)
    (x y : Bin) (h : x • B.a + y • B.b = 0) : x = 0 ∧ y = 0 := by
  have cases2 : ∀ z : Bin, z = 0 ∨ z = 1 := by decide
  rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · exact (hb (by simpa using h)).elim
  · exact (hb (v.2.1 (by simpa using h))).elim
  apply (hb (v.2.2 _)).elim
  rw [one_smul, one_smul] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (funext fun i ↦ CharTwo.neg_eq (B.b i))

private theorem edgeTU {A : Table E r ℤ} (tu : A.signed) :
    (PortSign.append A.T A.a).IsTotallyUnimodular := by
  let f : Fin (r+1) → Fin (r+2) := Fin.cons 0 (fun i ↦ i.succ.succ)
  have eq : A.extended.submatrix f Sum.inl = PortSign.append A.T A.a := by
    ext i j
    cases i using Fin.cases <;> rfl
  exact eq ▸ tu.submatrix f Sum.inl

theorem full : Full := by
  intro E _ r A tu valid linked
  refine ⟨?_, linked⟩
  have basic : A.T.IsTotallyUnimodular :=
    tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  have mat : A.mat.IsTotallyUnimodular := tu.submatrix id Sum.inl
  by_cases ha : A.reduce.a = 0
  · have a : A.a = 0 := zero_row mat (i := 0) ha
    have b : A.b = 0 := zero_row mat (i := Fin.succ 0) (valid.2.1 ha)
    rw [a,b]
    refine .none basic (rational basic (Fintype.linearIndependent_iff.mpr ?_))
    intro c h
    exact tail valid 0 0 c (by rw [zero_smul, zero_smul, zero_add, zero_add]; exact h)
  by_cases hb : A.reduce.b = 0
  · have b : A.b = 0 := zero_row mat (i := Fin.succ 0) hb
    rw [b]
    refine .edge _ _ (edgeTU tu) (rational (edgeTU tu) (Fintype.linearIndependent_iff.mpr ?_))
    intro c h
    rw [Fin.sum_univ_succ] at h
    change c 0 • A.reduce.a + ∑ i, c i.succ • A.reduce.T.row i = 0 at h
    have off := tail valid (c 0) 0 (fun i ↦ c i.succ) (by simpa using h)
    intro i
    cases i using Fin.cases with
    | succ j => exact off j
    | zero =>
      simp [off] at h
      exact h.resolve_right ha
  refine .pair _ _ _ _ tu (rational mat (Fintype.linearIndependent_iff.mpr ?_))
  intro c h
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
  change c 0 • A.reduce.a + (c (Fin.succ 0) • A.reduce.b +
    ∑ i, c i.succ.succ • A.reduce.T.row i) = 0 at h
  have off := tail valid _ _ (fun i ↦ c i.succ.succ) h
  have top := both valid hb (c 0) (c (Fin.succ 0)) (by simpa [off] using h)
  intro i
  cases i using Fin.cases with
  | zero => exact top.1
  | succ j => cases j using Fin.cases with
    | zero => exact top.2
    | succ k => exact off k

end GroupOptimization.GeneralDeltaIP.PortChart
