import GeneralDeltaIP.Paper2.BareissStages

/-! # Theorem 2.4(3), uniform Euclidean completion with bit-cost control -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

variable {r n k x : ℕ} {Q : Grid r n}

theorem complete (Q : Grid r n) (hr : 1 ≤ r) (h : r ≤ n) (prim : Cap.content Q = 1) :
    let a := algorithm Q hr h
    let x := allowance n (length Q) r
    IsUnit a.val ∧ Q * a.val = target r n ∧ a.Within (256*x^2) (2^x) := by
  let x := allowance n (length Q) r
  have u := (input_small Q r).data
  have z := zero_cost hr (hr.trans h) u
  have searchOK := search_cost u ∅
  obtain ⟨d,c,_⟩ := stages_ok prim h r le_rfl
  have out : Q * (stages h 0 ⟨Q,1⟩ r).val.U = target r n := by
    rw [d.prod]
    ext i j
    exact d.rows i (by omega) j
  dsimp only [algorithm]
  rw [zero_val]
  cases e : (search Q 0 ∅).val with
  | none =>
    exact False.elim (primitive_nonzero prim hr (by ext i j; exact search_none e i j (by simp)))
  | some a =>
    rcases a with ⟨i,j⟩
    have nz : Q i j ≠ 0 := (search_some e).2
    dsimp only
    rw [unit_val nz,identity_val]
    have I := identity_cost (hr.trans h) (Nat.one_le_pow x 2 (by decide))
    refine ⟨d.unit,out,(z.seq (searchOK.seq ((unit_cost (u i j) nz).seq
      (I.seq (c.seq (Run.control_cost 4 _)))))).time ?_⟩
    have mx : n+length Q+2 ≤ x := allowance_min _ _ _
    change 8+(32*(r*n)+4+(8+(2+n*n*15+(x+4)))) ≤ 256*x^2
    nlinarith [Nat.mul_le_mul_right n h,Nat.pow_le_pow_left (show n ≤ x by omega) 2]

theorem within_polynomial {a : Run (Grid n n)} (m : n+2 ≤ x)
    (cost : a.Within (256*x^2) (2^x)) :
    a.ops + a.bitCost (n+2).size ≤ x^20 ∧ a.storage ≤ x^20 := by
  have bits := (size_le (n+2)).trans m
  have c := Nat.add_le_add cost.ops (Nat.mul_le_mul cost.words bits)
  have big := Nat.mul_le_mul_left (x^3) (Nat.pow_le_pow_left (show 2 ≤ x by omega) 17)
  rw [← pow_add] at big
  change x^3*131072 ≤ x^20 at big
  have mono : x^2 ≤ x^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have p : x ≤ x^3 := Nat.le_self_pow (by decide) x
  constructor
  · exact c.trans (by nlinarith)
  have lt : (2:ℕ)^x < 2^(x+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^x := by positivity
    omega
  have s := Nat.size_le.mpr (cost.peak.trans_lt lt)
  unfold Run.storage
  nlinarith

theorem euclideanHNF : EuclideanHNF := by
  intro k _
  refine ⟨20^(k+2),?_⟩
  intro r n Q hr h hk prim
  obtain ⟨unit,out,cost⟩ := complete Q hr h prim
  have le : n+2 ≤ allowance n (length Q) r :=
    (show n+2 ≤ n+length Q+2 by omega).trans (allowance_min _ _ _)
  obtain ⟨time,bits⟩ := within_polynomial le cost
  have bound := allowance_mono (Nat.succ_le_succ hk) n (length Q)
  rw [allowance_succ n (length Q) r] at bound
  exact ⟨cost.valid,unit,out,time.trans bound,bits.trans bound⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
