import GeneralDeltaChallenges.CliqueFano

/-! # The forbidden signed lift of the Fano block

Adapted from the private proof of `no_fano` in GroupOptimization.Matroid.R10R12.
That file predates the Lean module system, so `import all` cannot expose the proof.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix

private def ternary (k : ℤ) : Prop := k = 0 ∨ k = 1 ∨ k = -1

/-- The last column forces equal signs in the two nonzero terms of the
determinant on the first three columns. The absolute determinant is then two. -/
theorem no_fano_lift (A : Matrix (Fin 3) (Fin 4) ℤ) (hA : A.IsTotallyUnimodular)
    (hpat : A.map (fun z ↦ (z : ZMod 2)) = !![1,0,1,1; 1,1,0,1; 0,1,1,1]) : False := by
  let p : Fin 4 := 0
  let q : Fin 4 := 1
  let s : Fin 4 := 2
  let t : Fin 4 := 3
  have hc (j : Fin 4) := congrArg (fun B : Matrix (Fin 3) (Fin 4) (ZMod 2) ↦ B.col j) hpat
  have hp := hc p
  have hq := hc q
  have hs := hc s
  have ht := hc t
  have bit (i j) : ((A i j : ℤ) : (ZMod 2)) = 0 ↔ A i j = 0 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk]; cases k <;> decide
  have sign (i j) (hh : ((A i j : ℤ) : (ZMod 2)) = 1) : A i j = 1 ∨ A i j = -1 := by
    obtain ⟨k,hk⟩ := hA.apply i j; rw [← hk] at hh ⊢; cases k <;> first | decide | exact (zero_ne_one hh).elim
  have zeroP : A 2 p = 0 := (bit ..).mp (congrFun hp 2)
  have zeroQ : A 0 q = 0 := (bit ..).mp (congrFun hq 0)
  have zeroS : A 1 s = 0 := (bit ..).mp (congrFun hs 1)
  have minor2 (i k : Fin 3) (j l : Fin 4) : ternary (A i j * A k l - A i l * A k j) := by
    obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 2 ![i,k] ![j,l]
    rw [det_fin_two] at hd; change (d : ℤ) = A i j * A k l - A i l * A k j at hd
    rw [← hd]; unfold ternary; cases d <;> decide
  have compat (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) (hm : ternary (a*d-c*b)) : a*d = c*b := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      rcases hd with rfl|rfl <;> norm_num [ternary] at *
  have st (i : Fin 3) : A i t = 1 ∨ A i t = -1 := sign i t (by fin_cases i <;> exact congrFun ht _)
  have sp := sign 0 p (congrFun hp 0)
  have sq := sign 1 q (congrFun hq 1)
  have ss := sign 2 s (congrFun hs 2)
  have h1 := compat _ _ _ _ sp (sign 1 p (congrFun hp 1)) (st 0) (st 1) (minor2 0 1 p t)
  have h2 := compat _ _ _ _ sq (sign 2 q (congrFun hq 2)) (st 1) (st 2) (minor2 1 2 q t)
  have h3 := compat _ _ _ _ ss (sign 0 s (congrFun hs 0)) (st 2) (st 0) (minor2 2 0 s t)
  have nz (a : ℤ) (ha : a = 1 ∨ a = -1) : a ≠ 0 := by omega
  have heq : A 0 p * A 1 q * A 2 s = A 0 s * A 1 p * A 2 q := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ (st 1)) (nz _ (st 2))) (nz _ (st 0)))
    calc _ = (A 0 p * A 1 t) * (A 1 q * A 2 t) * (A 2 s * A 0 t) := by ring
         _ = _ := by rw [h1,h2,h3]; ring
  obtain ⟨d,hd⟩ := (isTotallyUnimodular_iff A).mp hA 3 id ![p,q,s]
  rw [det_fin_three] at hd
  simp only [submatrix_apply,id_eq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    zeroP,zeroQ,mul_zero,zero_mul,add_zero,sub_zero] at hd
  change (d : ℤ) = A 0 p * A 1 q * A 2 s - A 0 p * A 1 s * A 2 q + A 0 s * A 1 p * A 2 q at hd
  rw [zeroS,mul_zero,zero_mul,sub_zero,← heq] at hd
  have := mul_ne_zero (mul_ne_zero (nz _ sp) (nz _ sq)) (nz _ ss)
  cases d <;> simp at hd <;> omega

end GroupOptimization.GeneralDeltaIP.Clique
