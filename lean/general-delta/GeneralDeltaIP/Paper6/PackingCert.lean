import GeneralDeltaIP.Paper6.PackingDecisions

/-! # Verifying the sparse certificate returned by the second LP -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Matrix Polyhedra IP

variable {n m : ℕ} {G : Stable.Graph (Fin n)} {w : Fin n → ℤ}
    {T : Fin m → Item (Fin n)} {x : Fin m → ℚ}


open WalkLP

variable {k : ℕ} {Z : Solution (Fin n)}

theorem loss_bound (s : Supported G univ w) (simple : ∀ v, ¬ G.adj v v)
    (pack : Pack G univ k) (cert : (model G univ w).Cert Z)
    (p : Fin n → ℚ) (pay : Covers (menu G Z) p)
    (Y) (opt : Stable.Optimum G univ w Y) :
    ((∑ v, w v : ℤ) - 2 * ∑ v ∈ Y, w v : ℚ) ≤ 16 * k * ∑ v, p v * w v := by
  obtain ⟨B,sub,ind,le⟩ := paidGap G univ w k pack s Z cert
  have better := (le_alpha (w := w) sub ind).trans_eq opt.2.2.symm
  have strong : (Z.q : ℤ) * ((∑ x, w x) - 2 * ∑ x ∈ Y, w x) ≤ 32 * k * ∑ z, amount Z z :=
    (mul_le_mul_of_nonneg_left (by omega) (by positivity : (0 : ℤ) ≤ Z.q)).trans le
  have cast : (Z.q : ℚ) * ((∑ x, w x : ℤ) - 2 * ∑ x ∈ Y, w x : ℚ) ≤
      32 * k * ∑ z, (amount Z z : ℚ) := by exact_mod_cast strong
  apply le_of_mul_le_mul_left _ (by exact_mod_cast cert.denom : (0 : ℚ) < Z.q)
  refine cast.trans ?_
  linarith [mul_le_mul_of_nonneg_left (menu_le pay simple cert) (Nat.cast_nonneg (α := ℚ) k)]

theorem decode (s : Supported G univ w) (simple : ∀ v, ¬ G.adj v v)
    (pack : Pack G univ k) (cert : (model G univ w).Cert Z)
    {v : Value} (ans : LPReply (mat (menu G Z)) (intVec ℚ (rhs (slots n).n w))
      (intVec ℚ (gain (menu G Z))) v) :
    ∃ (a : Fractions (slots n).n) (b : Fractions (count n (slots n).n)),
      v = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions a) (.fractions b)) ∧
      Certificate G w k (menu G Z) a.val := by
  rcases ans with ⟨_,_,no⟩|⟨_,d,_,_,ray,hp⟩|⟨a,b,eq,pr,nn,du,tight,vtx⟩
  · exact False.elim (no_farkas s simple no)
  · exact False.elim (hp.not_ge (bounded (menu_ok cert) ray))
  have vertex := vtx (full (menu G Z))
  have feasible := feasible pr
  refine ⟨a,b,eq,feasible.1,fun j h ↦ (menu_ok cert j).resolve_right (used vertex h),
    sparse vertex,feasible.2,?_⟩
  rw [dot_rhs,weighted] at tight
  intro Y h
  rw [tight]
  exact loss_bound s simple pack cert _ (covers_of_dual nn du) Y h

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
