import GeneralDeltaChallenges.SignRows
import GeneralDeltaIP.SignReply.Results

/-! # Reconstructing the signing one row at a time -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix Finset
open scoped Classical

variable {r n : ℕ}

private theorem fill_row (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ)
    (j : Fin r) : fill B i x j = if j = i then x else B j := rfl

private theorem fill_tu (B : Matrix (Fin r) (Fin n) ℤ) (i : Fin r) (x : Fin n → ℤ)
    (tu : (stack B x).IsTotallyUnimodular) : (fill B i x).IsTotallyUnimodular := by
  let f : Fin r → Fin (r+1) := fun j ↦ if j = i then 0 else j.succ
  have eq : fill B i x = (stack B x).submatrix f id := by
    ext k j
    by_cases h : k = i <;> simp [fill,f,h] <;> rfl
  rw [eq]
  exact tu.submatrix _ _

theorem stages_of (extensible : CanExtend) : Stages := by
  intro r n A t
  induction t with
  | zero =>
    rw [stage]
    constructor
    · intro i j
      simp
    rintro ⟨B,tu,_⟩
    have eq : (Matrix.of fun i j ↦ if False then B i j else 0) = 0 := by
      ext
      simp
    rw [← eq]
    exact maskRows tu (fun _ ↦ False)
  | succ t ih =>
    rw [stage]
    by_cases h : t < r
    · rw [dite_eq_left h]
      let i : Fin r := ⟨t,h⟩
      obtain ⟨signs,good⟩ := reply_ok (stage A t) (BinaryCode.nz (A i))
      constructor
      · intro j
        by_cases eq : j = i
        · subst j
          simpa [fill_row,i] using signs
        have ne : j.val ≠ t := fun e ↦ eq (Fin.ext e)
        have lt : j.val < t + 1 ↔ j.val < t := by omega
        simpa [fill_row,show j ≠ ⟨t,h⟩ from eq,lt] using ih.1 j
      intro ok
      exact fill_tu _ _ _ (good (extensible A _ i ok ih.1 (ih.2 ok)))
    rw [dite_eq_right h]
    refine ⟨fun i ↦ ?_,ih.2⟩
    have lt : i.val < t := by omega
    simpa [lt,Nat.lt_succ_of_lt lt] using ih.1 i

theorem stage_bound (h : Stages) (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (t : ℕ) (i : Fin r) (j : Fin n) : |stage A t i j| ≤ 1 := by
  have sign := (h A t).1 i j
  by_cases hit : j ∈ (if i.val < t then BinaryCode.nz (A i) else ∅)
  · rw [ite_eq_left hit] at sign
    exact sign.le
  rw [ite_eq_right hit] at sign
  rw [sign,abs_zero]
  decide

theorem signing_of (h : Stages) : Signing := by
  intro r n A
  have eq : (signed A).map (Int.castRingHom (ZMod 2)) = A := by
    ext i j
    change (stage A r i j : ZMod 2) = A i j
    have sign := (h A r).1 i j
    rw [ite_eq_left i.isLt] at sign
    by_cases zero : A i j = 0
    · have e : stage A r i j = 0 := by simpa [BinaryCode.nz,zero] using sign
      simp [zero,e]
    have one : A i j = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ zero
    have unit : |stage A r i j| = 1 := by simpa [BinaryCode.nz,zero] using sign
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp unit with val|val <;>
      simp [val,one,show (-1 : ZMod 2) = 1 by decide]
  exact ⟨eq,stage_bound h A r,(h A r).2,fun tu ↦ ⟨signed A,tu,eq⟩⟩

end GroupOptimization.GeneralDeltaIP.SignTable
