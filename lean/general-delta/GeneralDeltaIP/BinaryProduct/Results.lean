import GeneralDeltaChallenges.BinaryCode
import GroupOptimization.Minimization.Masks

/-! # Binary dot products and matrix operations on bit vectors -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix GroupSFM GroupSFM.Machine
open scoped Classical

private theorem dot_eq {n : ℕ} (x y : Fin n → ZMod 2) :
    x ⬝ᵥ y = ((nz x ∩ nz y).card : ZMod 2) := by
  have eq : nz x ∩ nz y = univ.filter fun j ↦ x j ≠ 0 ∧ y j ≠ 0 := by
    ext j
    simp [nz]
  rw [dotProduct, eq, ← sum_boole]
  apply sum_congr rfl
  intro j _
  exact (by decide : ∀ a b : ZMod 2, a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0) (x j) (y j)

private theorem evenCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    (count : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .bit (decide (2 ∣ n i))) := by
  refine ((count.add (Run.one E)).any (R := fun i j ↦ n i = j.val + j.val)
    (fun _ l j ↦ (count.pull l).eq (j.add j))).iff fun i ↦ ?_
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val, by omega⟩
  rintro ⟨k,hk⟩
  exact ⟨⟨k, by omega⟩, by dsimp; omega⟩

theorem dot : Dot := by
  intro Ω E n x y hx hy
  have mask : SP E (fun i ↦ .mask (nz (x i) ∩ nz (y i))) := by
    refine hx.len.mask fun _ l j ↦ ?_
    have a := (hx.pull l).get (i := fun u ↦ u.2) j
    have b := (hy.pull l).get (i := fun u ↦ u.2) j
    exact (a.conj b).iff fun _ ↦ by simp [nz]
  refine (evenCode mask.card).neg.iff fun i ↦ ?_
  rw [dot_eq, ne_eq, ZMod.natCast_eq_zero_iff]

theorem transposeCode {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (A i))) (ncols : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ matrix (A i)ᵀ) := by
  refine ncols.vec fun _ l j ↦ ?_
  refine (a.len.pull l).vec fun _ t k ↦ ?_
  exact ((a.pull (t.trans l)).get (i := fun u ↦ u.2) k).get
    (i := fun u ↦ u.1.2) (j.pull t)

theorem product : Product := by
  intro Ω E m n p A B a b cols
  have bt := transposeCode b cols
  refine a.len.vec fun _ l j ↦ ?_
  have row := (a.pull l).get (i := fun u ↦ u.2) j
  refine (cols.pull l).vec fun _ t k ↦ ?_
  have col := (bt.pull (t.trans l)).get (i := fun u ↦ u.2) k
  exact dot (row.pull t) col

end GroupOptimization.GeneralDeltaIP.BinaryCode
