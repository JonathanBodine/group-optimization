import GroupOptimization.RAM.Exchange
import GroupOptimization.Minimization.Vectors

/-!
# Strongly polynomial elimination

The invariant at step k is the determinant and exact inverse of the
first k columns completed by identity columns. The entry widths follow
from RationalSolve's bound applied to each completed matrix and its Cramer minors.
Thus no estimate is iterated along the chain of pivot operations.
-/

namespace GroupOptimization.GroupSFM.Machine

open Elimination Schrijver RationalTape
open scoped Matrix
open private size_det from GroupOptimization.Minimization.LinearBounds

noncomputable def Value.factorState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Value :=
  .pair (.rat (leading A k).det) (.mat (leading A k)⁻¹)

private theorem factor_width {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (ha : Elimination.Regular A) (hk : k ≤ n) :
    (Value.factorState A k).width ≤ linearSize n ((Value.mat A).width + 3 + 3) := by
  have hm : ∀ i j, ratSize (leading A k i j) ≤ (Value.mat A).width + 3 := by
    intro i j
    simp only [leading, Matrix.of_apply, Matrix.one_apply]
    split
    · exact (Value.mat_entry A i j).trans (Nat.le_add_right ..)
    · split <;> simp
  have hn : Fintype.card (Fin n) ≤ n := by simp
  refine max_le ?_ (Value.mat_width (size_inverse hn
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ha k hk))) hm))
  apply (size_det _ hn hm).trans
  unfold linearSize
  gcongr
  all_goals omega

namespace Run

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
  {A H : ∀ u, Matrix (Fin (n u)) (Fin (n u)) ℚ}
  {t : ∀ u, Fin (n u)} {v : ∀ u, Fin (n u) → ℚ}

private theorem factor_storage (hn : Time E.N n)
    (hw : Small E.N E.pre (fun u ↦ (Value.mat (A u)).width))
    (ha : ∀ u, Elimination.Regular (A u)) :
    Storage E n (fun u ↦ Value.factorState (A u)) (fun _ _ _ ↦ True) := by
  constructor
  · have hv := (hn.add hn).add (.const 1)
    have hm := ((hn.mul hv).add hn).add (.const 1)
    refine ((((Small.const 1).add hm).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    simp [Value.factorState, Value.words]
  · have h := growth_linear (Growth.time hn) (((Growth.small hw).add (.const 3)).add (.const 3))
    have hb : Small E.N E.pre
        (fun u ↦ linearSize (n u) ((Value.mat (A u)).width + 3 + 3)) :=
      h.majorize fun _ _ t ↦ ⟨t, le_rfl⟩
    exact ((hb.pull Sigma.fst).restrict fun _ _ h ↦ h.1).mono fun i ↦
      factor_width (ha _) i.2.isLt.le

theorem identityMatrix (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (1 : Matrix (Fin (n u)) (Fin (n u)) ℚ)) := by
  refine hn.vec fun D l hi ↦ (hn.pull l).vector fun F k hj ↦ ?_
  exact (((hi.pull k).eqFin hj).iteQ (.oneQ F) (.zeroQ F)).congr fun _ ↦ by
    rw [Matrix.one_apply]

theorem matrixColumn {T : ∀ u, Matrix (Fin (m u)) (Fin (n u)) ℚ}
    (hT : SP E (fun u ↦ .mat (T u))) (ht : SP E (fun u ↦ .idx (t u).val)) :
    SP E (fun u ↦ .rats (fun i ↦ T u i (t u))) :=
  hT.len.vector fun _ l hi ↦ ((hT.pull l).line hi).entry (ht.pull l)

theorem exchangeInverse (hH : SP E (fun u ↦ .mat (H u))) (hv : SP E (fun u ↦ .rats (v u)))
    (ht : SP E (fun u ↦ .idx (t u).val)) (hz : ∀ u, v u (t u) ≠ 0) :
    SP E (fun u ↦ .mat (exchange (H u) (v u) (t u))) := by
  refine hv.len.vec fun _ l hi ↦ (hv.len.pull l).vector fun _ k hj ↦ ?_
  have hd := (((hH.line ht).pull (k.trans l)).entry hj).divQ
    ((hv.entry ht).pull (k.trans l)) fun _ ↦ hz _
  have he := (((hH.pull l).line hi).pull k).entry hj
  have hf := (((hv.pull l).entry hi).pull k).mulQ hd
  exact ((hi.eqFin (ht.pull l)).pull k).iteQ hd (he.subQ hf)

/-- For nonsingular leading blocks compute the determinant and inverse in one pass. -/
theorem eliminate (hA : SP E (fun u ↦ .mat (A u)))
    (ha : ∀ u, Elimination.Regular (A u)) :
    SP E (fun u ↦ .pair (.rat (A u).det) (.mat (A u)⁻¹)) := by
  refine hA.share fun D _ h hw ↦ ?_
  have hs := factor_storage (E := D) h.len.idx_time hw ha
  have hp : SP D (fun u ↦ .factorState (A u) (n u)) := by
    refine h.len.fold ?_ hs ?_
    · exact ((oneQ D).both h.len.identityMatrix).congr fun _ ↦ by
        simp [Value.factorState, leading_zero]
    · intro F l ht hs
      have hv : SP F (fun i ↦ .rats (direction (A i.1) i.2)) :=
        hs.snd.mulVec ((h.pull l).matrixColumn ht)
      refine hv.share fun J k v _ ↦ ?_
      have hi := (hs.snd.pull k).exchangeInverse v (ht.pull k)
        (fun i ↦ pivot_ne _ _ (ha i.1))
      have hd := (v.entry (ht.pull k)).mulQ (hs.fst.pull k)
      exact (hd.both hi).congr fun i ↦ by
        rw [Value.factorState, det_step _ _ (ha _), inverse_step _ _ (ha _)]
        rfl
  exact hp.congr fun _ ↦ by rw [Value.factorState, leading_full]

end Run

end GroupOptimization.GroupSFM.Machine
