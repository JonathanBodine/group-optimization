import GeneralDeltaIP.Paper6.PeelStorage
import GeneralDeltaIP.Paper6.AxisCode

/-! # Uniform ray selection from the displayed row and column lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n r : Ω → ℕ} {Δ : Ω → ℕ}
    {A : ∀ i, Mat ℤ (m i) (n i)} {v : ∀ i, Active (A i)}

theorem innerCode (a : ∀ i, (overQ (A i)).rank = n i)
    (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (v i).val)) :
    SP E (fun i ↦ .integerVector (inner (a i) (v i) (m i)).val) := by
  refine (M.both x).share fun D _ data width ↦ ?_
  have p := width.mono (fun i ↦ show (Value.integerMatrix (A i)).width ≤ _ from le_max_left ..)
  have b := width.mono (fun i ↦ show (Value.integerVector (v i).val).width ≤ _ from le_max_right ..)
  let s := fun i j ↦ Value.integerVector (inner (a i) (v i) j).val
  refine data.fst.len.fold (s := s) data.snd
    (stores (E := D) (s := s) (n := n) (k := m) data.snd.len.idx_time data.fst.len.idx_time b p data.snd.words ?_ ?_) ?_
  · intro i j
    simp only [s,Value.integerVector,Value.rats_words]
  · intro i j
    exact width_of_fits (inner_fit (a i) (v i) (size_self _) (fits_of_width le_rfl) j)
  intro F l _ u
  exact turnCode (E := F) (v := fun i ↦ inner (a i.1) (v i.1) i.2.val)
    (fun i ↦ a i.1) (data.fst.pull l) u

theorem rayCode (a : ∀ i, (overQ (A i)).rank = n i)
    (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (v i).val)) :
    SP E (fun i ↦ .integerVector (ray (a i) (v i))) :=
  axisCode a (fun i ↦ (inner (a i) (v i) (m i)).property) M (innerCode a M x)

theorem extendCode {f : ∀ i, Fin (r i) ↪ Fin (n i)} {z : ∀ i, Vec ℤ (r i)}
    (sz : SP E (fun i ↦ .idx (n i)))
    (cols : SP E (fun i ↦ .indices (fun j ↦ (f i j).val)))
    (values : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .integerVector (Function.extend (f i) (z i) 0)) := by
  refine sz.vector fun D l j ↦ ?_
  let P := fun i : Steps n ↦ ∃ k, f i.1 k = i.2
  have ex : SP D (fun i ↦ .bit (decide (P i))) := by
    refine (cols.len.pull l).any (R := fun i k ↦ f i.1 k = i.2) fun F t k ↦ ?_
    exact ((cols.pull (t.trans l)).get (i := fun i ↦ i.2) k).eqFin (j.pull t)
  refine ex.branchOn ?_ ?_
  · intro F t
    have key : SP F (fun i ↦ .idx (pick i.property).val) := by
      refine (cols.len.pull (t.trans l)).selectIndex (fun i ↦ i.property) fun K u k ↦ ?_
      exact ((cols.pull (u.trans (t.trans l))).get (i := fun i ↦ i.2) k).eqFin
        (j.pull (u.trans t))
    refine (entryCode (values.pull (t.trans l)) key).congr fun i ↦ ?_
    have q := congrArg (Function.extend (f i.val.1) (z i.val.1) 0) (pick_spec i.property)
    rw [(f _).injective.extend_apply] at q
    exact congrArg (fun w : ℤ ↦ Value.rat w) q
  intro F t
  exact (Run.zeroQ F).congr fun i ↦ by
    simp [Function.extend_apply' _ _ _ (show i.val.2 ∉ Set.range (f i.val.1) from i.property)]

variable {u : ∀ i, Vec ℤ (n i)} {B : ∀ i, DiagonalBlock (A i) (Δ i)}

theorem fromBlockCode (hit : ∀ i, ∃ j, (A i *ᵥ u i) ((B i).R j) ≠ 0)
    (M : SP E (fun i ↦ .integerMatrix (A i))) (x : SP E (fun i ↦ .integerVector (u i)))
    (rows : SP E (fun i ↦ .indices (fun j ↦ ((B i).R j).val)))
    (cols : SP E (fun i ↦ .indices (fun j ↦ ((B i).C j).val))) :
    SP E (fun i ↦ .integerVector (fromBlock (B i) (u i) (hit i))) := by
  have mat : SP E (fun i ↦ .integerMatrix (B i).matrix) :=
    (M.pickRows (R := fun i ↦ (B i).R) rows).pickColumns (C := fun i ↦ (B i).C) cols
  have part : SP E (fun i ↦ .integerVector (u i ∘ (B i).C)) := by
    refine cols.len.vector fun F l j ↦ ?_
    exact entryCode (E := F) (u := fun i ↦ u i.1) (j := fun i ↦ (B i.1).C i.2) (x.pull l) ((cols.pull l).get (i := fun i ↦ i.2) j)
  exact extendCode (f := fun i ↦ (B i).C) x.len cols
    (rayCode (v := fun i ↦ pieceState (B i) (u i) (hit i))
      (fun i ↦ rank_of_full (B i).full) mat part)

theorem chooseCode {C : ∀ i, Covering (A i) (Δ i)}
    (data : SP E (fun i ↦ (C i).data)) (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .integerVector (chooseRay (C i) (u i))) := by
  have y := M.matrixVecZ x
  refine (nonzeroCode y).branchOn ?_ ?_
  · intro D l
    let k := fun i : {i // A i *ᵥ u i ≠ 0} ↦ index (u i.val) i.property
    have j : SP D (fun i ↦ .idx (k i).val) := by
      refine (M.len.pull l).selectIndex (fun i ↦ Function.ne_iff.mp i.property) fun F t b ↦ ?_
      exact ((entryCode (y.pull (t.trans l)) b).eqQ (Run.zeroQ F)).neg.iff fun _ ↦ by simp
    unfold Covering.data at data
    have sub := (data.pull l).get (i := k) j
    refine (fromBlockCode (E := D) (A := fun i ↦ A i.val) (Δ := fun i ↦ Δ i.val)
      (u := fun i ↦ u i.val) (B := fun i ↦ (C i.val).block (k i))
      (fun i ↦ index_hit (C i.val) (u i.val) i.property) (M.pull l) (x.pull l)
      sub.fst sub.snd).congr fun i ↦ ?_
    rw [chooseRay,dite_eq_left i.property]
  intro D l
  exact ((x.len.pull l).vector (x := fun _ _ ↦ 0) fun F _ _ ↦ Run.zeroQ F).congr
    fun i ↦ by simp [chooseRay,dite_eq_right i.property, Value.integerVector]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
