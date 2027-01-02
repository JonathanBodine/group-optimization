import TrimodularIP.RecoveryCode.Access

/-! # Successive fixing in the machine's natural index order -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

variable {T : ℕ} {q : Tester}

def stage (q : Tester) (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ) :
    ℕ → UnitBox (Fin m) n
  | 0 => X
  | j+1 =>
    let Y := stage q X w t T j
    if h : j < m then fixNext (fun U z k ↦ q U w z k) t T Y ⟨j,h⟩ else Y

theorem stage_step (j : Fin m) : stage q X w t T (j.val+1) =
    fixNext (fun U z k ↦ q U w z k) t T (stage q X w t T j.val) j := by
  simp only [stage,dite_eq_left j.isLt]

theorem stage_correct (test : Access q) (h : X.Admissible) (j : ℕ) (hj : j ≤ m) :
    Fixing w t T X (stage q X w t T j) ∧
    ∀ i : Fin m, i.val < j → i ∈ (stage q X w t T j).fixed := by
  induction j with
  | zero => exact ⟨.refl h,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    obtain ⟨hf,he⟩ := ih (by omega)
    rw [stage_step (⟨j,hj⟩ : Fin m)]
    obtain ⟨hg,hi⟩ := fixNext_spec (t := t) (T := T) hf.valid (test.good w) ⟨j,hj⟩
    refine ⟨hf.trans hg,fun i hb ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt|heq
    · exact hg.prev (he i hlt)
    exact (show i = ⟨j,hj⟩ by exact Fin.ext heq).symm ▸ hi

def Signed (X Y : UnitBox (Fin m) n) :=
  ∀ i, (Y.Q i = X.Q i ∧ Y.a i = X.a i) ∨ (Y.Q i = -X.Q i ∧ Y.a i = 1-X.a i)

theorem signed_fix (h : Signed X Y) (i : Fin m) (b : Bool) : Signed X (Y.fixRow i b) := by
  intro j
  have eq : (Y.fixRow i b).Q j = if j = i ∧ b = true then -Y.Q j else Y.Q j := by
    ext k
    by_cases he : j = i ∧ b = true <;> simp [fixRow,he]
  rw [eq]
  by_cases he : j = i ∧ b = true
  · simp only [fixRow,ite_eq_left he]
    rcases h j with ⟨hq,ha⟩|⟨hq,ha⟩
    · exact .inr ⟨by rw [hq],by rw [ha]⟩
    exact .inl ⟨by rw [hq,neg_neg],by rw [ha]; omega⟩
  simpa only [fixRow,ite_eq_right he] using h j

theorem signed_stage (q : Tester) (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T j : ℕ) :
    Signed X (stage q X w t T j) := by
  induction j with
  | zero => exact fun _ ↦ .inl ⟨rfl,rfl⟩
  | succ j ih =>
    rw [stage]
    split
    · rw [fixNext]
      split
      · exact ih
      exact signed_fix ih _ _
    exact ih

end GroupOptimization.TrimodularIP.UnitBox.Recovery
