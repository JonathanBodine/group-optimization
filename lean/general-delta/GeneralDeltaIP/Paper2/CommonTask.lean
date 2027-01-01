import GeneralDeltaIP.Paper2.CommonIso
import GeneralDeltaIP.Complement.Results
import GeneralDeltaIP.PanelChart.Greedy

/-! # Computing presentations of the sum and intersection and bounding the index -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

open GroupSFM GroupSFM.Machine GroupConstrainedIP.Certificates TrimodularIP.Program

variable {D k : ℕ}

structure Task (D k : ℕ) where
  h : ℕ
  j : ℕ
  n : ℕ
  H : Matrix (Fin h) (Fin n) ℤ
  K : Matrix (Fin j) (Fin n) ℤ
  a : LinearIndependent ℚ (overQ H).row
  b : LinearIndependent ℚ (overQ K).row
  left : rho (Cap.rowSpace H) ≤ D
  right : rho (Cap.rowSpace K) ≤ D
  gl : gap (Cap.rowSpace H) (Cap.rowSpace K) ≤ k
  gr : gap (Cap.rowSpace K) (Cap.rowSpace H) ≤ k

namespace Task
variable (i : Task D k)
abbrev L := Cap.rowSpace i.H
abbrev R := Cap.rowSpace i.K
def size := i.h + i.j + i.n
def src := ShortFlag.input i.H i.K
def accept := correct D k i.H i.K

theorem words : Time (@size D k) (fun i ↦ i.src.words) := by
  have a : Time (@size D k) h := Small.base.mono fun i ↦ by unfold size; omega
  have b : Time (@size D k) j := Small.base.mono fun i ↦ by unfold size; omega
  have c : Time (@size D k) n := Small.base.mono fun i ↦ by unfold size; omega
  have row := (c.add c).add (.const 1)
  have m := ((a.mul row).add a).add (.const 1)
  have r := ((b.mul row).add b).add (.const 1)
  simp only [src,ShortFlag.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ((Small.const 4).add (((c.add (.const 1)).add ((m.add r).add (.const 1))).add
    (.const 1))).add (.const 1)

theorem aP : Presents i.H i.L := ⟨i.a,rfl⟩
theorem bP : Presents i.K i.R := ⟨i.b,rfl⟩

theorem bounds : index i.L i.R ≤ upper D k ∧
    rho (i.L ⊓ i.R) ≤ upper D k ∧ rho (i.L ⊔ i.R) ≤ upper D k := by
  have t := (magnitudes i.L i.R).2
  have a : gap i.L i.R ≤ k := i.gl
  have b : gap i.R i.L ≤ k := i.gr
  have h : (gap i.L i.R + gap i.R i.L).choose (gap i.L i.R) ≤ (2*k).choose k :=
    (Nat.choose_le_choose (gap i.L i.R)
    (show gap i.L i.R + gap i.R i.L ≤ 2*k by omega)).trans (by
      have e := Nat.choose_le_middle (gap i.L i.R) (2*k)
      rw [show 2*k/2 = k by omega] at e
      exact e)
  have d := t.trans (Nat.mul_le_mul (Nat.mul_le_mul h i.left) i.right)
  have := (magnitudes i.L i.R).1
  have p : 0 < index i.L i.R := Nat.card_pos
  exact ⟨(Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (rho_pos (i.L ⊓ i.R)) (le_max_left _ (rho (i.L ⊔ i.R))))).trans d,
    max_le_iff.mp ((Nat.le_mul_of_pos_left _ p).trans d)⟩

theorem left_bound : rho i.L ≤ upper D k :=
  i.left.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.choose_pos (by omega))
    (lt_of_lt_of_le (rho_pos _) i.left)))

theorem right_bound : rho i.R ≤ upper D k :=
  i.right.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.choose_pos (by omega))
    (lt_of_lt_of_le (rho_pos _) i.right)))

end Task

theorem joint_dimension {n : ℕ} (L R : Submodule ℚ (Fin n → ℚ)) :
    finrank ℚ ↥(L ⊔ R) - finrank ℚ R = gap L R := by
  have := Submodule.finrank_sup_add_finrank_inf_eq L R
  unfold gap
  omega

variable {Ω : Type} {E : Env Ω} {h j n : Ω → ℕ}
    {X Y : ∀ i, Submodule ℚ (Fin (n i) → ℚ)}
    {H : ∀ i, Matrix (Fin (h i)) (Fin (n i)) ℤ}
    {K : ∀ i, Matrix (Fin (j i)) (Fin (n i)) ℤ}

theorem sum_code (a : ∀ i, Presents (H i) (X i)) (b : ∀ i, Presents (K i) (Y i))
    (x : SP E (fun i ↦ .integerMatrix (H i))) (y : SP E (fun i ↦ .integerMatrix (K i))) :
    ∃ (t : Ω → ℕ) (S : ∀ i, Matrix (Fin (t i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (S i)) ∧ ∀ i, Presents (S i) (X i ⊔ Y i) := by
  obtain ⟨t,S,m,p⟩ := ShortFlag.independent_rows (Gain.Complement.concat x y)
  exact ⟨t,S,m,fun i ↦ by
    simpa only [Gain.Complement.stack_space,(a i).2,(b i).2] using p i⟩

theorem meet_code (a : ∀ i, Presents (H i) (X i)) (b : ∀ i, Presents (K i) (Y i))
    (c : SP E (fun i ↦ .idx (n i)))
    (x : SP E (fun i ↦ .integerMatrix (H i))) (y : SP E (fun i ↦ .integerMatrix (K i))) :
    ∃ (t : Ω → ℕ) (S : ∀ i, Matrix (Fin (t i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (S i)) ∧ ∀ i, Presents (S i) (X i ⊓ Y i) := by
  obtain ⟨_,_,u,f⟩ := ShortFlag.dual_rows c x a
  obtain ⟨_,_,v,g⟩ := ShortFlag.dual_rows c y b
  obtain ⟨_,_,r,e⟩ := sum_code f g u v
  obtain ⟨t,S,m,p⟩ := ShortFlag.dual_rows c r e
  exact ⟨t,S,m,fun i ↦ by simpa only [dual_sup,dual_dual] using p i⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
