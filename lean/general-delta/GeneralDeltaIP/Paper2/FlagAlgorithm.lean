import GeneralDeltaIP.Paper2.FlagChooseCode

/-! # Compiling the three outputs in Lemma 2.5 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open GroupSFM GroupSFM.Machine OddPivot
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h k r n : Ω → ℕ}
    {X Y : ∀ u, Submodule ℚ (Fin (n u) → ℚ)}
    {H : ∀ u, Matrix (Fin (h u)) (Fin (n u)) ℤ}
    {K : ∀ u, Matrix (Fin (k u)) (Fin (n u)) ℤ}
    {C : ∀ u, Chart (X u) (h u)}
    {F : ∀ u, Frame (X u) (Y u) (h u) (k u) (r u)}

open private independent sameRows dualInput from GeneralDeltaIP.DisplayRational.Results

variable {D : ℕ}

theorem independent_rows (m : SP E (fun i ↦ .integerMatrix (H i))) :
    ∃ (t : Ω → ℕ) (R : ∀ i, Matrix (Fin (t i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (R i)) ∧
      ∀ i, Presents (R i) (Cap.rowSpace (H i)) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := m
  exact ⟨_,fun i ↦ independent (H i),
    mat.pickRows (mat.greedyOrder mat.len.empty fun _ ↦ rfl),fun i ↦ sameRows _⟩

theorem dual_rows (cols : SP E (fun i ↦ .idx (n i)))
    (m : SP E (fun i ↦ .integerMatrix (H i))) (hp : ∀ i, Presents (H i) (X i)) :
    ∃ (t : Ω → ℕ) (R : ∀ i, Matrix (Fin (t i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (R i)) ∧
      ∀ i, Presents (R i) (Binary.dual (X i)) := by
  obtain ⟨B,c,ok⟩ := dualInput (H := H) (cols.both m)
  obtain ⟨t,R,v,w⟩ := independent_rows (H := B) c.snd
  exact ⟨t,R,v,fun i ↦ by rw [← (hp i).2, ← ok i]; exact w i⟩

theorem extend_code (a : ∀ u, Presents (H u) (X u)) (b : ∀ u, Presents (K u) (Y u))
    (sub : ∀ u, X u ≤ Y u) (left : ∀ u, rho (X u) ≤ D) (right : ∀ u, rho (Y u) ≤ D)
    (cols : SP E (fun u ↦ .idx (n u)))
    (src : SP E (fun u ↦ .integerMatrix (H u))) (dst : SP E (fun u ↦ .integerMatrix (K u)))
    (dim : ∀ u, k u - h u = r u) :
    ∃ U : ∀ u, Matrix (Fin (r u)) (Fin (n u)) ℤ, SP E (fun u ↦ .integerMatrix (U u)) ∧
      ∀ u, Extends (X u) (Y u) (U u) := by
  have hr : r = fun u ↦ k u - h u := (funext dim).symm
  subst r
  let L := fun u ↦ (Chart.start (a u)).build (b u) (sub u)
  let bound : ∀ u, (L u).Bound D := fun u ↦ ⟨left u,right u⟩
  exact ⟨_,choice_code bound (frame_code a b sub cols src dst),fun u ↦ Frame.extends_all (bound u)⟩

theorem equation_code (a : ∀ u, Presents (H u) (X u)) (b : ∀ u, Presents (K u) (Y u))
    (sub : ∀ u, X u ≤ Y u) (left : ∀ u, rho (X u) ≤ D) (right : ∀ u, rho (Y u) ≤ D)
    (cols : SP E (fun u ↦ .idx (n u)))
    (src : SP E (fun u ↦ .integerMatrix (H u))) (dst : SP E (fun u ↦ .integerMatrix (K u)))
    (dim : ∀ u, k u - h u = r u) :
    ∃ W : ∀ u, Matrix (Fin (r u)) (Fin (n u)) ℤ, SP E (fun u ↦ .integerMatrix (W u)) ∧
      ∀ u, Equations (X u) (Y u) (W u) := by
  obtain ⟨j,R,v,p⟩ := dual_rows cols dst b
  obtain ⟨l,S,w,q⟩ := dual_rows cols src a
  have sz (u) : l u - j u = r u := by
    rw [← (q u).dim,← (p u).dim,dual_difference (sub u),(a u).dim,(b u).dim,dim]
  obtain ⟨W,f,hW⟩ := extend_code p q (fun u ↦ Binary.dual_antitone (sub u))
    (fun u ↦ (rho_dual _).trans_le (right u)) (fun u ↦ (rho_dual _).trans_le (left u))
    cols v w sz
  exact ⟨W,f,fun u ↦ equations (sub u) (hW u)⟩

theorem zero_presents (n : ℕ) :
    Presents (0 : Matrix (Fin 0) (Fin n) ℤ) ⊥ := by
  refine ⟨linearIndependent_empty_type,?_⟩
  simp [Cap.rowSpace]

theorem initial {n h : ℕ} {X : Submodule ℚ (Fin n → ℚ)}
    {U : Matrix (Fin h) (Fin n) ℤ} (a : Extends ⊥ X U) :
    small U (rho X) ∧ ∃ b : Basis (Fin h) ℤ (integralPoints X), ∀ i, (b i).val = U i := by
  let b := finBasisOfFinrankEq ℤ (integralPoints (⊥ : Submodule ℚ (Fin n → ℚ)))
    (n := 0) (by rw [finrank_integralPoints]; simp)
  obtain ⟨B,_,hB⟩ := a.2.2 b
  exact ⟨a.2.1 rfl,B.reindex (Equiv.emptySum (Fin 0) (Fin h)),fun j ↦ by
    rw [Basis.reindex_apply]; exact hB j⟩

theorem basis_code (a : ∀ u, Presents (H u) (X u)) (left : ∀ u, rho (X u) ≤ D)
    (cols : SP E (fun u ↦ .idx (n u))) (src : SP E (fun u ↦ .integerMatrix (H u))) :
    ∃ T : ∀ u, Matrix (Fin (h u)) (Fin (n u)) ℤ,
      SP E (fun u ↦ .integerMatrix (T u)) ∧
      ∀ u, small (T u) (rho (X u)) ∧ ∃ b : Basis (Fin (h u)) ℤ (integralPoints (X u)),
        ∀ j, (b j).val = T u j := by
  have e : SP E (fun u ↦ .integerMatrix (0 : Matrix (Fin 0) (Fin (n u)) ℤ)) := by
    refine (Run.zero E).vec fun G _ _ ↦ ?_
    exact (Run.zero G).congr fun i ↦ Fin.elim0 i.2
  obtain ⟨T,v,hT⟩ := extend_code (r := h) (fun u ↦ zero_presents (n u)) a
    (fun _ ↦ bot_le) (fun u ↦ by
      rw [rho_bot]; exact (rho_pos _).trans_le (left u)) left cols e src (fun _ ↦ Nat.sub_zero _)
  exact ⟨T,v,fun u ↦ initial (hT u)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
