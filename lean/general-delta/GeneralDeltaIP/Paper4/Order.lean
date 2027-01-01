import GeneralDeltaIP.Paper4.Score

/-! # Cut widths and the two-sided cap drop of Lemma 4.7 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open Binary DisplayTree Cap Saturation Module
open scoped Classical

variable {n m k D b : ℕ} {L : Rational n} {W : DisplayTree.Space n}

private theorem rank_bound (U W : DisplayTree.Space n) (X : Set (Fin n)) :
    finrank (ZMod 2) (project U X) + finrank (ZMod 2) ↥(U ⊓ W) ≤
      finrank (ZMod 2) (project W X) + finrank (ZMod 2) U := by
  have u := finrank_sectionSpace_add_finrank_project U Xᶜ
  have w := finrank_sectionSpace_add_finrank_project (U ⊓ W) Xᶜ
  rw [compl_compl] at u w
  have := Submodule.finrank_mono (sectionSpace_mono (show U ⊓ W ≤ U from inf_le_left) Xᶜ)
  have := Submodule.finrank_mono (project_mono (show U ⊓ W ≤ W from inf_le_right) X)
  omega

private theorem binary_order (U W : DisplayTree.Space n) (X : Set (Fin n)) :
    cutOrder U X ≤ cutOrder W X + codimSum U W := by
  have := rank_bound U W X
  have := rank_bound U W Xᶜ
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank W X
  unfold codimSum deficit
  rw [inf_comm W U]
  omega

theorem low (cap : rho L ≤ D) (near : codimSum (modTwo L) W ≤ b) (X : Set (Fin n))
    (ord : cutOrder W X ≤ 2) : cutOrder L X ≤ width D b := by
  have left := rank_loss_le_log_rho L X
  have right := rank_loss_le_log_rho L Xᶜ
  have log := Nat.log_mono_right (b := 2) cap
  have rat := cutOrder_add_finrank L X
  have bin := cutOrder_add_finrank (modTwo L) X
  rw [finrank_modTwo] at bin
  have := binary_order (modTwo L) W X
  unfold width
  omega

def split (L : Rational n) (X : Finset (Fin n)) :=
  rho (sectionSpace L (↑X)) ≠ 1 ∧ rho (sectionSpace L (↑Xᶜ)) ≠ 1

private theorem rho_match {X Y : Set (Fin n)} {h : Fintype X} {k : Fintype Y}
    (L : Rational n) (e : X = Y) :
    @rho X h (project L X) = @rho Y k (project L Y) := by
  subst Y
  rw [Subsingleton.elim h k]

private theorem half (cap : rho L ≤ D) (near : codimSum (modTwo L) W ≤ b)
    (X Y : Finset (Fin n)) (eq : (↑Y : Set (Fin n)) = (↑X : Set (Fin n))ᶜ)
    (fail : rho (sectionSpace L (↑X)) ≠ 1) : reduced D b L W Y := by
  constructor
  · have pos := rho_pos (sectionSpace L (↑X))
    have mul := (rho_project_mul_section_le L (↑X)).trans cap
    have p := (Nat.mul_le_mul_left _ (show 2 ≤ rho (sectionSpace L (↑X)) by omega)).trans mul
    apply Nat.le_div_iff_mul_le (by decide) |>.mpr
    exact le_trans (Nat.mul_le_mul_right _ (rho_match L eq).le) p
  · have nearby := codimSum_section_project_le (modTwo L) W (↑Y : Set (Fin n))ᶜ
    rw [compl_compl] at nearby
    have proj : codimSum (modTwo (project L (↑Y))) (project (modTwo L) (↑Y)) =
        finrank ℚ (project L (↑Y)) - finrank (ZMod 2) (project (modTwo L) (↑Y)) := by
      rw [codimSum_comm,codimSum_of_le (project_modTwo_le L (↑Y)),finrank_modTwo]
    have loss := (rank_loss_le_log_rho L (↑Y)).trans (Nat.log_mono_right cap)
    have := codimSum_triangle (modTwo (project L (↑Y))) (project (modTwo L) (↑Y)) (project W (↑Y))
    omega

theorem descend (cap : rho L ≤ D) (near : codimSum (modTwo L) W ≤ b)
    {X : Finset (Fin n)} (ord : cutOrder W (↑X) ≤ 2)
    (h : split L X) : descent D b L W X :=
  ⟨low cap near _ ord,half cap near Xᶜ X (by simp) h.2,half cap near X Xᶜ (by simp) h.1⟩

variable {A : Tree n m k}

theorem Tree.from_parent (A : Tree n m k) (j : Fin k) :
    A.away (A.T.parent j) j = A.side j := by simp [Tree.away]

theorem Tree.from_child (A : Tree n m k) (j : Fin k) :
    A.away (A.T.child j) j = (A.side j)ᶜ := by simp [Tree.away,(A.T.distinct j).symm]

theorem has_center (none : ¬ ∃ j, split L (A.side j)) : ∃ u, A.center L u := by
  by_contra missing
  unfold Tree.center at missing
  push Not at missing
  choose e inc fail using missing
  have single (j : Fin k) (x y : Fin m) (u : A.meets x j) (v : A.meets y j)
      (a : rho (sectionSpace L (↑(A.away x j))) ≠ 1)
      (c : rho (sectionSpace L (↑(A.away y j))) ≠ 1) : x = y := by
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · rfl
    · rw [Tree.from_parent] at a
      rw [Tree.from_child] at c
      exact (none ⟨_,a,c⟩).elim
    · rw [Tree.from_child] at a
      rw [Tree.from_parent] at c
      exact (none ⟨_,c,a⟩).elim
    · rfl
  have unique : Function.Injective e := by
    intro x y same
    have h₁ := inc x
    have h₂ := fail x
    rw [same] at h₁ h₂
    exact single (e y) x y h₁ (inc y) h₂ (fail y)
  have hsurj := Finite.surjective_of_injective (A.T.injective.comp unique)
  obtain ⟨x,hx⟩ := hsurj A.T.root
  exact A.T.not_root (e x) hx

theorem away_order (cap : rho L ≤ D) (near : codimSum (modTwo L) W ≤ b)
    (ord : ∀ j, cutOrder W (↑(A.side j)) ≤ 2) (u j) :
    cutOrder L (↑(A.away u j)) ≤ width D b := by
  apply low cap near
  unfold Tree.away
  split_ifs
  · exact ord _
  rw [Finset.coe_compl,cutOrder_compl]
  exact ord _

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
