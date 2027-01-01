import GeneralDeltaChallenges.Paper4Pruning
import GeneralDeltaIP.DisplayOrient.Results
import GeneralDeltaIP.CliqueUnpin.Results

/-! # Exact budgets for a sequence of simultaneous removals

We charge binary rank loss directly to the drop of log cap. A failed
wing test strictly decreases twice the log cap plus the discrepancy.
The log cap plus the discrepancy alone is nonincreasing.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning

open Binary DisplayTree Cap Saturation Module
open scoped Classical
open private padded_reduction from GeneralDeltaIP.CliqueUnpin.Results

variable {n : ℕ}

def budget (L : Rational n) (W : DisplayTree.Space n) :=
  2 * Nat.log 2 (rho L) + codimSum (modTwo L) W

def reserve (L : Rational n) (W : DisplayTree.Space n) :=
  Nat.log 2 (rho L) + codimSum (modTwo L) W

def bad (L : Rational n) (W : DisplayTree.Space n) (X : Finset (Fin n)) (p : Bool) :=
  ¬ exactSide (slice L (↑X) (!p)) (slice W (↑X) (!p))

private theorem improve {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : Submodule ℚ (ι → ℚ)} {B : Submodule ℚ (κ → ℚ)}
    {U V : Submodule (ZMod 2) (ι → ZMod 2)} {W Z : Submodule (ZMod 2) (κ → ZMod 2)}
    {d r c : ℕ} (cap : 2 ^ d * rho B * rho A ≤ r)
    (cut : codimSum U V + codimSum W Z ≤ c)
    (left : codimSum (modTwo A) U = d) (right : codimSum (modTwo B) W = d)
    (fail : ¬ exactSide B Z) :
    Nat.log 2 (rho A) + codimSum (modTwo A) V ≤ Nat.log 2 r + c ∧
    2 * Nat.log 2 (rho A) + codimSum (modTwo A) V < 2 * Nat.log 2 r + c := by
  have pay : d + Nat.log 2 (rho B) + Nat.log 2 (rho A) ≤ Nat.log 2 r := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (rho_pos B).ne'))
      (Nat.pow_log_le_self 2 (rho_pos A).ne')).trans cap
  have near := codimSum_triangle (modTwo A) U V
  constructor
  · omega
  by_contra! h
  have one : rho B = 1 := by
    have := rho_pos B
    by_contra ne
    have low : 1 ≤ Nat.log 2 (rho B) :=
      Nat.le_log_of_pow_le (by decide) (by simp; omega)
    omega
  have zero : codimSum (modTwo B) Z = 0 := by
    have := codimSum_triangle (modTwo B) W Z
    omega
  exact fail ⟨one,(distance_eq_zero_iff _ _).mp
    (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq zero))⟩

private def improves (L : Rational n) (W : DisplayTree.Space n)
    {ι : Type} [Fintype ι] (A : Submodule ℚ (ι → ℚ)) (V : Submodule (ZMod 2) (ι → ZMod 2)) :=
  Nat.log 2 (rho A) + codimSum (modTwo A) V ≤ reserve L W ∧
  2*Nat.log 2 (rho A) + codimSum (modTwo A) V < budget L W

private theorem imp_change (L : Rational n) (W : DisplayTree.Space n) (p : Bool)
    {X Y : Set (Fin n)} {h : Fintype X} {k : Fintype Y} (e : X = Y) :
    @improves n L W X h (slice L X p) (slice W X p) →
      @improves n L W Y k (slice L Y p) (slice W Y p) := by
  subst Y
  rw [Subsingleton.elim h k]
  exact id

private theorem fail_change (L : Rational n) (W : DisplayTree.Space n) (p : Bool)
    {X Y : Set (Fin n)} {h : Fintype X} {k : Fintype Y} (e : X = Y) :
    (¬ @exactSide X h (slice L X p) (slice W X p)) →
      (¬ @exactSide Y k (slice L Y p) (slice W Y p)) := by
  subst Y
  rw [Subsingleton.elim h k]
  exact id

private theorem step (L : Rational n) (W : DisplayTree.Space n) (X : Finset (Fin n))
    (pin : Bool) (fail : bad L W X pin)
    {k : Fintype (↑(↑X : Set (Fin n))ᶜ)} :
    @improves n L W _ k (slice L (↑X : Set (Fin n))ᶜ pin)
      (slice W (↑X : Set (Fin n))ᶜ pin) := by
  have both (Y : Set (Fin n)) :
      (¬ exactSide (project L Yᶜ) (project W Yᶜ) →
        Nat.log 2 (rho (sectionSpace L Y)) +
          codimSum (modTwo (sectionSpace L Y)) (sectionSpace W Y) ≤ reserve L W ∧
        2 * Nat.log 2 (rho (sectionSpace L Y)) +
          codimSum (modTwo (sectionSpace L Y)) (sectionSpace W Y) < budget L W) ∧
      (¬ exactSide (sectionSpace L Y) (sectionSpace W Y) →
        Nat.log 2 (rho (project L Yᶜ)) +
          codimSum (modTwo (project L Yᶜ)) (project W Yᶜ) ≤ reserve L W ∧
        2 * Nat.log 2 (rho (project L Yᶜ)) +
          codimSum (modTwo (project L Yᶜ)) (project W Yᶜ) < budget L W) := by
    have cap := rank_loss_pow_mul_rho_project_mul_section_le L Y
    have cut := codimSum_section_project_le (modTwo L) W Y
    have sec : codimSum (modTwo (sectionSpace L Y)) (sectionSpace (modTwo L) Y) =
        finrank ℚ (project L Yᶜ) - finrank (ZMod 2) (project (modTwo L) Yᶜ) := by
      rw [codimSum_of_le (modTwo_sectionSpace_le L Y),finrank_modTwo,
        sectionSpace_gain_eq_project_loss]
    have proj : codimSum (modTwo (project L Yᶜ)) (project (modTwo L) Yᶜ) =
        finrank ℚ (project L Yᶜ) - finrank (ZMod 2) (project (modTwo L) Yᶜ) := by
      rw [codimSum_comm,codimSum_of_le (project_modTwo_le L Yᶜ),finrank_modTwo]
    constructor
    · exact improve cap cut sec proj
    rw [mul_right_comm] at cap
    rw [add_comm] at cut
    exact improve cap cut proj sec
  cases pin with
  | true =>
    let Y := (↑X : Set (Fin n))ᶜ
    have h := (both Y).1 (fail_change L W false (compl_compl (↑X : Set (Fin n))).symm fail)
    exact imp_change L W true (X := Y) rfl h
  | false =>
    let Z := (↑X : Set (Fin n))
    have h := (both Z).2 (fail_change L W true (Y := Z) rfl fail)
    exact imp_change L W false (X := Zᶜ) rfl h

theorem decrease {L : Rational n} {W : DisplayTree.Space n} {X : Finset (Fin n)}
    {p : Bool} (h : bad L W X p) :
    rho (remove L X p) ≤ rho L ∧
    reserve (remove L X p) (remove W X p) ≤ reserve L W ∧
    budget (remove L X p) (remove W X p) < budget L W := by
  let Y := (↑X : Set (Fin n))ᶜ
  have cap : rho (remove L X p) = rho (slice L Y p) :=
    (padded_eq Y (slice L Y p)).1
  have cost : codimSum (modTwo (remove L X p)) (remove W X p) =
      codimSum (modTwo (slice L Y p)) (slice W Y p) := by
    rw [show modTwo (remove L X p) = _ from padded_reduction Y (slice L Y p),
      remove,codimSum_cutSum,codimSum_self,add_zero]
  unfold reserve budget
  rw [cap,cost]
  exact ⟨by cases p; exact rho_project_le L Y; exact rho_section_le L Y,step L W X p h⟩

end GroupOptimization.GeneralDeltaIP.Paper.S4.Pruning
