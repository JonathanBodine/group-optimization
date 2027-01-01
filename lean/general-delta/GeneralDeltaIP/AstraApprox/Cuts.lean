import GeneralDeltaIP.AstraApprox.Defect
import GeneralDeltaIP.DisplayPivot.Results
import GeneralDeltaIP.DisplayBinary.Results

/-! # Theorem B. Complementary cuts with strict progress and additive defect. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree
open Replication Cap


variable {n : ℕ} {L : Rational n} {W : Space n} {X : Finset (Fin n)}

theorem zeroIff {I : Type} [Fintype I] (L : Submodule ℚ (I → ℚ))
    (V : Submodule (ZMod 2) (I → ZMod 2)) :
    defect L V = 0 ↔ exactSide L V := by
  constructor
  · intro h
    unfold defect at h
    refine ⟨?_,(distance_eq_zero_iff _ _).mp ?_⟩
    · have p := rho_pos L
      by_contra ne
      have d := Nat.log_pos (b := 2) (n := rho L) (by decide) (by omega)
      omega
    have := distance_le_codimSum (modTwo L) V
    omega
  rintro ⟨a,rfl⟩
  simp [defect,a]

theorem width (L : Rational n) (W : Space n) (X : Set (Fin n)) :
    cutOrder L X ≤ cutOrder W X + 2 * defect L W := by
  have left := rank_loss_le_log_rho L X
  have right := rank_loss_le_log_rho L Xᶜ
  have rat := cutOrder_add_finrank L X
  have bin := cutOrder_add_finrank (modTwo L) X
  rw [finrank_modTwo] at bin
  have near := cutOrder_le_add_two_mul_distance (modTwo L) W X
  have := distance_le_codimSum (modTwo L) W
  unfold defect
  omega

def part (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool) :=
  defect (segment L X p) (segment W X p)

theorem part_eq (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool) :
    part L W X p = defect (slice L (↑X) p) (slice W (↑X) p) := by
  let e := (X.orderIsoOfFin rfl).toEquiv
  change defect (copies _ e) (copies _ e) = _
  rw [defect,modTwo_copies e.surjective,rho_copies e.surjective,codimSum_equiv]
  rfl

def yes (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool) :=
  exactSide (slice L (↑X) p) (slice W (↑X) p)

theorem yes_iff (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p : Bool) :
    yes L W X p ↔ part L W X p = 0 := by rw [part_eq,zeroIff]; rfl

theorem bad_nonempty (bad : ¬ clean L W (↑X)) : 0 < X.card := by
  by_contra! le
  have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
  subst X
  have empty (Y : Set (Fin n)) (hy : Y = ∅) : clean L W Y := by
    have no : ∀ i, i ∉ Y := by simp [hy]
    have bot {K : Type} [Field K] (U : Submodule K (Y → K)) : U = ⊥ :=
      eq_bot_iff.mpr fun x _ ↦ funext fun i ↦ False.elim (no i i.2)
    constructor <;> constructor
    · rw [bot (project L Y),rho_bot]
    · exact (bot _).trans (bot _).symm
    · rw [bot (sectionSpace L Y),rho_bot]
    exact (bot _).trans (bot _).symm
  exact bad (empty _ coe_empty)

theorem sum_bound (L : Rational n) (W : Space n) (X : Finset (Fin n)) :
    part L W X false + part L W Xᶜ true ≤ defect L W ∧
    part L W X true + part L W Xᶜ false ≤ defect L W := by
  have h (Y : Set (Fin n)) [Fintype Y] (e : Y = (↑X : Set (Fin n))ᶜ) :
      defect (project L (↑X)) (project W (↑X)) +
          defect (sectionSpace L Y) (sectionSpace W Y) ≤ defect L W ∧
      defect (sectionSpace L (↑X)) (sectionSpace W (↑X)) +
          defect (project L Y) (project W Y) ≤ defect L W := by
    subst Y
    exact ⟨splitDefect L W (↑X),splitSection L W (↑X)⟩
  simp only [part_eq]
  exact h (↑Xᶜ) (coe_compl X)

def left (u v a : Prop) : Bool := decide (¬u ∧ (v ∨ ¬a))
def right (v a b : Prop) : Bool := decide (¬a ∧ (b ∨ v))

theorem count {x y a b d : ℕ} (l : ¬ (x = 0 ∧ y = 0)) (r : ¬ (a = 0 ∧ b = 0))
    (p : x + b ≤ d) (q : y + a ≤ d) :
    let l' := if left (x = 0) (y = 0) (a = 0) then y else x
    let r' := if right (y = 0) (a = 0) (b = 0) then b else a
    l' < d ∧ r' < d ∧ l' + r' ≤ d := by
  simp only [left,right,decide_eq_true_eq]
  split_ifs <;> omega

structure Sharp (L : Rational n) (W : Space n) (X : Finset (Fin n)) (p q : Bool) : Prop where
  proper : 0 < X.card ∧ 0 < Xᶜ.card
  thin : cutOrder L (↑X) ≤ 2 + 2 * defect L W
  west : part L W X p < defect L W
  east : part L W Xᶜ q < defect L W
  total : part L W X p + part L W Xᶜ q ≤ defect L W

def takeLeft (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  left (yes L W X false) (yes L W X true) (yes L W Xᶜ false)
def takeRight (L : Rational n) (W : Space n) (X : Finset (Fin n)) :=
  right (yes L W X true) (yes L W Xᶜ false) (yes L W Xᶜ true)

open private changeInst from GeneralDeltaIP.DisplayPivot.Results

theorem sharp (h : fork L W X) (low : cutOrder W (↑X) ≤ 2) :
    Sharp L W X (takeLeft L W X) (takeRight L W X) := by
  have bad : ¬ clean L W (↑Xᶜ) := by rw [coe_compl]; exact h.2
  have bad' (Y : Finset (Fin n)) (b : ¬ clean L W (↑Y)) :
      ¬ (part L W Y false = 0 ∧ part L W Y true = 0) := by
    rw [← yes_iff,← yes_iff]
    exact fun z ↦ b ⟨changeInst.mp z.1,changeInst.mp z.2⟩
  obtain ⟨l,r⟩ := sum_bound L W X
  have test := count (bad' _ h.1) (bad' _ bad) l r
  have cases' (Y : Finset (Fin n)) (p : Bool) :
      part L W Y p = if p then part L W Y true else part L W Y false := by cases p <;> rfl
  have thin := (width L W (↑X)).trans (Nat.add_le_add_right low _)
  have e : ∀ p q, part L W X p < defect L W → part L W Xᶜ q < defect L W →
      part L W X p + part L W Xᶜ q ≤ defect L W → Sharp L W X p q :=
    fun _ _ a b c ↦ ⟨⟨bad_nonempty h.1,bad_nonempty bad⟩,thin,a,b,c⟩
  unfold takeLeft takeRight
  simp only [yes_iff]
  refine e _ _ ?_ ?_ ?_
  · rw [cases']
    exact test.1
  · rw [cases']
    exact test.2.1
  conv_lhs =>
    lhs
    rw [cases']
  conv_lhs =>
    rhs
    rw [cases']
  exact test.2.2

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts
