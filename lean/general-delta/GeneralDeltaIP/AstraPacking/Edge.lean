import GeneralDeltaIP.AstraPacking.Charges
import GeneralDeltaIP.AstraPacking.Spending

/-! # A large weighted family forces a linear side on each edge -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
variable [Fintype G] {D : Axes} {x y : Transfer} {a b : G} {K B : ℕ}
variable {S : Set G} {H : AddSubgroup G} {B' : Arm G}
  {I : Type} [Fintype I] {w : I → ℝ} {τ : I → Transfer} {k : ℕ}
open Localize

def Rates (A : Arm G) (Q : Transfer → Prop) : Prop :=
  ∃ c : Transfer →+ G, priced A 0 c ∧
    ∀ t, Root t → Q t → ∀ i : ℤ, priced A (i • t) c

omit [Fintype G] in
theorem reduce_stock {C : Arm G} (shrink : ∀ t, C.Can t → A.Can t)
    (h : 2*k + 2 ≤ 2*m) (supply : D.stock C m) : D.stock A k := by
  have one (t) (rt : t = 0 ∨ Root t) (ht : C.Can (((2*m : ℕ) : ℤ) • t)) :
      A.Can (((2*k : ℕ) : ℤ) • t) := by
    rcases rt with rfl|rt
    · rw [smul_zero]; exact can_zero A
    obtain ⟨v,hv,tv⟩ := shrink _ ht
    obtain ⟨z,hz,_,tz⟩ := MixedLabels.select_moves (A := A) rt
      (show Tiny 0 by simp [Tiny]) h (x := 0)
      ⟨mulVec_zero _,fun _ _ ↦ Or.inl rfl,fun _ _ ↦ rfl⟩ rfl hv tv
    rw [zero_add] at hz
    exact ⟨z,hz,tz⟩
  exact ⟨one _ D.rt supply.1,one _ D.rs supply.2⟩

theorem rates_of_straight {C : Arm G} (supply : D.stock A (stock (Fintype.card G)))
    (h : ¬ Bent D A) (covers : D.covers C m) : Rates A (large C m) := by
  obtain ⟨c,hc⟩ := straight supply h
  exact ⟨c,hc 0 (by simp [valid,keep]),
    fun t rt ht i ↦ hc _ (valid_multiple (covers _ rt ht) i)⟩

def rate (q J : ℕ) := stock q + J + 1
def threshold (q J : ℕ) := 2*(2*rate q J)
def expense (k q J : ℕ) := k + k + roots.card * threshold q J

theorem one_side (groups : ContainsGroups S H) (ih : Below S H k) (rigid : Rigid S)
    (join : joins A B' S) {C : Arm G} (l : ∀ t, C.Can t → A.Can t) (r : ∀ t, C.Can t → B'.Can t)
    {x : I → Fin A.n → ℤ} {y : I → Fin B'.n → ℤ} {u : I → Fin C.n → ℤ}
    (sx : Sample A w τ x) (sy : Sample B' w τ y) (su : Sample C w τ u)
    (mark : ∀ i, A.label (x i) + B'.label (y i) ∉ H)
    (nn : ∀ i, 0 ≤ w i) (tiny : ∀ i, Tiny (τ i))
    (big : (expense k (Fintype.card G) J : ℝ) < ∑ i, w i) :
    Rates A (large C (rate (Fintype.card G) J)) ∨ Rates B' (large C (rate (Fintype.card G) J)) := by
  let q := Fintype.card G
  let m := rate q J
  obtain ⟨D,stockC,cov⟩ := frame C m
  have h : 2*stock q + 2 ≤ 2*m := by unfold m rate; omega
  have s1 := reduce_stock l h stockC
  have s2 := reduce_stock r h stockC
  by_cases b1 : Bent D A
  · by_cases b2 : Bent D B'
    · exfalso
      apply big.not_ge
      have good := bent_bound groups ih rigid join s1 s2 b1 b2 sx sy mark nn tiny
      have bal (i) : τ i 0 + τ i 1 + τ i 2 = 0 := by
        rw [← su.read]; exact C.balance _ (su.ok i).ker
      have bad := spend (L := threshold q J) nn tiny bal (valid D.I)
        (by simp [valid,keep]) (fun t rt ht ↦ roundTrace u su.ok su.read nn su.load
          (fun large ↦ ht (cov t rt large)))
      rw [sum_filter] at good
      have total := add_le_add good bad
      rw [← sum_add_distrib] at total
      have eq (i : I) : (if valid D.I (τ i) then w i else 0) +
          (if valid D.I (τ i) then 0 else w i) = w i := by split <;> simp
      simp only [eq] at total
      simpa only [expense,Nat.cast_add] using total
    exact Or.inr (rates_of_straight s2 b2 cov)
  exact Or.inl (rates_of_straight s1 b1 cov)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
