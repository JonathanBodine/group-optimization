import GeneralDeltaIP.FlowRestrict.Closed

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Limit

variable {G : Type} [AddCommGroup G] {g n r D : ℕ} {J : Instance G}


variable (π : Fin n → G) (σ : G)

def even (x : Fin n → ℤ) := 2 ∣ ∑ i, x i

theorem corr_add {x y : Fin n → ℤ} (hx : even x) (hy : even y) :
    correction π σ (x+y) = correction π σ x + correction π σ y := by
  unfold even at hx hy
  have div : ((∑ i, x i) + (∑ i, y i)) / 2 =
      ((∑ i, x i) / 2) + ((∑ i, y i) / 2) := by omega
  simp only [correction,Pi.add_apply,add_smul,sum_add_distrib,div]
  abel

theorem corr_sum {α : Type} {v : α → Fin n → ℤ} (h : ∀ i, even (v i)) (S : Finset α) :
    correction π σ (∑ k ∈ S, v k) = ∑ k ∈ S, correction π σ (v k) := by
  induction S using Finset.induction_on with
  | empty => simp [correction]
  | @insert i S hnot ih =>
    have ev : even (∑ k ∈ S, v k) := by
      simp only [even,Finset.sum_apply]
      rw [sum_comm]
      exact dvd_sum fun i _ ↦ h _
    rw [sum_insert hnot,sum_insert hnot,corr_add π σ (h _) ev,ih]

omit [AddCommGroup G] in
theorem parity (P : Path n) (v : Triple) (balanced : v ∈ W)
    (missing : ∀ k, P k = none → v k = 0) : even (emit P v) := by
  have eq : ∑ k, v k = 0 := by rw [Fin.sum_univ_three]; exact balanced
  simp only [even,emit,Finset.sum_apply,Pi.smul_apply]
  rw [sum_comm]
  nth_rw 1 [← sub_zero (∑ k, ∑ i, v k • pin (P k) i)]
  rw [← eq,← sum_sub_distrib]
  refine dvd_sum fun k _ ↦ ?_
  cases h : P k with
  | none => simp [missing k h]
  | some x =>
    obtain ⟨i,a⟩ := x
    cases a <;> simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]; omega

variable (C : Rule J) (i : Fin J.s)

theorem even_key (ok : J.Ready r) (j) : even (J.contrib i j) := by
  apply parity
  · have bal (j) : (J.T i).q j 0 + (J.T i).q j 1 + (J.T i).q j 2 = 0 := (J.T i).valid j
    simp only [W,Set.mem_ofPred_eq,Instance.move,Pi.sub_apply]
    linarith [bal j,bal (J.x i)]
  intro k hk
  simp [Instance.move,ok.valid.missing i k hk]

def label (j : Fin (J.T i).size) := J.shift i j - correction C.π C.σ (J.contrib i j)

theorem step_even (ok : J.Ready r) {v : Triple} {a b}
    (unit : v ∈ UnitTransferOrZero)
    (conf : Polyhedra.ConformalTo v ((J.T i).q b - (J.T i).q a)) :
    even (emit (J.A i) v) := by
  refine parity _ _ unit.1 fun k hk ↦ (conf k).1 ?_
  simp [ok.valid.missing i k hk]

theorem shiftSum (ok : J.Ready r) {a b} {d : ℕ} {v : Fin d → Triple} {t : Fin d → G}
    (ev : ∀ k, even (emit (J.A i) (v k))) (S : Finset (Fin d))
    (q : (J.T i).q b = (J.T i).q a + ∑ k ∈ S, v k)
    (h : (J.T i).h b = (J.T i).h a + ∑ k ∈ S, t k) :
    label C i b = label C i a + ∑ k ∈ S, (t k - correction C.π C.σ (emit (J.A i) (v k))) := by
  have eq : J.contrib i b = J.contrib i a + ∑ k ∈ S, emit (J.A i) (v k) := by
    rw [← Instance.emit_sum,Instance.contrib,Instance.contrib,← Instance.emit_add]
    congr 1
    unfold Instance.move
    rw [q];abel
  have sum : even (∑ k ∈ S, emit (J.A i) (v k)) := by
    simp only [even,Finset.sum_apply];rw [sum_comm];exact dvd_sum fun _ _ ↦ ev _
  unfold label Instance.shift
  rw [eq,corr_add _ _ (even_key i ok a) sum,corr_sum C.π C.σ ev,h,sum_sub_distrib]
  abel

end Limit

end GroupOptimization.GeneralDeltaIP.Flow.Tables
