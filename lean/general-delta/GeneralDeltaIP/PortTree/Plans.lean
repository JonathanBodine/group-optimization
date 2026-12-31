import GeneralDeltaIP.PortTree.Wings
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Basis

/-! # Integral witnesses for transfers, including the pinned coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Hub

open Finset Matrix GroupConstrainedIP Gain Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k} (H : Hub S)

def nodes : Fin N ⊕ Fin k → Finset (Fin b)
  | .inl _ => ∅
  | .inr j => if S.incident H.u j then wing S H.u j else ∅

def report : (Fin N ⊕ Fin k) → (Coordinates N k → ℤ) → Transfer
  | .inl i, w => ![w (.inl i), -w (.inl i), 0]
  | .inr j, w => if S.incident H.u j then Traces.port w j else 0

structure Plan (r : Fin N ⊕ Fin k) (w : Coordinates N k → ℤ) : Prop where
  joint : Joint S (H.nodes r) w
  pinned : ∀ d ∈ H.J, w d = 0
  support : ∀ a, w (.inl a) ≠ 0 → a ∈ H.F ∧ H.owner a = r

def Plus (r : Fin N ⊕ Fin k) (w : Coordinates N k → ℤ) : Prop :=
  H.Plan r w ∧ ∀ a : Fin N, 0 ≤ w (.inl a)

def Bad (r : Fin N ⊕ Fin k) : Prop :=
  ∃ w, H.Plus r w ∧ H.report r w = 0 ∧ w ∘ Sum.inl ≠ 0

def Offer (r : Fin N ⊕ Fin k) (w : Coordinates N k → ℤ) : Prop :=
  H.Plus r w ∧ (H.Bad r → w = 0)

variable {H} {r : Fin N ⊕ Fin k} {w v : Coordinates N k → ℤ}

theorem Plan.zero (H : Hub S) (r : Fin N ⊕ Fin k) : H.Plan r 0 :=
  ⟨Traces.zeros H.valid, fun _ _ ↦ rfl, fun _ nz ↦ (nz rfl).elim⟩

theorem Plan.add (hw : H.Plan r w) (hv : H.Plan r v) : H.Plan r (w + v) := by
  refine ⟨?_, fun d hd ↦ by simp [hw.pinned d hd, hv.pinned d hd], ?_⟩
  · have h := Traces.combine H.valid (w := ![w,v]) (U := H.nodes r)
      univ (by intro j _; fin_cases j; exact hw.joint; exact hv.joint) (fun _ ↦ (1 : ℤ))
    simpa [Fin.sum_univ_two, Pi.add_def] using h
  · intro a h
    by_cases ha : w (.inl a) = 0
    · exact hv.support a (by simpa [ha] using h)
    · exact hw.support a ha

theorem Plan.neg (hw : H.Plan r w) : H.Plan r (-w) := by
  refine ⟨?_, fun d hd ↦ by simp [hw.pinned d hd], fun a h ↦ hw.support a (by simpa using h)⟩
  have h := Traces.combine H.valid (w := fun _ : Unit ↦ w) (U := H.nodes r)
    univ (fun _ _ ↦ hw.joint) (fun _ ↦ (-1 : ℤ))
  simpa [Pi.neg_def] using h

theorem Offer.zero (H : Hub S) (r : Fin N ⊕ Fin k) : H.Offer r 0 :=
  ⟨⟨Plan.zero H r, fun _ ↦ le_rfl⟩, fun _ ↦ rfl⟩

theorem Offer.add (hw : H.Offer r w) (hv : H.Offer r v) : H.Offer r (w + v) :=
  ⟨⟨hw.1.1.add hv.1.1, fun a ↦ add_nonneg (hw.1.2 a) (hv.1.2 a)⟩,
   fun h ↦ by rw [hw.2 h, hv.2 h, zero_add]⟩

theorem Offer.sum {ι : Type} (A : Finset ι) (f : ι → Coordinates N k → ℤ)
    (hf : ∀ i, H.Offer r (f i)) : H.Offer r (∑ i ∈ A, f i) := by
  induction A using Finset.induction_on with
  | empty => simpa using Offer.zero H r
  | @insert a A ha ih => rw [sum_insert ha]; exact (hf a).add ih

variable (H)

@[simp] theorem report_zero (r : Fin N ⊕ Fin k) : H.report r 0 = 0 := by
  cases r with
  | inl a => funext i; fin_cases i <;> simp [report]
  | inr j => simp [report]; intro; rfl

theorem report_add (r : Fin N ⊕ Fin k) (w v : Coordinates N k → ℤ) :
    H.report r (w + v) = H.report r w + H.report r v := by
  cases r with
  | inl a => funext i; fin_cases i <;> simp [report, add_comm]
  | inr j => by_cases h : S.incident H.u j <;> simp [report, h]; rfl

theorem report_neg (r : Fin N ⊕ Fin k) (w : Coordinates N k → ℤ) :
    H.report r (-w) = -H.report r w := by
  apply eq_neg_of_add_eq_zero_left
  rw [← report_add, neg_add_cancel, report_zero]

theorem report_sum (r : Fin N ⊕ Fin k) {ι : Type} (A : Finset ι)
    (f : ι → Coordinates N k → ℤ) :
    H.report r (∑ i ∈ A, f i) = ∑ i ∈ A, H.report r (f i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => rw [sum_insert hi, report_add, ih, sum_insert hi]

end GroupOptimization.GeneralDeltaIP.Packing.Hub
