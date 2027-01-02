import TrimodularIP.RecoveryCode.CandidateCode
import TrimodularIP.RecoveryCode.HalvingLoop
import TrimodularIP.RecoveryCode.StageLoop

/-! # Correctness of an individual optimizer trial -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {m n : ℕ} {X Y : UnitBox (Fin m) n} {x y w c : Vec ℤ n} {t : ℤ} {f : ℕ}

structure Outcome (X : UnitBox (Fin m) n) (w : Vec ℤ n) (T : ℕ) (stop : Bool)
    (answer : Value) : Prop where
  sound : stop = true → X.reply w answer
  final : ∀ R, WeightBoundAt R → (R ≤ T ∨ Nat.card (Fin m) ≤ T) → stop = true

theorem rejected {a b : ℤ} {k T : ℕ} (hw : Window X w a b k)
    (h : X.TrialAnswer w a T false) : Outcome X w T true noResult := by
  refine ⟨fun _ ↦ .inl ⟨rfl,fun x hx ↦ ?_⟩,fun _ _ _ ↦ rfl⟩
  exact Bool.false_ne_true (h.1 ⟨x,hx,(hw.covers x hx).1⟩)

theorem checked {T : ℕ} (h : Fixing w t T X Y) (hy : ∀ i, i ∈ Y.fixed)
    (hyes : X.TrialAnswer w t T true)
    (hub : ∀ y, X.Feasible (realVec y) → w ⬝ᵥ y ≤ t) :
    Outcome X w T (decide (consistent Y w t (candidate h.valid)))
      (withResult (.integerVector (candidate h.valid))) := by
  constructor
  · intro hc
    have ok := consistent_qualifies h (of_decide_eq_true hc)
    exact .inr ⟨_,rfl,ok.1,fun y h' ↦ (hub y h').trans ok.2⟩
  intro R hr ht
  obtain ⟨x,hx⟩ := h.exactTrial _ hr ht (hyes.2 R hr ht rfl)
  exact decide_eq_true (consistent_of_solution h.valid hy hx)

variable {T k : ℕ} {q : Tester} {a b : ℤ}

def threshold (q : Tester) (X : UnitBox (Fin m) n) (w : Vec ℤ n) (T : ℕ)
    (a b : ℤ) (k : ℕ) := (interval (fun t ↦ q X w t T) a b k).1

theorem after_search (test : Access q) (h : X.Admissible)
    (hw : Window X w a b k) (ha : q X w a T = true) :
    X.TrialAnswer w (threshold q X w T a b k) T true ∧
      ∀ x, X.Feasible (realVec x) → w ⬝ᵥ x ≤ threshold q X w T a b k := by
  obtain ⟨he,hu⟩ := reaches (q := fun t ↦ q X w t T) hw
    (fun z ↦ (test.good w X h z T).1) ha
  change q X w (threshold q X w T a b k) T = true at he
  exact ⟨he ▸ test.good w X h _ T,hu⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
