import TrimodularIP.Adaptive.Token
import TrimodularIP.RecoveryCode.Weights

/-! # One uniform threshold routine on the entire legal domain -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical


abbrev Tester := ∀ {m n : ℕ}, UnitBox (Fin m) n → Vec ℤ n → ℤ → ℕ → Bool

structure Access (q : Tester) : Prop where
  good : ∀ {m n} (w : Vec ℤ n), GoodTest (ι := Fin m) w (fun X t T ↦ q X w t T)
  code : ∃ (r : ICode) (d e : ℕ), ∀ {m n} (X : UnitBox (Fin m) n) (w : Vec ℤ n) t T,
    X.Admissible → 2 ≤ T →
    GroupConstrainedIP.Runs r d e (size (paddedTestInput X w t T))
      (paddedTestInput X w t T) (fun y ↦ y = .bit (q X w t T))

theorem getAccess (tests : PaddedTests) : ∃ q, Access q := by
  obtain ⟨r,d,e,h⟩ := tests
  have hr {m n} (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ) :
      ∃ b, (X.Admissible → X.TrialAnswer w t T b) ∧
      (X.Admissible → 2 ≤ T →
        GroupConstrainedIP.Runs r d e (size (paddedTestInput X w t T))
          (paddedTestInput X w t T) (fun y ↦ y = .bit b)) := by
    by_cases ht : X.Admissible ∧ 2 ≤ T
    · obtain ⟨u,y,run,hc,hs,hw,b,he,ok⟩ := h X w t T ht.2 (rank ht.1)
        (rank_minors ht.1.full ht.1.minors)
      exact ⟨b,fun _ ↦ ok,fun _ _ ↦ ⟨u,y,run,hc,hs,hw,he⟩⟩
    obtain ⟨z,hz⟩ := goodTest_exists (ι := Fin m) w
    exact ⟨z X t T,fun hx ↦ hz _ hx _ _,fun hx hl ↦ (ht ⟨hx,hl⟩).elim⟩
  exact ⟨fun X w t T ↦ (hr X w t T).choose,
    fun w X hx t T ↦ (hr X w t T).choose_spec.1 hx,
    r,d,e,fun X w t T ↦ (hr X w t T).choose_spec.2⟩

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem invoke {q : Tester} (h : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (ht : Binary src (fun i ↦ .rat (t i))) (hT : Binary src (fun i ↦ token (m i) (T i))) :
    Binary src (fun i ↦ .bit (q (X i) (w i) (t i) (T i))) := by
  obtain ⟨r,d,e,run⟩ := h.code
  have call : Binary (fun i ↦ paddedTestInput (X i) (w i) (t i) (T i))
      (fun i ↦ .bit (q (X i) (w i) (t i) (T i))) :=
    Binary.of_runs fun i ↦ run (X i) (w i) (t i) (T i) (hx i) (hl i)
  exact (seed.pair (arg.pair (ht.pair hT))).seq call

end GroupOptimization.TrimodularIP.UnitBox.Recovery
