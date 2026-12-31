import GeneralDeltaChallenges.Programs
import TrimodularIP.Contract.Encoding
import GroupOptimization.RAM.Determinism

/-! # Injective input encoding and uniqueness of the returned answer -/

namespace GroupOptimization.GeneralDeltaIP

open GroupSFM.Machine Polyhedra IP

private theorem integerVector_eq {n : ℕ} {x y : Vec ℤ n} :
    Value.integerVector x = Value.integerVector y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have e := eq_of_heq (Value.vec.inj h).2
  funext j
  exact Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun e j))

/-- Even when a dimension vanishes, the vector lengths recover both dimensions.
This is the integer-objective specialization of the trimodular encoding proof. -/
theorem Instance.input_injective : Function.Injective Instance.input := by
  rintro ⟨m,n,A,b,c⟩ ⟨m',n',A',b',c'⟩ h
  obtain ⟨hA,hb,hc⟩ := show Value.integerMatrix A = Value.integerMatrix A' ∧
      Value.integerVector b = Value.integerVector b' ∧
      Value.integerVector c = Value.integerVector c' from by
    simpa only [Instance.input,Value.pair.injEq] using h
  have hm : m = m' := (Value.vec.inj hb).1
  have hn : n = n' := (Value.vec.inj hc).1
  subst m' n'
  have mat : A = A' := by
    have e := eq_of_heq (Value.vec.inj hA).2
    exact Matrix.ext fun i j ↦ congrFun (integerVector_eq.mp (congrFun e i)) j
  obtain rfl := integerVector_eq.mp hb
  obtain rfl := integerVector_eq.mp hc
  subst A'
  rfl

/-- Both bounds hold for every run. The encoding fixes the returned answer
even when several integer maximizers exist. -/
theorem SolvesOn.deterministic {P : Instance → Prop} (h : SolvesOn P) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, P I →
      (∃! run : Cost × Value, IExec q I.input run.1 run.2) ∧
      ∀ t out, IExec q I.input t out →
        t.calls = 0 ∧ t.time ≤ (I.m + I.n + 2)^d ∧
        t.bits ≤ (I.m + I.n + I.input.width + 2)^e ∧
        ∃! a : Answer I.n, out = .ipAnswer a ∧ I.Correct a := by
  obtain ⟨q,d,e,solve⟩ := h
  refine ⟨q,d,e,fun I hI ↦ ?_⟩
  obtain ⟨t,out,run,hc,ht,hb,a,enc,ok⟩ := solve I hI
  constructor
  · refine ⟨(t,out),run,fun r hr ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hr.deterministic run
    exact Prod.ext h₁ h₂
  intro u v hv
  obtain ⟨rfl,rfl⟩ := run.deterministic hv
  simp only [one_mul] at ht hb
  exact ⟨hc,ht,hb,a,⟨enc,ok⟩,fun b h ↦ TrimodularIP.answer_injective (h.1.symm.trans enc)⟩

end GroupOptimization.GeneralDeltaIP
