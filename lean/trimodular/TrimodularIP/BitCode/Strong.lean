import TrimodularIP.BitCode.TabulateAct
import TrimodularIP.BitCode.LeafAct
import TrimodularIP.BitCode.CollectAct
import TrimodularIP.BitCode.ReferenceAct

/-!
# Lemma 3.3(a) with dimension-only arithmetic time

For each fixed exception budget the whole search can use the original
time parameter m + n. The register-width estimate remains valid on all
inputs, including those with thresholds of unbounded size.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Nearby

open GroupConstrainedIP GroupConstrainedIP.Certificates GroupSFM.Machine Program

/-- All children share one program at the next depth. The induction is
on the fixed budget, without a loop bound given by the numerical input. -/
theorem Node.treeAct (d : ℕ) {Ω : Type} {E : Env Ω} {A : Ω → Node}
    (ha : Act E (fun i ↦ (A i).source)) : Computes E (fun i ↦ (A i).reply d) := by
  induction d generalizing Ω with
  | zero => exact Node.leafAct ha
  | succ d ih =>
    let n := fun i ↦ (A i).count
    obtain ⟨v,hv,ok⟩ := tabulateAct
      (p := fun i j ↦ ((A i).child j).reply d) ha (Node.countAct ha) fun D arg idx ↦
        ih (A := fun i : Steps n ↦ (A i.1).child i.2)
          (Node.childAct (A := fun i : Steps n ↦ A i.1) (a := fun i ↦ i.2) arg idx)
    exact Node.collectAct ha hv ok

namespace Reference

/-- The arithmetic time bound uses neither the width of t nor the size
of the rational query. Only K affects the choice of the program. -/
theorem timedStrong (K : ℕ) :
    ∃ (q : ICode) (d e : ℕ), ∀ r : Reference K, Runs q d e (r.m + r.n) r.source r.ok := by
  let E := make (fun r : Reference K ↦ r.m + r.n) source dimWords
  have h : Act E source := Act.arg _ rfl
  have a := startAct h
  obtain ⟨v,hv,ok⟩ := finishAct a (Node.treeAct K a)
  exact Act.finish hv ok

/-- For short box, objective and threshold data, the same program has
polynomial width in m, n and the binary length of the query alone. -/
theorem timedStrongShort (K : ℕ) :
    ∃ (q : ICode) (a : ℕ), ∀ d : ℕ, ∃ b : ℕ, ∀ r : Reference K, r.ShortData d →
      ∃ t out, IExec q r.source t out ∧ t.calls = 0 ∧
        t.time ≤ (r.m + r.n + 2)^a ∧ t.bits ≤ (r.parameter + 2)^b ∧ r.ok out := by
  obtain ⟨q,a,e,run⟩ := timedStrong K
  refine ⟨q,a,fun d ↦ ?_⟩
  obtain ⟨b,hb⟩ := ((Small.base.add (input_width (K := K) d)).add (.const 2)).pow e
  refine ⟨b,fun r hr ↦ ?_⟩
  obtain ⟨t,out,hx,hc,ht,hw,ho⟩ := run r
  simp only [one_mul] at ht hw
  refine ⟨t,out,hx,hc,ht,hw.trans ?_,ho⟩
  apply le_trans _ (by simpa only [Nat.add_zero] using hb r 0 hr :
    (r.parameter + r.source.width + 2)^e ≤ (r.parameter + 2)^b)
  exact Nat.pow_le_pow_left (by unfold parameter; omega) e

end Reference
end GroupOptimization.TrimodularIP.Nearby
