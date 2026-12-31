import GeneralDeltaIP.Window.Recovery
import GeneralDeltaIP.Contract.Promise
import TrimodularIP.Reduction.Working

/-!
# The singleton group instance of Paper II, Lemma 11.2

Generalize TrimodularIP.Reduction.Preprocess to a fixed positive bound.
The LP minimizes the negated integer objective. In the unbounded case the
working vertex optimizes zero while the returned ray improves the original
objective. No normalization or change of variables is required.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open TrimodularIP.Short

variable {I : Instance} {Δ : ℕ}

theorem Query.valid_of_working (Q : Query I Δ) (hΔ : 1 ≤ Δ)
    (hv : WorkingVertex (request I.A I.b I.c) Δ (-intVec ℚ Q.f) Q.v)
    (hd : ∀ d, Q.ray = some d → I.A *ᵥ d ≤ 0 ∧ 0 < I.c ⬝ᵥ d) :
    Q.Valid := by
  refine ⟨hΔ, hv.1, ?_, hd, ?_⟩
  · intro y hy
    have he : ratVec ℝ (-intVec ℚ Q.f) = -intVec ℝ Q.f := by
      ext j
      simp [ratVec, intVec]
    have hm := hv.2.1 y hy
    rw [he, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hm
    exact hm
  rintro ⟨x,hx⟩
  obtain ⟨z,hz,ho,hw⟩ := hv.2.2 ⟨x, request_feasible.mpr hx⟩
  refine ⟨z, request_feasible.mp hz, fun y hy ↦ ?_, fun i ↦ ?_⟩
  · have he := ho y (request_feasible.mpr hy)
    change evaluate (-intVec ℚ Q.f) z ≤ evaluate (-intVec ℚ Q.f) y at he
    rw [eval_neg, eval_neg, neg_le_neg_iff] at he
    exact_mod_cast he
  · have he := hw i
    change |(overQ I.A *ᵥ (intVec ℚ z - Q.v.val)) i| ≤ (((I.n + 1 - 1)*Δ:ℕ):ℚ) at he
    simpa using he

/-- The actual output encodings of the Paper II routine. -/
inductive Prepared (I : Instance) (Δ : ℕ) : Value → Prop
  | infeasible (h : I.Correct .infeasible) :
    Prepared I Δ (.pair (LinearReply.infeasible (n := I.n)).encode (.bit false))
  | optimal (x v : Fractions I.n) (h : (Query.mk (I := I) (Δ := Δ) v none).Valid) :
    Prepared I Δ (.pair (LinearReply.optimal x).encode (.fractions v))
  | unbounded (x y v : Fractions I.n) (d : Vec ℤ I.n)
      (h : (Query.mk (I := I) (Δ := Δ) v (some d)).Valid) :
    Prepared I Δ (.pair (LinearReply.unbounded x y d).encode (.fractions v))

theorem prepare (hΔ : 1 ≤ Δ) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Instance, I.Promised Δ →
      Runs q d e (I.m + I.n + 1) (request I.A I.b I.c).input (Prepared I Δ) := by
  obtain ⟨q,hq⟩ := proximityInColumnSpace Δ hΔ
  obtain ⟨d,e,he⟩ := hq Unit
  refine ⟨q,d,e,?_⟩
  intro I hI
  obtain ⟨t,out,h₁,h₂,h₃,h₄,a,ha,hb⟩ := he (request I.A I.b I.c) (AddEquiv.refl _)
    hI.1 hI.rankMinors
  refine ⟨t,out,h₁,h₂,h₃,h₄,?_⟩
  rcases hb with ⟨rfl,rfl⟩|⟨v,rfl,hv⟩
  · exact .infeasible (no_integer ha)
  cases a with
  | infeasible =>
    have hh := LP.real_feasible (A := I.A) hv.1.1
    rw [LP.cast_int] at hh
    exact (ha _ hh).elim
  | optimal x =>
    change WorkingVertex (request I.A I.b I.c) Δ (integers (-I.c)).val v at hv
    rw [neg_val] at hv
    exact .optimal x v (Query.valid_of_working _ hΔ hv (by simp))
  | unbounded x y d =>
    have h0 : WorkingVertex (request I.A I.b I.c) Δ (-intVec ℚ (0 : Vec ℤ I.n)) v := by
      have he0 : -intVec ℚ (0 : Vec ℤ I.n) = 0 := by ext; simp
      rw [he0]
      exact hv
    obtain ⟨hz,hc⟩ := integral_improvement (A := I.A) (b := I.b)
      (c := (integers (-I.c)).val) (d := d) ha.1 ha.2.2.2.1
    rw [neg_val,eval_neg,neg_lt_zero] at hc
    refine .unbounded x y v d (Query.valid_of_working _ hΔ h0 ?_)
    intro w hw
    cases Option.some.inj hw
    exact ⟨hz, by exact_mod_cast hc⟩

theorem exists_query (hΔ : 1 ≤ Δ) (hI : I.Promised Δ) :
    I.Correct .infeasible ∨ ∃ Q : Query I Δ, Q.Valid := by
  obtain ⟨_,_,_,r⟩ := prepare hΔ
  obtain ⟨_,_,_,_,_,_,hp⟩ := r I hI
  cases hp with
  | infeasible h => exact .inl h
  | optimal _ _ h | unbounded _ _ _ _ h => exact .inr ⟨_,h⟩

end GroupOptimization.GeneralDeltaIP.Window
