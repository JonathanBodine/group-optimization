import TrimodularIP.BitCode.Reference
import TrimodularIP.RecoveryCode.Storage

/-!
# Lemma 3.3(a) with the short-data parameter list

The same code works for all shortness degrees. Only the exponents in
the bounds depend on that degree and on the fixed neighborhood budget.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Reference

open GroupSFM.Machine GroupConstrainedIP Finset Margin UnitBox RationalTape

variable {K : ℕ}

/-- Sum of the binary rational sizes of the supplied query coordinates. -/
def queryLength (r : Reference K) := ∑ j, ratSize (r.u j)

def parameter (r : Reference K) := r.m + r.n + r.queryLength

/-- A uniform promise on the numerical data outside the query.
In particular the integral threshold is covered. -/
def ShortData (r : Reference K) (d : ℕ) : Prop :=
  max (r.X.encoded r.w).width (Value.rat r.t).width ≤ (r.m + r.n + 2)^d

theorem words : Time (@parameter K) (fun r ↦ r.source.words) := by
  have hm : Time (@parameter K) (fun r ↦ r.m) :=
    Small.base.mono fun i ↦ by unfold parameter; omega
  have hn : Time (@parameter K) (fun r ↦ r.n) :=
    Small.base.mono fun i ↦ by unfold parameter; omega
  have row := (hn.add hn).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have box := (mat.add ((rhs.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)
  simp only [source,Value.words,Recovery.encoded_words,Value.rats_words,Value.mask_words]
  exact (box.add (((Small.const 1).add ((row.add rhs).add (.const 1))).add (.const 1))).add
    (.const 1)

theorem query_width (r : Reference K) : (Value.rats r.u).width ≤ r.queryLength := by
  exact Finset.sup_le fun j _ ↦ single_le_sum (f := fun i ↦ ratSize (r.u i))
    (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

theorem input_width (d : ℕ) :
    Small (@parameter K) (fun r _ ↦ r.ShortData d) (fun r ↦ r.source.width) := by
  have h : Small (@parameter K) (fun r _ ↦ r.ShortData d)
      (fun r ↦ max (r.X.encoded r.w).width (Value.rat r.t).width) := by
    refine ⟨d,fun r B hr ↦ hr.trans (Nat.pow_le_pow_left ?_ _)⟩
    unfold parameter
    omega
  refine (h.max Small.base).mono fun r ↦ ?_
  have q : (Value.rats r.u).width ≤ r.parameter :=
    (query_width r).trans (Nat.le_add_left ..)
  have z : (Value.mask r.J).width ≤ 0 := Finset.sup_le fun _ _ ↦ le_rfl
  change max _ (max _ (max (Value.rats r.u).width (Value.mask r.J).width)) ≤ _
  omega

/-- The displayed running-time parameters in Lemma 3.3(a). The box,
objective and threshold still occur in the input. Neither bound on the
right charges their actual width separately. No modulus, dependence
witness or shortness hint is supplied to the algorithm. -/
theorem timedShort (K : ℕ) :
    ∃ q : ICode, ∀ d : ℕ, ∃ e f : ℕ, ∀ r : Reference K, r.ShortData d →
      ∃ t out, IExec q r.source t out ∧ t.calls = 0 ∧
        t.time ≤ (r.parameter + 2)^e ∧ t.bits ≤ (r.parameter + 2)^f ∧ r.ok out := by
  obtain ⟨q,a,b,run⟩ := timed K
  refine ⟨q,fun d ↦ ?_⟩
  have hw := input_width (K := K) d
  have hs := (words.of_time.add hw)
  obtain ⟨e,he⟩ := (hs.add (.const 2)).pow a
  obtain ⟨f,hf⟩ := ((hs.add hw).add (.const 2)).pow b
  refine ⟨e,f,fun r hr ↦ ?_⟩
  obtain ⟨t,out,hx,hc,ht,hb,ho⟩ := run r
  simp only [one_mul] at ht hb
  exact ⟨t,out,hx,hc,ht.trans (by simpa only [size,Nat.add_zero] using he r 0 hr),
    hb.trans (by simpa only [size,Nat.add_zero] using hf r 0 hr),ho⟩

end GroupOptimization.TrimodularIP.Nearby.Reference
