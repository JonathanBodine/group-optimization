import GeneralDeltaChallenges.Narrow
import GeneralDeltaIP.Pricing.Size

/-!
# The small-input solver and its budget

A call made on a bounded matrix and demand can use the width of all
its registers after compression. Its entire time is bounded by a
polynomial in the outer dimension parameter.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

variable {D g a : ℕ} {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data}

theorem BinarySolverAt.narrow (solve : BinarySolverAt D g a) : NarrowAt D g a := by
  obtain ⟨q,d,e,run⟩ := solve
  exact fun _ ↦ ⟨q,d,e,fun K h _ ↦ run K h⟩

theorem StrongAt.binary (solve : StrongAt D g a) : BinarySolverAt D g a := by
  obtain ⟨q,d,e,run⟩ := solve
  refine ⟨q,d,e,fun K h ↦ ?_⟩
  obtain ⟨t,x,exec,calls,time,bits,ok⟩ := run K h
  refine ⟨t,x,exec,calls,time.trans (Nat.mul_le_mul_left 1 ?_),
    bits.trans (Nat.mul_le_mul_left 1 ?_),ok⟩
  · exact Nat.pow_le_pow_left (by omega) _
  exact Nat.pow_le_pow_left (by omega) _

theorem shortBudget {N : Ω → ℕ} (size : Time N (fun i ↦ (J i).size))
    (ok : ∀ i, Eligible D g a (J i))
    (entries : ∀ i r j, |(J i).sys.T r j| ≤ ((D.factorial * D : ℕ) : ℤ))
    (demands : ∀ i r, |(J i).sys.b r| ≤ (((J i).n * (D.factorial * D) : ℕ) : ℤ)) :
    Time N (fun i ↦ (compress (J i)).size + (compress (J i)).input.width) := by
  have hn : Time N (fun i ↦ (J i).n) :=
    size.mono fun i ↦ by unfold Center.Data.size; omega
  have hw := (hn.mul (.const (D.factorial * D))).mono fun _ ↦ Nat.size_le_self _
  refine compressTime (J := J) ((size.add (((Small.const 1).max
    ((Small.const (D.factorial * D).size).max hw)).add (.const 2))).mono fun i ↦ ?_)
  exact Nat.add_le_add_left (nonobjective_width (ok i).pins (entries i) (demands i)) _

theorem NarrowAt.call (solve : NarrowAt D g a)
    (arg : Act E (fun i ↦ (J i).input)) (size : Time E.N (fun i ↦ (J i).size))
    (ok : ∀ i, Eligible D g a (J i))
    (entries : ∀ i r j, |(J i).sys.T r j| ≤ ((D.factorial * D : ℕ) : ℤ))
    (demands : ∀ i r, |(J i).sys.b r| ≤ (((J i).n * (D.factorial * D) : ℕ) : ℤ)) :
    Computes E fun i out ↦ ∃ z, out = .ipAnswer z ∧ (J i).problem.Correct z := by
  obtain ⟨k, price⟩ := compressedCostBound
  obtain ⟨q,d,e,run⟩ := solve k
  have time := shortBudget size ok entries demands
  obtain ⟨v,hv,reply⟩ := subroutine (compressAct (J := J) arg) time
    fun i ↦ run (compress (J i)) (ok i).compress ⟨entries i, demands i, price (J i)⟩
  refine ⟨v,hv,fun i ↦ ?_⟩
  obtain ⟨z,eq,hz⟩ := reply i
  exact ⟨z,eq,(correct_compress (ok i) z).mp hz⟩

end GroupOptimization.GeneralDeltaIP.Pricing
