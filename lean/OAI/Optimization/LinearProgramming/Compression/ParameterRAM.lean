import OAI.Optimization.LinearProgramming.Compression.ParameterPowerRAM
import OAI.Optimization.LinearProgramming.Compression.ParameterPolynomialRAM
import OAI.Optimization.LinearProgramming.RAM.NatCast
import OAI.Optimization.LinearProgramming.RAM.Footprint

/-! ## Initialization of the dimensions and cutoffs on the scalar/address RAM

The only input is the dimension in address register zero. For any prescribed fixed
natural polynomial `p` the same instruction list works for all dimensions. The initialized
registers contain the radius `B`, the grid denominator `2^(B+7)`, and `2^(p(N))`.
Both powers are also written as ordinary binary digit streams. No scalar bits are read.
-/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open RAM Polynomial

/-- The radius in Section 3 as a fixed natural polynomial. -/
noncomputable def parameterRadiusPolynomial : Polynomial ℕ := 100*(X+1)^3

noncomputable def parameterGridExponent : Polynomial ℕ := parameterRadiusPolynomial+7

@[simp] theorem parameterRadiusPolynomial_eval (n : ℕ) : parameterRadiusPolynomial.eval n = 100*(n+1)^3 := by
  simp [parameterRadiusPolynomial]

@[simp] theorem parameterGridExponent_eval (n : ℕ) : parameterGridExponent.eval n = 100*(n+1)^3+7 := by
  simp [parameterGridExponent]

/-- A prescribed polynomial is supplied in ascending coefficient order. These two
fixed lists are the binomial expansions of `100*(X+1)^3` and `100*(X+1)^3+7`. -/
def radiusCoefficients : List ℕ := [100,300,300,100]

def gridExponentCoefficients : List ℕ := [107,300,300,100]

private theorem radiusCoefficients_value (n : ℕ) :
    parameterCoefficientValue radiusCoefficients n = parameterRadiusPolynomial.eval n := by
  simp [parameterCoefficientValue,radiusCoefficients]; ring

private theorem gridExponentCoefficients_value (n : ℕ) :
    parameterCoefficientValue gridExponentCoefficients n = parameterGridExponent.eval n := by
  simp [parameterCoefficientValue,gridExponentCoefficients]; ring

/-- Scalar 0 receives the dimension, 1 holds one, 2 holds the radius, 3 and 4 hold
both exponents, and 5 and 6 hold both powers. After evaluating the polynomials, both
power loops reuse scalar 0 as their counter. The two address digit streams start at 8,
and address register 2 finishes just beyond the last digit. -/
def parameterBlockFromCoefficients (cs : List ℕ) : Block :=
  .seq (natCastBlock 0 1 1 0) <|
  .seq (parameterCoefficientBlock 0 1 2 radiusCoefficients) <|
  .seq (parameterCoefficientBlock 0 1 3 gridExponentCoefficients) <|
  .seq (parameterCoefficientBlock 0 1 4 cs) <|
  .seq (.op (.addrConst 2 8)) <|
  .seq (parameterPowerBlock 3 1 5 0) (parameterPowerBlock 4 1 6 0)

/-- The fully executable compiler from a fixed coefficient list to primitive code. -/
def parameterProgramFromCoefficients (cs : List ℕ) : Program :=
  (parameterBlockFromCoefficients cs).compile 0 ++ [.halt 0]

/-- Exact primitive step count before halt, including both doubling loops. -/
def parameterStepsFromCoefficients (cs : List ℕ) (n : ℕ) : ℕ :=
  (4*n+4) + (parameterCoefficientSteps radiusCoefficients +
    (parameterCoefficientSteps gridExponentCoefficients + (parameterCoefficientSteps cs +
    (1 + ((6*(100*(n+1)^3+7)+7) + (6*parameterCoefficientValue cs n+7))))))

/-- An explicit natural bound for every counter and every polynomial-evaluation intermediate.
The dyadic scalars themselves have at most this many doublings. -/
noncomputable def parameterCounterCap (p : Polynomial ℕ) (n : ℕ) : ℕ :=
  1+n + parameterRadiusPolynomial.eval (n+1) + parameterGridExponent.eval (n+1) +
    p.eval (n+1) + parameterGridExponent.eval n + p.eval n

noncomputable def parameterBits (p : Polynomial ℕ) (n : ℕ) : ℕ := 3+4*parameterCounterCap p n

/-- All returned values and the two binary streams. Digits are in most-significant-first order. -/
structure ParameterOutput {K : Type*} [Field K] (p : Polynomial ℕ) (n : ℕ) (t : Memory K) : Prop where
  radius : t.data 2 = ((100*(n+1)^3:ℕ):K)
  gridExponent : t.data 3 = ((100*(n+1)^3+7:ℕ):K)
  cutoffExponent : t.data 4 = ((p.eval n : ℕ) : K)
  grid : t.data 5 = (2:K)^(100*(n+1)^3+7)
  cutoff : t.data 6 = (2:K)^(p.eval n)
  gridDigits : ∀ r≤parameterGridExponent.eval n, t.index (8+r) = if r=0 then 1 else 0
  cutoffDigits : ∀ r≤p.eval n, t.index ((8+parameterGridExponent.eval n+1)+r) = if r=0 then 1 else 0
  tapeEnd : t.index 2 = (8+parameterGridExponent.eval n+1)+p.eval n+1

/-- The initializer can run with live input scalars above its scratch registers. Only
address registers 1–3 and the two output tapes can change in the address bank. -/
structure ParameterFrame {K : Type*} (p : Polynomial ℕ) (n : ℕ) (entry finish : Memory K) : Prop where
  scalarsFromSeven : ∀ i, 7 ≤ i → finish.data i=entry.data i
  addresses : ∀ i, i≠1 → i≠2 → i≠3 → (i < 8 ∨ (8+parameterGridExponent.eval n+1)+p.eval n+1 ≤ i) →
    finish.index i=entry.index i

theorem parameter_nat_bits (j : ℕ) : ratBits (j:ℚ) ≤ 3+j := by
  simp only [ratBits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  rw [show Nat.log2 1=0 by decide, Nat.add_zero]
  exact Nat.add_le_add_left (Nat.log2_le_self j) _

theorem parameter_pow_bits (j : ℕ) : ratBits ((2:ℚ)^j) ≤ 3+4*j := by
  have cast : ((2 ^ j : ℕ) : ℚ) = (2 : ℚ) ^ j := Nat.cast_pow 2 j
  rw [← cast]
  simp only [ratBits, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.log2_two_pow]
  change 3 + j + 0 ≤ 3 + 4 * j
  omega

/-- The physical parameter initializer uses only ordered-field arithmetic. A supplied scalar
policy can bound intermediate integers and dyadic powers independently of the data word type. -/
theorem parameterBlockFromCoefficients_generic {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cs : List ℕ) (p : Polynomial ℕ) (hev : ∀ n, parameterCoefficientValue cs n = p.eval n)
    (m : Memory K) (n : ℕ) (hdim : m.index 0=n) (P : K → Prop) (hm : m.AllData P)
    (hn : ∀ j≤parameterCounterCap p n, P (j:K)) (hp : ∀ j≤parameterCounterCap p n, P ((2:K)^j)) :
    ∃ t, Block.Eval (Memory.AllData P) (parameterBlockFromCoefficients cs) m (parameterStepsFromCoefficients cs n) t ∧
      ParameterOutput p n t ∧ ParameterFrame p n m t := by
  let cap := parameterCounterCap p n
  have hnN : n ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  have hB : parameterRadiusPolynomial.eval (n+1) ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  have hG : parameterGridExponent.eval (n+1) ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  have hP : p.eval (n+1) ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  have hge : parameterGridExponent.eval n ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  have hpe : p.eval n ≤ cap := by dsimp [cap,parameterCounterCap]; omega
  obtain ⟨s,e₀,h₀,h₁,_,is₀,fs₀⟩ := natCastBlock_correct P m 0 1 1 0 n (by decide) (by decide) hdim hm
    (by simpa using hn 1 (by dsimp [cap,parameterCounterCap]; omega)) (fun j hj => hn j (hj.trans hnN))
  obtain ⟨a,e₁,ha,ia,fa⟩ := parameterCoefficientBlock_spec P s 0 1 2 n radiusCoefficients
    (by decide) (by decide) h₀ h₁ e₀.safe_end (fun j hj => hn j ((hj.trans_eq (radiusCoefficients_value _)).trans hB))
  obtain ⟨b,e₂,hb,ib,fb⟩ := parameterCoefficientBlock_spec P a 0 1 3 n gridExponentCoefficients
    (by decide) (by decide) ((fa 0 (by decide)).trans h₀) ((fa 1 (by decide)).trans h₁)
    e₁.safe_end (fun j hj => hn j ((hj.trans_eq (gridExponentCoefficients_value _)).trans hG))
  obtain ⟨c,e₃,hc,ic,fc⟩ := parameterCoefficientBlock_spec P b 0 1 4 n cs
    (by decide) (by decide) ((fb 0 (by decide)).trans ((fa 0 (by decide)).trans h₀))
    ((fb 1 (by decide)).trans ((fa 1 (by decide)).trans h₁))
    e₂.safe_end (fun j hj => hn j ((hj.trans_eq (hev _)).trans hP))
  rw [radiusCoefficients_value] at ha
  rw [gridExponentCoefficients_value] at hb
  rw [hev] at hc
  let v := c.putIndex 2 8
  have e₄ : Block.Eval (Memory.AllData P) (.op (.addrConst 2 8)) c 1 v :=
    Block.Eval.op_addrConst c 2 8 e₃.safe_end e₃.safe_end
  have h1c : v.data 1 = 1 := (fc 1 (by decide)).trans ((fb 1 (by decide)).trans ((fa 1 (by decide)).trans h₁))
  obtain ⟨d,e₅,hE,_,hdcur,fd,id₅,dd⟩ := parameterPowerBlock_spec P v 8 3 1 5 0 _
    (by decide) (by simp [v]) ((fc 3 (by decide)).trans hb) h1c (by decide) (by decide)
    (by decide) (by decide) (by decide) e₄.safe_end (fun j hj => hp j (hj.trans hge))
    (fun j hj => hn j (hj.trans hge))
  obtain ⟨t,e₆,hcut,_,htcur,ft,fi,dt⟩ := parameterPowerBlock_spec P d _ 4 1 6 0 _
    (by omega : 4 ≤ 8+parameterGridExponent.eval n+1) hdcur ((fd 4 (by decide) (by decide)).trans hc)
    ((fd 1 (by decide) (by decide)).trans h1c) (by decide) (by decide) (by decide)
    (by decide) (by decide) e₅.safe_end (fun j hj => hp j (hj.trans hpe)) (fun j hj => hn j (hj.trans hpe))
  refine ⟨t,?_,⟨?_,?_,?_,?_,hcut,?_,dt,htcur⟩,?_,?_⟩
  · change Block.Eval (fun s => ∀ j, P (s.data j)) (parameterBlockFromCoefficients cs) m
        (parameterStepsFromCoefficients cs n) t
    simpa only [parameterBlockFromCoefficients,parameterStepsFromCoefficients,hev,parameterGridExponent_eval]
      using e₀.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))))
  · simpa using (ft 2 (by decide) (by decide)).trans ((fd 2 (by decide) (by decide)).trans
      ((fc 2 (by decide)).trans ((fb 2 (by decide)).trans ha)))
  · simpa using (ft 3 (by decide) (by decide)).trans ((fd 3 (by decide) (by decide)).trans
      ((fc 3 (by decide)).trans hb))
  · exact (ft 4 (by decide) (by decide)).trans ((fd 4 (by decide) (by decide)).trans hc)
  · simpa using (ft 5 (by decide) (by decide)).trans hE
  · intro r hr
    exact (fi _ (by omega) (by omega) (Or.inl (by omega))).trans (dd r hr)
  · intro i hi
    rw [ft i (by omega) (by omega), fd i (by omega) (by omega)]
    change c.data i = m.data i
    rw [fc i (by omega),fb i (by omega),fa i (by omega),fs₀ i (by omega) (by omega)]
  · intro i h₁i h₂i h₃i hfar
    rw [fi i h₂i h₃i (by omega), id₅ i h₂i h₃i (by omega)]
    change (c.putIndex 2 8).index i=m.index i
    rw [Memory.putIndex_ne _ h₂i _,ic,ib,ia,is₀ i h₁i]

/-- A polynomial that covers the exact time, all intermediate rational encodings, and
all address values. Its coefficients include the actual fixed program and branch overhead. -/
noncomputable def parameterResourcePolynomialFromCoefficients (cs : List ℕ) (p : Polynomial ℕ) : Polynomial ℕ :=
  let t := (4*X+4) + (C (parameterCoefficientSteps radiusCoefficients) +
    (C (parameterCoefficientSteps gridExponentCoefficients) + (C (parameterCoefficientSteps cs) +
    (1 + ((6*parameterGridExponent+7) + (6*p+7)))))) + 1
  let totals := 1+X + parameterRadiusPolynomial.comp (X+1) + parameterGridExponent.comp (X+1) +
    p.comp (X+1) + parameterGridExponent + p
  t + (3+4*totals) + C (addressBudget (parameterProgramFromCoefficients cs)) + X + 1

theorem parameterListResourcePolynomial_eval (cs : List ℕ) (p : Polynomial ℕ)
    (hev : ∀ n, parameterCoefficientValue cs n = p.eval n) (n : ℕ) :
    (parameterResourcePolynomialFromCoefficients cs p).eval n = (parameterStepsFromCoefficients cs n+1) +
      parameterBits p n + addressBudget (parameterProgramFromCoefficients cs)+n+1 := by
  unfold parameterResourcePolynomialFromCoefficients parameterStepsFromCoefficients parameterBits parameterCounterCap
  dsimp only
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_comp,parameterGridExponent_eval,hev]

end Compression
end LinearProgramming
end Optimization
end OAI
