import GeneralDeltaIP.MarkedPartition.Results
import GeneralDeltaIP.TraceCircuit.Results

/-! # Finding a residue-zero centre with bounded traces

Round in the coupled kernel so the error is bounded on the auxiliary
coordinates too. Discarding circuits to correct the residue increases
the bound by at most one per discarded circuit.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h n e d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n}

/-- Project a rounded lift to a binary word. The rounding error itself
witnesses proximity to the original face. -/
private theorem round_face (c : Coupled T E π) {y : Fin N → ℝ} (hy : InFace T univ d y) :
    ∃ a : Fin N → ℤ, (∀ i, a i = 0 ∨ a i = 1) ∧ T *ᵥ a = 0 ∧ Near T E π a d 0 := by
  obtain ⟨v, hv, proj⟩ := c.up _ hy.2.2
  obtain ⟨u, hu, close⟩ := round_kernel c.tu c.full v hv
  have ker : realMatrix E *ᵥ realGain u = 0 := by
    rw [real_image, hu]
    ext
    simp [realGain]
  refine ⟨u ∘ π, ?_, ?_, v - realGain u, ?_, ?_, ?_⟩
  · intro i
    have hi : v (π i) = y i := congrFun proj i
    have le := hy.2.1 i (mem_univ i)
    have pos : 0 ≤ y i := le_trans (by positivity) le.1
    have hdist := abs_lt.mp (close (π i))
    have lo : -1 < u (π i) := by exact_mod_cast (show -1 < (u (π i) : ℝ) by linarith)
    have up : u (π i) < 2 := by exact_mod_cast (show (u (π i) : ℝ) < 2 by linarith)
    change u (π i) = 0 ∨ u (π i) = 1
    omega
  · have eq := c.down _ ker
    change realMatrix T *ᵥ realGain (u ∘ π) = 0 at eq
    rw [real_image] at eq
    simpa [realGain, funext_iff] using eq
  · rw [mulVec_sub, hv, ker, sub_zero]
  · change InFace T univ d (v ∘ π - realGain (u ∘ π) + realGain (u ∘ π))
    rwa [sub_add_cancel, proj]
  · intro j
    simpa [realGain] using (close j).le

/-- Lift the discarded circuits together and add their traces to the
old error. The resulting centre represents the same face point. -/
private theorem near_sub (c : Coupled T E π) {a : Fin N → ℤ} (near : Near T E π a d 0)
    {m B : ℕ} {f : Fin m → Fin N → ℤ} (circ : ∀ j, PositiveCircuit T univ (f j))
    {s : Finset (Fin m)} (size : s.card ≤ B) :
    Near T E π (a - ∑ j ∈ s, f j) d B := by
  obtain ⟨x, hx, face, bound⟩ := near
  choose g ker proj small using fun j ↦ c.circuit (circ j)
  refine ⟨x + ∑ j ∈ s, g j, ?_, ?_, ?_⟩
  · rw [mulVec_add, hx, mulVec_sum, sum_eq_zero (fun j _ ↦ ker j), add_zero]
  · have eq : (x + ∑ j ∈ s, g j) ∘ π + realGain (a - ∑ j ∈ s, f j) =
        x ∘ π + realGain a := by
      funext i
      have hi (j) : g j (π i) = (f j i : ℝ) := congrFun (proj j) i
      simp only [realGain, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
        Finset.sum_apply, hi, Int.cast_sub, Int.cast_sum]
      abel
    rwa [eq]
  · intro i
    rw [Pi.add_apply, Finset.sum_apply]
    refine (abs_add_le _ _).trans (add_le_add (by simpa using bound i) ?_)
    calc
      _ ≤ ∑ j ∈ s, |g j i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, (1 : ℝ) := sum_le_sum fun j _ ↦ small j i
      _ = (s.card : ℝ) := by simp
      _ ≤ (B : ℝ) := by exact_mod_cast size

/-- At modulus M, at most M^r circuit lifts are needed to correct
the gain of the initial rounded word. -/
theorem traceCenter : TraceCenter := by
  intro N h n e r d M T E π W hM tu full c face
  obtain ⟨y, hy⟩ := face
  obtain ⟨a, bin, ker, near⟩ := round_face c hy
  obtain ⟨z, m, f, s, bz, hz, res, size, circ, eq⟩ := discard_circuits tu full bin ker W hM
  refine ⟨z, bz, hz, res, ?_⟩
  rw [eq]
  exact near_sub c near circ size

end GroupOptimization.GeneralDeltaIP.Gain
