import TrimodularIP.Negative.RepresentativeLaw

/-! # The signed polyhedron, its vertices and the recession term in §9 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Negative
open Circuits Matrix Sites Representatives Finset Function
open scoped Classical

variable {ι τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {a r : ι → ℝ}

/-- The polyhedron P_a. -/
def signedRows (V : Submodule ℝ (ι → ℝ)) (a : ι → ℝ) : Set (ι → ℝ) :=
  {u | Conforms u a ∧ ∀ v ∈ V, u ⬝ᵥ v = a ⬝ᵥ v}

/-- No nonconstant line lies in P_a. -/
theorem signedRows_pointed {d : ι → ℝ}
    (h : ∀ t : ℝ, r + t • d ∈ signedRows V a) : d = 0 := by
  ext i
  by_cases hi : a i = 0
  · have e := ((h 1).1 i).1 hi
    have f := ((h 0).1 i).1 hi
    simp at e f
    simpa [f] using e
  by_contra hn
  have he : d i * a i ≠ 0 := mul_ne_zero hn hi
  have hh := ((h ((-1 - r i * a i) / (d i * a i))).1 i).2
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,div_mul_cancel₀ _ he] at hh
  linarith

/-- A row is a vertex if no nontrivial segment in P_a passes through it
with the row strictly between the endpoints. -/
def SignedVertex (V : Submodule ℝ (ι → ℝ)) (a r : ι → ℝ) : Prop :=
  r ∈ signedRows V a ∧ ∀ (d : ι → ℝ) (s t : ℝ), 0 < s → 0 < t →
    r - s • d ∈ signedRows V a → r + t • d ∈ signedRows V a → d = 0

/-- A direction supported within the row permits a positive step. -/
theorem signed_step (hr : r ∈ signedRows V a) {d : ι → ℝ}
    (hs : support d ⊆ support r) (he : ∀ v ∈ V, d ⬝ᵥ v = 0) :
    ∃ t : ℝ, 0 < t ∧ r - t • d ∈ signedRows V a := by
  have step : ∃ t : ℝ, 0 < t ∧ Conforms (r - t • d) r := by
    by_cases hp : ∃ i, 0 < r i * d i
    · obtain ⟨t,_,ht,_,_,hc⟩ := boundary hs hp
      exact ⟨t,ht,hc⟩
    push Not at hp
    refine ⟨1,one_pos,fun i ↦ ⟨fun hi ↦ ?_,?_⟩⟩
    · have hd : d i = 0 := by
        by_contra hn
        exact hs hn hi
      simp [hi,hd]
    · rw [one_smul,Pi.sub_apply,sub_mul,mul_comm (d i)]
      exact sub_nonneg.mpr ((hp i).trans (mul_self_nonneg _))
  obtain ⟨t,ht,hc⟩ := step
  refine ⟨t,ht,hc.trans hr.1,fun v hv ↦ ?_⟩
  simp [sub_dotProduct,smul_dotProduct,he _ hv,hr.2 _ hv]

theorem signedVertex_iff (hr : r ∈ signedRows V a) :
    SignedVertex V a r ↔ IndependentPositions V (support r) := by
  constructor
  · intro hv d hs he
    obtain ⟨s,hs',h₁⟩ := signed_step hr hs he
    obtain ⟨t,ht',h₂⟩ := signed_step hr (d := -d) (by simpa using hs)
      (fun v hv ↦ by simp [he _ hv])
    exact hv.2 d s t hs' ht' h₁ (by simpa using h₂)
  intro hi
  refine ⟨hr,fun d s t hs ht h₁ h₂ ↦ hi d ?_ ?_⟩
  · intro i hd hz
    have hz' : r i = 0 := hz
    have hn : d i ≠ 0 := hd
    by_cases ha : a i = 0
    · have e := (h₂.1 i).1 ha
      simp [hz',ht.ne',hn] at e
    have e := (h₁.1 i).2
    have f := (h₂.1 i).2
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz',zero_sub,
      zero_add,neg_mul,mul_assoc,neg_nonneg] at e f
    exact mul_ne_zero hn ha (le_antisymm (nonpos_of_mul_nonpos_right e hs)
      (nonneg_of_mul_nonneg_right f ht))
  · intro v hv
    have e := h₂.2 v hv
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,hr.2 v hv,add_eq_left] at e
    exact (mul_eq_zero.mp e).resolve_left ht.ne'

theorem SignedVertex.integral (hr : SignedVertex V a r) (hv : UnitSpace V)
    (ha : IntegralOn V a) : ∃ w : ι → ℤ, realVec w = r := by
  apply ((signedVertex_iff hr.1).mp hr).integral hv
  intro q hq
  rw [hr.1.2 _ hq]
  exact ha q hq

variable [Fintype τ] (L : RepresentativeLaw V a τ)

theorem RepresentativeLaw.vertex (t : τ) : SignedVertex V a (realVec (L.r t)) :=
  (signedVertex_iff ⟨L.signs t,L.represents t⟩).mpr (by
    rw [support_realVec]
    exact L.independent t)

/-- The unused mass in each coordinate is precisely the absolute value
of the corresponding recession coordinate. -/
theorem RepresentativeLaw.decomposition :
    ∃ d : ι → ℝ, a = (∑ t, L.p t • realVec (L.r t)) + d ∧ Conforms d a ∧
      (∀ v ∈ V, d ⬝ᵥ v = 0) ∧
      (∀ u ∈ signedRows V a, ∀ t : ℝ, 0 ≤ t → u + t • d ∈ signedRows V a) ∧
      ∀ i, ∑ t, L.p t * |realVec (L.r t) i| = |a i| - |d i| := by
  let d := a - ∑ t, L.p t • realVec (L.r t)
  have orth (v) (hv : v ∈ V) : d ⬝ᵥ v = 0 := by
    simp only [d,sub_dotProduct,sum_dotProduct,smul_dotProduct,smul_eq_mul,
      L.represents _ v hv,← sum_mul,L.mass,one_mul,sub_self]
  have coord (i) : (a i = 0 → d i = 0) ∧ 0 ≤ d i * a i ∧
      ∑ t, L.p t * |realVec (L.r t) i| = |a i| - |d i| := by
    have e : d i = a i - ∑ t, L.p t * realVec (L.r t) i := by
      simp [d]
    have b := L.bound i
    rcases lt_trichotomy (a i) 0 with h | h | h
    · have f (t) := abs_of_nonpos (nonpos_of_mul_nonneg_left (L.signs t i).2 h)
      simp only [f,mul_neg,sum_neg_distrib,abs_of_neg h] at b ⊢
      have hd : d i ≤ 0 := by linarith
      refine ⟨fun hz ↦ (h.ne hz).elim,mul_nonneg_of_nonpos_of_nonpos hd h.le,?_⟩
      rw [abs_of_nonpos hd]
      linarith
    · have f (t) := (L.signs t i).1 h
      simp only [e,h,f]
      simp
    · have f (t) := abs_of_nonneg (nonneg_of_mul_nonneg_left (L.signs t i).2 h)
      simp only [f,abs_of_pos h] at b ⊢
      have hd : 0 ≤ d i := by linarith
      refine ⟨fun hz ↦ (h.ne' hz).elim,mul_nonneg hd h.le,?_⟩
      rw [abs_of_nonneg hd]
      linarith
  have hc : Conforms d a := fun i ↦ ⟨(coord i).1,(coord i).2.1⟩
  refine ⟨d,by simp [d],hc,orth,?_,fun i ↦ (coord i).2.2⟩
  intro u hu t ht
  refine ⟨fun i ↦ ⟨fun hi ↦ ?_,?_⟩,fun v hv ↦ ?_⟩
  · simp [(hu.1 i).1 hi, (hc i).1 hi]
  · rw [Pi.add_apply,add_mul]
    exact add_nonneg (hu.1 i).2 (hc.scale ht i).2
  · simp [add_dotProduct,smul_dotProduct,orth _ hv,hu.2 _ hv]

end GroupOptimization.TrimodularIP.Negative
