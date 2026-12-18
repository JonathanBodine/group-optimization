module

public import GroupOptimization.Local.Polynomial

/-!
# Polynomial degree on a ring family

Only evaluations at members of the family matter for the transversal
argument. A low-degree function has a witnessing multivariate polynomial
evaluated on absence bits. Products add the budgets and finite sums take
their maximum.
-/

@[expose] public section

namespace GroupOptimization.Positive.Local

open Finset MvPolynomial

variable {V K ι : Type*} [DecidableEq V] [CommRing K]

/-- Representation on the realized domain by an absence-bit polynomial. -/
def Low (D : Finset (Finset V)) (d : ℕ) (f : Finset V → K) : Prop :=
  ∃ P : MvPolynomial V K, P.totalDegree ≤ d ∧ ∀ X ∈ D, eval (absent X) P = f X

namespace Low

variable {D : Finset (Finset V)} {d e : ℕ} {f g : Finset V → K}

theorem const (a : K) : Low D d (fun _ ↦ a) := ⟨C a, by simp, fun _ _ ↦ eval_C a⟩

theorem congr (hf : Low D d f) (he : ∀ X ∈ D, f X = g X) : Low D d g := by
  obtain ⟨P, hd, h⟩ := hf
  exact ⟨P, hd, fun X hx ↦ (h X hx).trans (he X hx)⟩

theorem add (hf : Low D d f) (hg : Low D d g) : Low D d (fun X ↦ f X + g X) := by
  obtain ⟨P, hp, h⟩ := hf
  obtain ⟨Q, hq, k⟩ := hg
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hp hq),
    fun X hx ↦ by rw [map_add, h X hx, k X hx]⟩

theorem sub (hf : Low D d f) (hg : Low D d g) : Low D d (fun X ↦ f X - g X) := by
  obtain ⟨P, hp, h⟩ := hf
  obtain ⟨Q, hq, k⟩ := hg
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hp hq),
    fun X hx ↦ by rw [map_sub, h X hx, k X hx]⟩

theorem mul (hf : Low D d f) (hg : Low D e g) : Low D (d+e) (fun X ↦ f X * g X) := by
  obtain ⟨P, hp, h⟩ := hf
  obtain ⟨Q, hq, k⟩ := hg
  exact ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq),
    fun X hx ↦ by rw [map_mul, h X hx, k X hx]⟩

theorem sum {s : Finset ι} {a : ι → Finset V → K} (h : ∀ i ∈ s, Low D d (a i)) :
    Low D d (fun X ↦ ∑ i ∈ s, a i X) := by
  unfold Low at h
  choose! P hp he using h
  refine ⟨∑ i ∈ s, P i, totalDegree_finsetSum_le hp, fun X hx ↦ ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i hi ↦ he i hi X hx

theorem prod {s : Finset ι} {a : ι → Finset V → K} (h : ∀ i ∈ s, Low D 1 (a i)) :
    Low D s.card (fun X ↦ ∏ i ∈ s, a i X) := by
  unfold Low at h
  choose! P hp he using h
  refine ⟨∏ i ∈ s, P i, (totalDegree_finsetProd _ _).trans ?_, fun X hx ↦ ?_⟩
  · simpa using sum_le_sum (s := s) (g := fun _ ↦ 1) hp
  rw [map_prod]
  exact prod_congr rfl fun i hi ↦ he i hi X hx

/-- Apply the polynomial test to the minimal positive sets. -/
theorem transversal (h : Low D d f) (hD : UnionInterClosed D) (h0 : ∅ ∈ D)
    {F : Finset V → ℝ} (hs : RewardSupermodular D F) (hz : f ∅ ≠ 0)
    (hp : ∀ X ∈ D, 0 < F X → f X = 0) :
    ∃ A : Finset V, A.card ≤ d ∧ ∀ X ∈ D, 0 < F X → (X ∩ A).Nonempty := by
  classical
  let R := D.filter (MinimalPositive D F)
  obtain ⟨P, hdeg, he⟩ := h
  have hv (s : Finset (Finset V)) (hs' : s ⊆ R) (hne : s.Nonempty) :
      eval (absent (cover s)) P = 0 := by
    have hm : ∀ Y ∈ s, MinimalPositive D F Y := fun _ hy ↦ (mem_filter.mp (hs' hy)).2
    have hu := cover_mem hD h0 (fun X hx ↦ (hm X hx).1)
    obtain ⟨Y, hy⟩ := hne
    rw [he _ hu]
    exact hp _ hu ((hm Y hy).2.1.trans_le (cover_top hD hs hm (hm Y hy).1 (subset_cover hy)))
  obtain ⟨A, ha, hit⟩ := polynomial_transversal ((he ∅ h0).trans_ne hz) hv
  refine ⟨A, ha.trans hdeg, fun X hx hf ↦ ?_⟩
  obtain ⟨Y, hy, hm⟩ := exists_minimal_positive hx hf
  exact (hit Y (mem_filter.mpr ⟨hm.1, hm⟩)).mono (inter_subset_inter hy Subset.rfl)

end Low

end GroupOptimization.Positive.Local
