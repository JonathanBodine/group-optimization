import TrimodularIP.Sites.Dual

/-!
# Minimizing a sum of positions (Lemma 5.3)

For a minimizing congruence representative, the absence of rays of residue
two forces every used position to have a unit lift. Here we directly test
subtracting three copies of that position. This bypasses the intermediate
dependence in the manuscript's argument.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Finset Matrix

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

/-- Nonnegativity of a linear form on a rational cone can be tested on
its nonnegative primitive circuits. -/
theorem cone_nonneg (hs : Stable V) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ q, Circuit V q → 0 ≤ q → 0 ≤ f (realVec q))
    (x : ι → ℝ) (hx : x ∈ V) (hn : 0 ≤ x) : 0 ≤ f x := by
  obtain ⟨l, hl⟩ := decomposition hs hx
  rw [← hl.sum, total, map_list_sum, List.map_map]
  refine List.sum_nonneg fun w hw ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  obtain ⟨hp, hc, hc'⟩ := hl.terms t ht
  have hq : 0 ≤ t.dir := by
    intro i
    have hi : 0 ≤ x i := hn i
    rcases hi.eq_or_lt with e | e
    · have hz := (hc' i).1 e.symm
      simp [show t.dir i = 0 by simpa using hz]
    have := nonneg_of_mul_nonneg_left (hc' i).2 e
    simpa using this
  change 0 ≤ f (t.weight • realVec t.dir)
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg hp.le (hr _ hc hq)

/-- A minimizer cannot dominate three copies of any position whose
reading on the test point Y is positive. -/
theorem cannot_subtract_three {Y : ι → ℤ} (hY : ∀ i, 1 ≤ Y i)
    (H : ι → ℤ)
    (hmin : ∀ a : ι → ℤ, (∀ x ∈ V, 0 ≤ x → 0 ≤ realVec a ⬝ᵥ x) →
      (∀ z : ι → ℤ, realVec z ∈ V → (3 : ℤ) ∣ a ⬝ᵥ z - H ⬝ᵥ z) →
      H ⬝ᵥ Y ≤ a ⬝ᵥ Y) (i : ι) :
    ¬ ∀ x ∈ V, 0 ≤ x → 3 * x i ≤ realVec H ⬝ᵥ x := by
  classical
  intro h
  let a := H - Pi.single i 3
  have hdot (z : ι → ℤ) : a ⬝ᵥ z = H ⬝ᵥ z - 3 * z i := by
    simp [a, sub_dotProduct]
  have ha : realVec a = realVec H - Pi.single i 3 := by
    ext j
    by_cases e : j = i <;> simp [a, e]
  have hle := hmin a (by
    intro x hx hn
    rw [ha, sub_dotProduct, single_dotProduct]
    exact sub_nonneg.mpr (h x hx hn)) (by
    intro z _
    rw [hdot, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _))
  rw [hdot] at hle
  have := hY i
  omega

/-- Core of Lemma 5.3(b). Every position dominated by H is met by a
positive circuit of height one. The residue promise is stated directly on H. -/
theorem height_one_lift (hv : UnitSpace V) (H : ι → ℤ) (i : ι)
    (hdom : ∀ x ∈ V, 0 ≤ x → x i ≤ realVec H ⬝ᵥ x)
    (hres : ∀ q, Circuit V q → 0 ≤ q → (H ⬝ᵥ q) % 3 ≠ 2)
    (hmin : ¬ ∀ x ∈ V, 0 ≤ x → 3 * x i ≤ realVec H ⬝ᵥ x) :
    ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧ H ⬝ᵥ q = 1 := by
  by_contra! he
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    ⟨⟨fun w ↦ realVec H ⬝ᵥ w, fun x y ↦ dotProduct_add _ x y⟩,
      fun t x ↦ dotProduct_smul t (realVec H) x⟩
  let g : (ι → ℝ) →ₗ[ℝ] ℝ := f - (3 : ℝ) • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
  have hpos : ∀ q, Circuit V q → 0 ≤ q → 0 ≤ g (realVec q) := by
    intro q hc hq
    have hv' : 0 ≤ realVec q := by intro j; simpa using hq j
    have hd := hdom _ hc.elementary.mem hv'
    have heq : realVec H ⬝ᵥ realVec q = ((H ⬝ᵥ q : ℤ) : ℝ) := by
      simp [dotProduct]
    rw [heq, realVec_apply] at hd
    have hd' : q i ≤ H ⬝ᵥ q := by exact_mod_cast hd
    have hr := hres _ hc hq
    have hh := abs_le.mp (hv.unit q hc i)
    have hn : 0 ≤ q i := hq i
    have he' := he q hc hq
    have hle : 3 * q i ≤ H ⬝ᵥ q := by omega
    change 0 ≤ realVec H ⬝ᵥ realVec q - 3 * realVec q i
    rw [heq, realVec_apply, sub_nonneg]
    exact_mod_cast hle
  exact hmin fun x hx hn ↦ sub_nonneg.mp (cone_nonneg hv.stable g hpos x hx hn)

/-- Lemma 5.3(a,b) on the position space. The character is specified by
its congruence class on the lattice, and the no-residue-two hypothesis is
tested directly on the representative H. -/
theorem sites_and_lifts (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {Y : ι → ℤ} (hY : ∀ i, 1 ≤ Y i) (H : ι → ℤ)
    (hn : ∀ x ∈ V, 0 ≤ x → 0 ≤ realVec H ⬝ᵥ x)
    (hmin : ∀ a : ι → ℤ, (∀ x ∈ V, 0 ≤ x → 0 ≤ realVec a ⬝ᵥ x) →
      (∀ z : ι → ℤ, realVec z ∈ V → (3 : ℤ) ∣ a ⬝ᵥ z - H ⬝ᵥ z) →
      H ⬝ᵥ Y ≤ a ⬝ᵥ Y)
    (hres : ∀ q, Circuit V q → 0 ≤ q → (H ⬝ᵥ q) % 3 ≠ 2) :
    ∃ I : Finset ι, (∀ x ∈ V, realVec H ⬝ᵥ x = ∑ i ∈ I, x i) ∧
      ∀ i ∈ I, ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧
        ∀ j ∈ I, j ≠ i → q j = 0 := by
  classical
  obtain ⟨a, ha, he⟩ := integral_nonneg_dual ht hn
  let I := univ.filter fun i ↦ 0 < a i
  have lift (i : ι) (hi : i ∈ I) :
      a i = 1 ∧ ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧ ∀ j ∈ I, j ≠ i → q j = 0 := by
    have hi' := (mem_filter.mp hi).2
    have hd : ∀ x ∈ V, 0 ≤ x → x i ≤ realVec H ⬝ᵥ x := by
      intro x hx hx'
      rw [← he x hx]
      have hk : (1 : ℝ) ≤ realVec a i := by
        rw [realVec_apply]
        exact_mod_cast (show 1 ≤ a i by omega)
      refine (le_mul_of_one_le_left (hx' i) hk).trans ?_
      exact single_le_sum (f := fun j ↦ realVec a j * x j)
        (fun j _ ↦ mul_nonneg (by simpa using ha j) (hx' j)) (mem_univ i)
    obtain ⟨q, hq, hq', hqi, hu⟩ := height_one_lift hv H i hd hres
      (cannot_subtract_three hY H hmin i)
    have hs : (∑ j, a j * q j) = 1 := by
      have h := he _ hq.elementary.mem
      simp only [dotProduct, realVec_apply] at h
      have h' : a ⬝ᵥ q = H ⬝ᵥ q := by exact_mod_cast h
      exact h'.trans hu
    have hp (j : ι) : 0 ≤ a j * q j := mul_nonneg (ha j) (hq' j)
    have hai : a i = 1 := by
      have hr := single_le_sum (f := fun j ↦ a j * q j) (fun j _ ↦ hp j) (mem_univ i)
      rw [hs, hqi, mul_one] at hr
      omega
    refine ⟨hai, q, hq, hq', hqi, fun j hj hji ↦ ?_⟩
    have ht' := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ a k * q k)
      (subset_univ ({i, j} : Finset ι)) (fun k _ _ ↦ hp k)
    rw [sum_pair hji.symm, hs, hai, hqi] at ht'
    have hj' := (mem_filter.mp hj).2
    by_contra hne
    have hqj : 0 ≤ q j := hq' j
    have := mul_pos hj' (show 0 < q j by omega)
    omega
  refine ⟨I, fun x hx ↦ ?_, fun i hi ↦ (lift i hi).2⟩
  rw [← he x hx, dotProduct, ← sum_subset (subset_univ I) (by
    intro j _ hj
    have h0 : a j = 0 := by
      have : 0 ≤ a j := ha j
      simp only [I, mem_filter, mem_univ, true_and, not_lt] at hj
      omega
    simp [h0])]
  exact sum_congr rfl fun i hi ↦ by simp [(lift i hi).1]

/-- Lemma 5.3(c). The lift matrix is a right inverse on the sites. -/
theorem sites_independent {I : Finset ι}
    (hl : ∀ i ∈ I, ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧ ∀ j ∈ I, j ≠ i → q j = 0) :
    LinearIndependent ℝ (fun i : I ↦
      (LinearMap.proj i.val : (ι → ℝ) →ₗ[ℝ] ℝ).comp V.subtype) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a h i
  obtain ⟨q, hq, _, hi, hj⟩ := hl i.val i.property
  let v : V := ⟨realVec q, hq.elementary.mem⟩
  have h' := congrArg (fun g : V →ₗ[ℝ] ℝ ↦ g v) h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.subtype_apply, LinearMap.zero_apply, smul_eq_mul] at h'
  rw [sum_eq_single i] at h'
  · simpa [v, hi] using h'
  · intro j _ hji
    simp [v, hj j.val j.property (fun e ↦ hji (Subtype.ext e))]
  · simp

/-- Lemma 5.3(d,e). A finite family indexes the summands, with repeated
rays allowed. The explicit estimate implies the divergence assertion. -/
theorem charged_count {κ : Type} [Fintype κ] {I : Finset ι}
    {H Y : ι → ℤ} {B : ℤ}
    (he : ∀ x ∈ V, realVec H ⬝ᵥ x = ∑ i ∈ I, x i)
    (hres : ∀ q, Circuit V q → 0 ≤ q → (H ⬝ᵥ q) % 3 ≠ 2)
    (hB : ∀ i, Y i ≤ B) (q : κ → ι → ℤ)
    (hq : ∀ k, Circuit V (q k) ∧ 0 ≤ q k) (hs : ∑ k, q k = Y) :
    (∀ k, (H ⬝ᵥ q k) % 3 = 0 ∨ (H ⬝ᵥ q k) % 3 = 1) ∧
    ((univ.filter fun k ↦ (H ⬝ᵥ q k) % 3 ≠ 0).card : ℤ) ≤ B * I.card := by
  have eq (k : κ) : H ⬝ᵥ q k = ∑ i ∈ I, q k i := by
    have hp := he _ (hq k).1.elementary.mem
    simp only [dotProduct, realVec_apply] at hp
    exact_mod_cast hp
  constructor
  · intro k
    have := hres _ (hq k).1 (hq k).2
    omega
  calc
    _ = ∑ k, (if (H ⬝ᵥ q k) % 3 ≠ 0 then (1 : ℤ) else 0) := by
      rw [← sum_filter]; simp
    _ ≤ ∑ k, ∑ i ∈ I, q k i := by
      refine sum_le_sum fun k _ ↦ ?_
      have h0 : 0 ≤ ∑ i ∈ I, q k i := sum_nonneg fun i _ ↦ (hq k).2 i
      rw [eq]
      split <;> omega
    _ = ∑ i ∈ I, Y i := by rw [sum_comm, ← hs]; simp
    _ ≤ ∑ _i ∈ I, B := sum_le_sum fun i _ ↦ hB i
    _ = B * I.card := by simp [mul_comm]

/-- Lemma 5.3, all five conclusions for a given minimizer on the
position space. Congruence with H specifies the same class as the
character, so H determines which circuits are charged. -/
theorem minimizing_sites (hv : UnitSpace V) (ht : UnitSpace (orth V))
    {Y : ι → ℤ} {B : ℤ} (hY : ∀ i, 1 ≤ Y i) (hB : ∀ i, Y i ≤ B) (H : ι → ℤ)
    (hn : ∀ x ∈ V, 0 ≤ x → 0 ≤ realVec H ⬝ᵥ x)
    (hmin : ∀ a : ι → ℤ, (∀ x ∈ V, 0 ≤ x → 0 ≤ realVec a ⬝ᵥ x) →
      (∀ z : ι → ℤ, realVec z ∈ V → (3 : ℤ) ∣ a ⬝ᵥ z - H ⬝ᵥ z) →
      H ⬝ᵥ Y ≤ a ⬝ᵥ Y)
    (hres : ∀ q, Circuit V q → 0 ≤ q → (H ⬝ᵥ q) % 3 ≠ 2) :
    ∃ I : Finset ι, (∀ x ∈ V, realVec H ⬝ᵥ x = ∑ i ∈ I, x i) ∧
      (∀ i ∈ I, ∃ q, Circuit V q ∧ 0 ≤ q ∧ q i = 1 ∧ ∀ j ∈ I, j ≠ i → q j = 0) ∧
      LinearIndependent ℝ (fun i : I ↦
        (LinearMap.proj i.val : (ι → ℝ) →ₗ[ℝ] ℝ).comp V.subtype) ∧
      (∀ q, Circuit V q → 0 ≤ q → (H ⬝ᵥ q) % 3 = 0 ∨ (H ⬝ᵥ q) % 3 = 1) ∧
      ∀ (κ : Type) [Fintype κ] (q : κ → ι → ℤ),
        (∀ k, Circuit V (q k) ∧ 0 ≤ q k) → ∑ k, q k = Y →
        ((univ.filter fun k ↦ (H ⬝ᵥ q k) % 3 ≠ 0).card : ℤ) ≤ B * I.card := by
  obtain ⟨I, he, hl⟩ := sites_and_lifts hv ht hY H hn hmin hres
  refine ⟨I, he, hl, sites_independent hl, ?_, ?_⟩
  · intro q hq hp
    have := hres q hq hp
    omega
  · intro κ _ q hq hs
    exact (charged_count he hres hB q hq hs).2

end GroupOptimization.TrimodularIP.Sites
