import TrimodularIP.Representatives.Projection

/-!
# Integral decomposition and generation on a positive support

Paper II supplies conformal decompositions with a fresh pivot at every step.
A unit pivot in an integral vector forces the corresponding coefficient to
be an integer. This is the lattice assertion of Lemma 2.1(c).
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {x : ι → ℝ} {q z : ι → ℤ}

private theorem pivotWeights (hV : UnitSpace V) (l : List (Term ι))
    (ht : ∀ t ∈ l, 0 < t.weight ∧ Circuit V t.dir) (hp : Pivots l)
    (he : total l = realVec z) :
    ∀ t ∈ l, ∃ n : ℕ, 0 < n ∧ t.weight = n := by
  induction l generalizing z with
  | nil => simp
  | cons u l ih =>
    obtain ⟨⟨i, hi, hz⟩, hp'⟩ := hp
    obtain ⟨hu, hc⟩ := ht u List.mem_cons_self
    have bound := abs_le.mp (hV.unit _ hc i)
    have hrow : u.weight * (u.dir i : ℝ) = (z i : ℝ) := by
      simpa [Term.value, hz] using congrFun he i
    have eq : u.weight = ((z i).natAbs : ℝ) := by
      have ht' : |(u.dir i : ℝ)| = 1 := by
        rcases (show u.dir i = 1 ∨ u.dir i = -1 by omega) with h | h <;> simp [h]
      have hh := congrArg abs hrow
      rw [abs_mul, abs_of_pos hu, ht', mul_one] at hh
      simpa using hh
    intro t h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by exact_mod_cast (eq ▸ hu : (0:ℝ) < ((z i).natAbs : ℝ)), eq⟩
    · let y := z - (z i).natAbs • u.dir
      have hy : total l = realVec y := by
        rw [total_cons] at he
        have he' : realVec y = realVec z - u.value := by
          ext j
          simp [y, Term.value, eq]
        rw [he', ← he, add_sub_cancel_left]
      exact ih (fun s hs ↦ ht s (List.mem_cons_of_mem _ hs)) hp' hy t h

/-- The real decomposition supplied by Paper II has positive integral
coefficients on an integral input in a TU space. Its length is at most
the dimension of the space. -/
theorem integralDecomposition (hV : UnitSpace V) (hz : realVec z ∈ V) :
    ∃ l, Decomposes V (realVec z) l ∧ ∀ t ∈ l, ∃ n : ℕ, 0 < n ∧ t.weight = n := by
  obtain ⟨l, hl⟩ := decomposition hV.stable hz
  exact ⟨l, hl, pivotWeights hV l
    (fun t ht ↦ ⟨(hl.terms _ ht).1, (hl.terms _ ht).2.1⟩) hl.pivots hl.sum⟩

/-- Transfer membership from every conforming circuit to a lattice vector.
No topological closure of the target additive subgroup is assumed. -/
theorem fromConformal (hV : UnitSpace V) (hz : realVec z ∈ V)
    {G : AddSubgroup (ι → ℤ)}
    (h : ∀ q, Circuit V q → Conforms (realVec q) (realVec z) → q ∈ G) : z ∈ G := by
  obtain ⟨l, hl, hn⟩ := integralDecomposition hV hz
  have aux (m : List (Term ι)) (hs : ∀ t ∈ m, t ∈ l) :
      ∃ y ∈ G, total m = realVec y := by
    induction m with
    | nil => exact ⟨0, G.zero_mem, by simp⟩
    | cons t m ih =>
      obtain ⟨y, hy, he⟩ := ih fun u hu ↦ hs u (List.mem_cons_of_mem _ hu)
      have ht := hs t List.mem_cons_self
      obtain ⟨n, _, hw⟩ := hn t ht
      obtain ⟨_, hq, hc⟩ := hl.terms t ht
      refine ⟨n • t.dir + y, G.add_mem (G.nsmul_mem (h _ hq hc) n) hy, ?_⟩
      rw [total_cons, he]
      ext i
      simp [Term.value, hw]
  obtain ⟨w, hw, he⟩ := aux l fun _ h' ↦ h'
  rw [hl.sum] at he
  rwa [realVec_injective he]

omit [Fintype ι] in
theorem nonneg_of_conforms (hx : 0 ≤ x) (hc : Conforms (realVec q) x) : 0 ≤ q := by
  intro i
  have hp : 0 ≤ realVec q i := by
    rcases (show 0 ≤ x i from hx i).eq_or_lt with hi | hi
    · exact ((hc i).1 hi.symm).ge
    · exact nonneg_of_mul_nonneg_left (hc i).2 hi
  simpa using hp

theorem fromPositive (hV : UnitSpace V) (hz : realVec z ∈ V) (hp : 0 ≤ z)
    {G : AddSubgroup (ι → ℤ)}
    (h : ∀ q, Circuit V q → 0 ≤ q → support q ⊆ support z → q ∈ G) : z ∈ G := by
  apply fromConformal hV hz
  intro q hq hc
  have hz' : 0 ≤ realVec z := fun i ↦ by simpa using hp i
  exact h q hq (nonneg_of_conforms hz' hc) (by simpa using hc.subset)

/-- A signed lattice vector on a nonnegative support is a difference of
two nonnegative lattice vectors on the same support. -/
theorem positiveDifference (hV : UnitSpace V) (hx : x ∈ V) (hx' : 0 ≤ x)
    (hz : realVec z ∈ V) (hs : support z ⊆ support x) :
    ∃ u w : ι → ℤ, z = u - w ∧
      (realVec u ∈ V ∧ 0 ≤ u ∧ support u ⊆ support x) ∧
      (realVec w ∈ V ∧ 0 ≤ w ∧ support w ⊆ support x) := by
  let t := ∑ i, |-(z i : ℝ) / x i|
  have ht : 0 ≤ t := sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨w, hw, hb, _⟩ := hV.round (V.smul_mem t hx) 0
  have wn : 0 ≤ w := fun i ↦ (Int.floor_nonneg.mpr (mul_nonneg ht (hx' i))).trans (hb i).1
  have wz (i : ι) (hi : x i = 0) : w i = 0 :=
    le_antisymm (by simpa [hi] using (hb i).2) (wn i)
  have zz (i : ι) (hi : x i = 0) : z i = 0 := not_ne_iff.mp (fun h ↦ hs h hi)
  refine ⟨z + w, w, (add_sub_cancel_right z w).symm, ⟨?_, ?_, ?_⟩, hw, wn,
    fun i h hi ↦ h (wz i hi)⟩
  · rw [show realVec (z + w) = realVec z + realVec w by ext; simp]
    exact V.add_mem hz hw
  · intro i
    change 0 ≤ z i + w i
    by_cases hi : x i = 0
    · simp [zz i hi, wz i hi]
    have pos := lt_of_le_of_ne (show 0 ≤ x i from hx' i) (Ne.symm hi)
    have bound : -(z i : ℝ) / x i ≤ t := (le_abs_self _).trans
      (single_le_sum (f := fun j ↦ |-(z j : ℝ) / x j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))
    have hneg : -z i ≤ ⌊(t • x) i⌋ := Int.le_floor.mpr (by
      rw [Int.cast_neg, Pi.smul_apply, smul_eq_mul]
      exact (div_le_iff₀ pos).mp bound)
    exact neg_le_iff_add_nonneg'.mp (hneg.trans (hb i).1)
  · intro i h hi
    exact h (by simp [zz i hi, wz i hi])

/-- Lemma 2.1(c), positive circuits generate the lattice on any positive
support. This formulation eliminates the generated subgroup into any
additive subgroup containing the generators. -/
theorem fromSupportedPositive (hV : UnitSpace V) (hx : x ∈ V) (hx' : 0 ≤ x)
    (hz : realVec z ∈ V) (hs : support z ⊆ support x)
    {G : AddSubgroup (ι → ℤ)}
    (h : ∀ q, Circuit V q → 0 ≤ q → support q ⊆ support x → q ∈ G) : z ∈ G := by
  obtain ⟨u, w, he, ⟨hu, hun, hus⟩, hw, hwn, hws⟩ := positiveDifference hV hx hx' hz hs
  rw [he]
  exact G.sub_mem (fromPositive hV hu hun (fun q hq hp hs' ↦ h q hq hp (hs'.trans hus)))
    (fromPositive hV hw hwn (fun q hq hp hs' ↦ h q hq hp (hs'.trans hws)))

/-- The integral points of a real subspace, under addition. -/
def lattice (V : Submodule ℝ (ι → ℝ)) : AddSubgroup (ι → ℤ) where
  carrier := {z | realVec z ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change realVec (u + v) ∈ V
    rw [show realVec (u + v) = realVec u + realVec v by ext; simp]
    exact V.add_mem hu hv
  neg_mem' := by
    intro u hu
    change realVec (-u) ∈ V
    rw [show realVec (-u) = -realVec u by ext; simp]
    exact V.neg_mem hu

/-- Lemma 2.1(c), the equality of the generated lattice and the
sublattice supported on the positive vector. -/
theorem positiveGenerators (hV : UnitSpace V) (hx : x ∈ V) (hx' : 0 ≤ x) :
    AddSubgroup.closure {q : ι → ℤ | Circuit V q ∧ 0 ≤ q ∧ support q ⊆ support x} =
      lattice (inside V (support x)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro q ⟨hq, _, hs⟩
    exact mem_inside.mpr ⟨hq.elementary.mem, by simpa using hs⟩
  · intro z hz
    obtain ⟨hm, hs⟩ := mem_inside.mp (show realVec z ∈ inside V (support x) from hz)
    exact fromSupportedPositive hV hx hx' hm (by simpa using hs)
      (fun q hq hp hs' ↦ AddSubgroup.subset_closure ⟨hq, hp, hs'⟩)

/-- The congruence kernel of an integral row. -/
def neutral (p : ℕ) (h : ι → ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {z | (p : ℤ) ∣ h ⬝ᵥ z}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change (p : ℤ) ∣ h ⬝ᵥ (u + v)
    rw [dotProduct_add]
    exact dvd_add hu hv
  neg_mem' := by
    intro u hu
    change (p : ℤ) ∣ h ⬝ᵥ (-u)
    rw [dotProduct_neg]
    exact dvd_neg.mpr hu

end GroupOptimization.TrimodularIP.Representatives
