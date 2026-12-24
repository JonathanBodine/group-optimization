import TrimodularIP.Representatives.Integral

/-!
# Restriction, projection and signed lifts

Projected vectors keep the original finite index type, with deleted coordinates
set to zero. This realizes a coordinate projection without changing labels.
In particular several successive projections can be compared by equality.

Lemma 2.1(d) is proved by adding a nonnegative vector on the hidden support,
then taking a conforming summand meeting a visible position. Minimality in
the projection and primitivity force its projection to be the given circuit.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} {S D : Set ι} {V : Submodule ℝ (ι → ℝ)}
  {x : ι → ℝ} {q : ι → ℤ}

/-- Forget the coordinates in S. Erased entries are padded by zero. -/
def hide {A : Type} [Zero A] (S : Set ι) (x : ι → A) : ι → A :=
  fun i ↦ if i ∈ S then 0 else x i

@[simp] theorem hide_of_mem {A : Type} [Zero A] (x : ι → A) {i : ι} (h : i ∈ S) :
    hide S x i = 0 := by simp [hide, h]

@[simp] theorem hide_of_notMem {A : Type} [Zero A] (x : ι → A) {i : ι} (h : i ∉ S) :
    hide S x i = x i := by simp [hide, h]

@[simp] theorem hide_hide {A : Type} [Zero A] (S D : Set ι) (x : ι → A) :
    hide D (hide S x) = hide (S ∪ D) x := by
  ext i
  by_cases h : i ∈ S <;> by_cases k : i ∈ D <;> simp [hide, h, k]

@[simp] theorem hide_realVec (S : Set ι) (q : ι → ℤ) :
    hide S (realVec q) = realVec (hide S q) := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp] theorem hide_neg {A : Type} [AddGroup A] (S : Set ι) (q : ι → A) :
    hide S (-q) = -hide S q := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem hide_nonneg {A : Type} [Zero A] [Preorder A] (S : Set ι) {u : ι → A}
    (h : 0 ≤ u) : 0 ≤ hide S u := by
  intro i
  by_cases hi : i ∈ S
  · exact (hide_of_mem u hi).ge
  · simpa [hi] using h i

theorem hide_eq_zero {A : Type} [Zero A] {u : ι → A} :
    hide S u = 0 ↔ support u ⊆ S := by
  constructor
  · intro h i hi
    by_contra hn
    exact hi (by simpa [hn] using congrFun h i)
  · intro h
    ext i
    by_cases hi : i ∈ S
    · exact hide_of_mem _ hi
    · exact (hide_of_notMem _ hi).trans (not_ne_iff.mp (fun e ↦ hi (h e)))

/-- The padded linear coordinate projection. -/
def forget (S : Set ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := hide S
  map_add' u v := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' t v := by ext i; by_cases h : i ∈ S <;> simp [h]

/-- The image after removing S. -/
def project (V : Submodule ℝ (ι → ℝ)) (S : Set ι) := V.map (forget S)

/-- The part of V supported entirely inside S. -/
def inside (V : Submodule ℝ (ι → ℝ)) (S : Set ι) := V ⊓ LinearMap.ker (forget S)

theorem mem_inside : x ∈ inside V S ↔ x ∈ V ∧ support x ⊆ S := by
  change x ∈ V ∧ hide S x = 0 ↔ _
  rw [hide_eq_zero]

theorem mem_project : x ∈ project V S ↔ ∃ y ∈ V, hide S y = x := Iff.rfl

theorem hide_mem (S : Set ι) (hx : x ∈ V) : hide S x ∈ project V S :=
  mem_project.mpr ⟨x, hx, rfl⟩

theorem project_zero (hx : x ∈ project V S) {i : ι} (hi : i ∈ S) : x i = 0 := by
  obtain ⟨y, _, rfl⟩ := mem_project.mp hx
  exact hide_of_mem y hi

theorem project_project (V : Submodule ℝ (ι → ℝ)) (S D : Set ι) :
    project (project V S) D = project V (S ∪ D) := by
  ext v
  rw [mem_project, mem_project]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_project.mp hx
    exact ⟨_, hy, (hide_hide _ _ _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hide_mem S hx, hide_hide _ _ _⟩

variable [Fintype ι]

theorem circuit_inside (h : Circuit (inside V S) q) : Circuit V q := by
  obtain ⟨hv, hs⟩ := mem_inside.mp h.elementary.mem
  refine ⟨⟨h.elementary.ne, hv, fun y hy hn hsub ↦ ?_⟩, h.primitive⟩
  exact h.elementary.minimal y (mem_inside.mpr ⟨hy, hsub.trans hs⟩) hn hsub

theorem unit_inside (hV : UnitSpace V) (S : Set ι) : UnitSpace (inside V S) := by
  refine ⟨?_, fun q hq ↦ hV.unit _ (circuit_inside hq)⟩
  intro x hx f
  obtain ⟨hm, hs⟩ := mem_inside.mp hx
  refine mem_inside.mpr ⟨hV.stable x hm f, fun i hi ↦ hs ?_⟩
  intro he
  exact hi (by simp [specialize, he])

omit [Fintype ι] in
theorem stable_project (hV : Stable V) (S : Set ι) : Stable (project V S) := by
  intro x hx f
  obtain ⟨y, hy, rfl⟩ := mem_project.mp hx
  refine mem_project.mpr ⟨_, hV _ hy f, ?_⟩
  ext i
  by_cases hi : i ∈ S <;> simp [hi, specialize]

/-- The projection of a conforming circuit meeting a visible position
is exactly the primitive projected circuit, including orientation. -/
theorem conformalLift (hV : UnitSpace V) (hq : Circuit (project V S) q)
    (hx : x ∈ V) (hxq : hide S x = realVec q) :
    ∃ A, Circuit V A ∧ hide S A = q ∧ Conforms (realVec A) x := by
  obtain ⟨i, hi⟩ := exists_coord hq.elementary.ne
  have hiS : i ∉ S := fun h ↦ hi (project_zero hq.elementary.mem h)
  have xeq : x i = realVec q i := by simpa [hiS] using congrFun hxq i
  obtain ⟨A, hA, hc, hiA⟩ := conformalAt hV.stable hx (xeq ▸ hi : x i ≠ 0)
  have hv : realVec (hide S A) ∈ project V S := by
    rw [← hide_realVec]
    exact hide_mem _ hA.elementary.mem
  have sub : support (realVec (hide S A)) ⊆ support (realVec q) := by
    rw [← hide_realVec, ← hxq]
    intro j hj
    by_cases hjS : j ∈ S
    · exact (hj (hide_of_mem _ hjS)).elim
    · have hja : realVec A j ≠ 0 := by simpa [mem_support, hjS] using hj
      simpa [mem_support, hjS] using (hc.subset hja)
  obtain ⟨t, ht⟩ := hq.elementary.line hv sub
  have e := hq.content ht i
  rw [hide_of_notMem _ hiS] at e
  have ha : (A i).natAbs = 1 := by
    have he := abs_le.mp (hV.unit A hA i)
    omega
  have hqi : (q i).natAbs = 1 := Nat.eq_one_of_dvd_one
    ⟨_, ha.symm.trans e⟩
  have xp : 0 < (q i : ℝ) * (A i : ℝ) := by
    rw [← realVec_apply, ← xeq]
    exact hc.strict (by simpa using hiA)
  have eq : A i = q i := by
    have hmul : 0 < q i * A i := by exact_mod_cast xp
    rcases (show A i = 1 ∨ A i = -1 by omega) with h | h <;>
      rw [h] at hmul <;> simp only [mul_one, mul_neg] at hmul <;> omega
  have ht' : t = 1 := by
    have hti := congrFun ht i
    rw [realVec_apply, hide_of_notMem _ hiS, eq, Pi.smul_apply, smul_eq_mul] at hti
    exact mul_right_cancel₀ hi (hti.symm.trans (one_mul _).symm)
  refine ⟨A, hA, realVec_injective ?_, hc⟩
  rwa [ht', one_smul] at ht

theorem project_lift (hV : UnitSpace V) (hq : Circuit (project V S) q) :
    ∃ A, Circuit V A ∧ hide S A = q := by
  obtain ⟨v, hv, he⟩ := mem_project.mp hq.elementary.mem
  obtain ⟨A, hA, ha, _⟩ := conformalLift hV hq hv he
  exact ⟨A, hA, ha⟩

/-- Coordinate projections preserve rationality and the ternary circuit bound. -/
theorem unit_project (hV : UnitSpace V) (S : Set ι) : UnitSpace (project V S) := by
  refine ⟨stable_project hV.stable _, fun q hq i ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := project_lift hV hq
  by_cases hi : i ∈ S
  · simp [hi]
  · simpa [hi] using hV.unit _ hA i

/-- Lemma 2.1(d), first sign. Add a sufficiently large multiple of the
positive witness before extracting a conforming circuit. -/
theorem nonnegativeLift (hV : UnitSpace V) (hx : x ∈ V) (hx' : 0 ≤ x)
    (hq : Circuit (project V (support x)) q) :
    ∃ A, Circuit V A ∧ hide (support x) A = q ∧ ∀ i ∈ support x, 0 ≤ A i := by
  obtain ⟨v, hv, he⟩ := mem_project.mp hq.elementary.mem
  let t := ∑ i, |-(v i) / x i|
  have ht (i : ι) (hi : i ∈ support x) : 0 ≤ (v + t • x) i := by
    have pos := lt_of_le_of_ne (show 0 ≤ x i from hx' i) (Ne.symm hi)
    have bound : -(v i) / x i ≤ t := (le_abs_self _).trans
      (single_le_sum (f := fun j ↦ |-(v j) / x j|) (fun j _ ↦ abs_nonneg _) (mem_univ i))
    change 0 ≤ v i + t * x i
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((div_le_iff₀ pos).mp bound)
  have he' : hide (support x) (v + t • x) = realVec q := by
    rw [← he]
    ext j
    by_cases hj : x j = 0 <;> simp [hide, mem_support, hj]
  obtain ⟨A, hA, hq', hc⟩ := conformalLift hV hq (V.add_mem hv (V.smul_mem _ hx)) he'
  refine ⟨A, hA, hq', fun i hi ↦ ?_⟩
  have hA' : 0 ≤ realVec A i := by
    rcases (ht i hi).eq_or_lt with e | e
    · exact ((hc i).1 e.symm).ge
    · exact nonneg_of_mul_nonneg_left (hc i).2 e
  simpa using hA'

theorem nonpositiveLift (hV : UnitSpace V) (hx : x ∈ V) (hx' : 0 ≤ x)
    (hq : Circuit (project V (support x)) q) :
    ∃ B, Circuit V B ∧ hide (support x) B = q ∧ ∀ i ∈ support x, B i ≤ 0 := by
  obtain ⟨A, hA, he, hp⟩ := nonnegativeLift hV hx hx' hq.neg
  exact ⟨-A, hA.neg, by simp [he], fun i hi ↦ neg_nonpos.mpr (hp i hi)⟩

/-- Lemma 2.1(d). Both signs are available for each circuit, including
mixed-sign circuits in the coordinate projection. -/
theorem signedLifts {κ : Type} [Fintype κ] {T : Matrix κ ι ℤ}
    (hT : T.IsTotallyUnimodular) (hx : x ∈ null T) (hx' : 0 ≤ x)
    (hq : Circuit (project (null T) (support x)) q) :
    (∃ A, Circuit (null T) A ∧ hide (support x) A = q ∧ ∀ i ∈ support x, 0 ≤ A i) ∧
    (∃ B, Circuit (null T) B ∧ hide (support x) B = q ∧ ∀ i ∈ support x, B i ≤ 0) :=
  ⟨nonnegativeLift (.of_null hT) hx hx' hq, nonpositiveLift (.of_null hT) hx hx' hq⟩

/-- A visible integral vector has an integral lift. Rounding does not
change any visible coordinate. -/
theorem latticeLift (hV : UnitSpace V) (hq : realVec q ∈ project V S) :
    ∃ A : ι → ℤ, realVec A ∈ V ∧ hide S A = q := by
  obtain ⟨v, hv, he⟩ := mem_project.mp hq
  obtain ⟨A, hA, hh, _⟩ := hV.round hv 0
  refine ⟨A, hA, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have hqi : q i = 0 := by simpa using project_zero hq hi
    rw [hide_of_mem _ hi, hqi]
  · have vi : v i = q i := by simpa [hi] using congrFun he i
    rw [hide_of_notMem _ hi]
    exact le_antisymm (by simpa [vi] using (hh i).2) (by simpa [vi] using (hh i).1)

end GroupOptimization.TrimodularIP.Representatives
