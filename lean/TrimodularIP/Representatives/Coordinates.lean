import TrimodularIP.Representatives.Projection

/-!
# Coordinate bases of a TU space

A separating set of positions contains a coordinate basis. The inverse
columns of a coordinate basis are signed primitive circuits. These facts
are also used for the two-coordinate restriction in Lemma 4.4.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {B S : Set ι} {a i j : ι}
  {q r : ι → ℤ}

/-- The coordinate projection onto B is injective on V. -/
def Separates (V : Submodule ℝ (ι → ℝ)) (B : Set ι) : Prop :=
  ∀ z ∈ V, (∀ i ∈ B, z i = 0) → z = 0

theorem Separates.ext (hs : Separates V B) {x y : ι → ℝ} (hx : x ∈ V)
    (hy : y ∈ V) (he : ∀ i ∈ B, x i = y i) : x = y :=
  sub_eq_zero.mp (hs _ (V.sub_mem hx hy) (fun i hi ↦ sub_eq_zero.mpr (he i hi)))

theorem Separates.mono (h : Separates V B) (hs : B ⊆ S) : Separates V S :=
  fun z hz he ↦ h z hz fun i hi ↦ he i (hs hi)

theorem separates_all (V : Submodule ℝ (ι → ℝ)) : Separates V Set.univ :=
  fun _ _ he ↦ funext fun i ↦ he i (Set.mem_univ i)

/-- On an elementary support, any single nonzero coordinate determines
all the others. -/
theorem elementary_zero {x z : ι → ℝ} (hx : Elementary V x) (hz : z ∈ V)
    (hs : support z ⊆ support x) (hi : x i ≠ 0) (hi' : z i = 0) : z = 0 := by
  by_contra hn
  have hh := hx.minimal z hz hn hs
  exact (show i ∈ support z from hh.symm ▸ (show i ∈ support x from hi)) hi'

variable [Fintype ι]

theorem circuit_restrict (hq : Circuit V q) (hs : support q ⊆ S) :
    Circuit (inside V S) q := by
  refine ⟨⟨hq.elementary.ne, mem_inside.mpr ⟨hq.elementary.mem, by simpa using hs⟩,
    fun y hy hn hs' ↦ ?_⟩, hq.primitive⟩
  exact hq.elementary.minimal _ (mem_inside.mp hy).1 hn hs'

/-- A vector normalized at a, whose zero coordinates together with a
separate V, is already a primitive circuit. -/
theorem circuitOfZeroRows (hq : realVec q ∈ V) (ha : q a = 1)
    (hu : ∀ z ∈ V, z a = 0 → (∀ i, q i = 0 → z i = 0) → z = 0) : Circuit V q := by
  have ha' : realVec q a = 1 := by simp [ha]
  refine ⟨⟨?_, hq, ?_⟩, ?_⟩
  · intro h
    exact one_ne_zero (ha'.symm.trans (congrFun h a))
  · intro y hy hn hs
    have hz : y - y a • realVec q = 0 := by
      apply hu _ (V.sub_mem hy (V.smul_mem _ hq))
      · simp [ha]
      · intro i hi
        have he : y i = 0 := by
          by_contra h
          exact hs h (by simp [hi])
        simp [hi, he]
    have hya : y a ≠ 0 := fun h ↦ hn (by simpa [h] using sub_eq_zero.mp hz)
    refine Set.Subset.antisymm hs (fun i hi ↦ ?_)
    have he := congrFun (sub_eq_zero.mp hz) i
    exact show y i ≠ 0 from he.symm ▸ (show (y a • realVec q) i ≠ 0 from mul_ne_zero hya hi)
  · have hdiv := gcd_dvd (s := univ) (f := fun i ↦ (q i).natAbs) (mem_univ a)
    exact Nat.eq_one_of_dvd_one (by simpa [ha] using hdiv)

/-- A coordinate basis, recorded by its injectivity and inverse columns. -/
structure CoordBasis (V : Submodule ℝ (ι → ℝ)) (B : Set ι) : Prop where
  sep : Separates V B
  col : ∀ j ∈ B, ∃ q, Circuit V q ∧ q j = 1 ∧ ∀ i ∈ B, i ≠ j → q i = 0

theorem chooseBasis (hV : UnitSpace V) (hs : Separates V S) :
    ∃ B ⊆ S, CoordBasis V B := by
  let P (n : ℕ) := ∃ B ⊆ S, Separates V B ∧ B.ncard = n
  have ne : ∃ n, P n := ⟨_, S, Set.Subset.rfl, hs, rfl⟩
  obtain ⟨B, hsub, hb, hn⟩ := Nat.find_spec ne
  refine ⟨B, hsub, hb, fun j hj ↦ ?_⟩
  have hdel : ¬ Separates V (B \ {j}) := by
    intro h
    have hlt : B \ {j} ⊂ B := ⟨Set.sdiff_subset, fun he ↦ (he hj).2 rfl⟩
    have lo := Nat.find_min' ne (show P (B \ {j}).ncard from
      ⟨_, Set.sdiff_subset.trans hsub, h, rfl⟩)
    exact (Set.ncard_lt_ncard hlt).not_ge (hn ▸ lo)
  unfold Separates at hdel
  push Not at hdel
  obtain ⟨z, hz, hrow, hnz⟩ := hdel
  have hjz : z j ≠ 0 := by
    intro hz'
    apply hnz
    apply hb z hz
    intro i hi
    by_cases hij : i = j
    · rwa [hij]
    exact hrow i ⟨hi, hij⟩
  obtain ⟨q, hq, hc, hqj⟩ := conformalAt hV.stable hz hjz
  have he (i : ι) (hi : i ∈ B) (hij : i ≠ j) : q i = 0 := by
    simpa using (hc i).1 (hrow i ⟨hi, hij⟩)
  have bound := abs_le.mp (hV.unit _ hq j)
  rcases (show q j = 1 ∨ q j = -1 by omega) with e | e
  · exact ⟨q, hq, e, he⟩
  · exact ⟨-q, hq.neg, by simp [e], fun i hi hij ↦ by simp [he i hi hij]⟩

/-- Complete the zero rows of a given circuit to a coordinate basis
containing its chosen nonzero position a. -/
theorem adaptedBasis (hV : UnitSpace V) (hq : Circuit V q) (ha : q a ≠ 0) :
    ∃ B, a ∉ B ∧ (∀ i ∈ B, q i = 0) ∧ CoordBasis V (insert a B) := by
  let S := insert a {i | q i = 0}
  have hs : Separates V S := by
    intro z hz he
    apply elementary_zero hq.elementary hz _ (show realVec q a ≠ 0 by simpa) (he _ (Set.mem_insert _ _))
    intro i hi hi'
    have hqi : q i = 0 := by simpa using hi'
    exact hi (he i (.inr hqi))
  obtain ⟨B, hb, hc⟩ := chooseBasis hV hs
  have hab : a ∈ B := by
    by_contra han
    apply hq.elementary.ne
    apply hc.sep _ hq.elementary.mem
    intro i hi
    have hi' : i ≠ a := fun h ↦ han (h ▸ hi)
    have hz : q i = 0 := (hb hi).resolve_left hi'
    simp [hz]
  refine ⟨B \ {a}, fun h ↦ h.2 rfl, fun i hi ↦ (hb hi.1).resolve_left hi.2, ?_⟩
  have hEq : insert a (B \ {a}) = B := by
    ext i
    by_cases h : i = a
    · subst i
      simp [hab]
    · simp [h]
  rwa [hEq]

/-- Inverse columns are uniquely determined, so a prescribed circuit
normalized to 1 is itself a column in an adapted coordinate basis. -/
theorem CoordBasis.column_unique (hB : CoordBasis V B)
    (hq : realVec q ∈ V) (hjq : q j = 1) (hzero : ∀ i ∈ B, i ≠ j → q i = 0) :
    Circuit V q := by
  apply circuitOfZeroRows hq hjq
  intro z hz he hs
  apply hB.sep z hz
  intro i hi
  by_cases e : i = j
  · rwa [e]
  exact hs i (hzero i hi e)

/-- Inverse columns are unaffected by rescaling their own pivot.
This predicate is convenient when signs are prescribed elsewhere. -/
structure Column (V : Submodule ℝ (ι → ℝ)) (B : Set ι) (j : ι) (g : ι → ℤ) : Prop where
  circ : Circuit V g
  nz : g j ≠ 0
  off : ∀ i ∈ B, i ≠ j → g i = 0

theorem Column.neg (hg : Column V B j r) : Column V B j (-r) :=
  ⟨hg.circ.neg, by simpa using hg.nz, fun i hi hij ↦ by simp [hg.off i hi hij]⟩

theorem Column.mem (hg : Column V B j r) : realVec r ∈ V := hg.circ.elementary.mem

/-- Pivot two inverse columns on a common row of equal sign. -/
theorem exchangeColumn (hs : Separates V B)
    (hq : Column V B a q) (hr : Column V B j r) (ha : q a = 1)
    (ha' : r a = 0) (hx : r i = q i) (hi : q i ≠ 0) :
    Circuit V (q - r) := by
  have hm : realVec (q - r) ∈ V := by
    rw [show realVec (q - r) = realVec q - realVec r by ext; simp]
    exact V.sub_mem hq.mem hr.mem
  refine circuitOfZeroRows hm (a := a) (by simp [ha, ha']) ?_
  intro z hz hza he
  let t := z j / (r j : ℝ)
  have hn : (r j : ℝ) ≠ 0 := by exact_mod_cast hr.nz
  have eq : z = t • realVec r := by
    apply hs.ext hz (V.smul_mem _ hr.mem)
    intro k hk
    by_cases hkj : k = j
    · subst k
      exact (div_mul_cancel₀ _ hn).symm
    by_cases hka : k = a
    · subst k
      simp [hza, ha']
    rw [he k (by simp [hq.off k hk hka, hr.off k hk hkj])]
    simp [hr.off k hk hkj]
  have ht : t = 0 := by
    have hzi := he i (by simp [hx])
    rw [eq, Pi.smul_apply, smul_eq_mul, realVec_apply, hx] at hzi
    exact (mul_eq_zero.mp hzi).resolve_right (by exact_mod_cast hi)
  rw [eq, ht, zero_smul]

end GroupOptimization.TrimodularIP.Representatives
