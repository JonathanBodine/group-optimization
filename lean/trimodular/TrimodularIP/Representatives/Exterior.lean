import TrimodularIP.Representatives.Descent
import TrimodularIP.Representatives.Split

/-!
# Exterior descent (Lemma 4.2)

We package the two projections uniformly. If the representing row agrees
with the price on the hidden support, the gain bound passes to the visible
row, by the two signs of a circuit lift. A positive lift costs at most six
more than its projection. Applying this first to a and then to −a yields
the respective cover thresholds 24 and 18.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {x y z a b : ι → ℝ} {p : ℕ} {h k q : ι → ℤ} {B : ℝ}

def BoundedGain (V : Submodule ℝ (ι → ℝ)) (a : ι → ℝ) : Prop :=
  ∀ q, Circuit V q → |a ⬝ᵥ realVec q| ≤ 3

private theorem lostPrice (ha : ∀ i ∈ support x, a i = b i)
    {A : ι → ℤ} (he : hide (support x) A = q) :
    b ⬝ᵥ realVec A - b ⬝ᵥ realVec q = a ⬝ᵥ realVec A - a ⬝ᵥ realVec q := by
  rw [← dotProduct_sub, ← dotProduct_sub, ← he]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ support x
  · rw [ha i hi]
  · rw [← hide_realVec, Pi.sub_apply, hide_of_notMem _ hi, sub_self, mul_zero, mul_zero]

private theorem nonnegativeLoss (hb : 0 ≤ b)
    {A : ι → ℤ} (he : hide (support x) A = q) (hn : ∀ i ∈ support x, 0 ≤ A i) :
    b ⬝ᵥ realVec q ≤ b ⬝ᵥ realVec A := by
  apply dotProduct_le_dotProduct_of_nonneg_left _ hb
  rw [← he, ← hide_realVec]
  intro i
  by_cases hi : i ∈ support x
  · simpa [hi] using hn i hi
  · exact (hide_of_notMem _ hi).le

/-- Apply the two signed lifts to bracket the projected evaluation. -/
theorem BoundedGain.project (hgain : BoundedGain V a) (hV : UnitSpace V)
    (hx : x ∈ V) (hx' : 0 ≤ x) (hb : 0 ≤ b) (ha : ∀ i ∈ support x, a i = b i) :
    BoundedGain (project V (support x)) a := by
  intro q hq
  obtain ⟨A, hA, heA, hp⟩ := nonnegativeLift hV hx hx' hq
  obtain ⟨C, hC, heC, hn⟩ := nonpositiveLift hV hx hx' hq
  have hl : b ⬝ᵥ realVec C ≤ b ⬝ᵥ realVec q := by
    apply dotProduct_le_dotProduct_of_nonneg_left _ hb
    rw [← heC, ← hide_realVec]
    intro i
    by_cases hi : i ∈ support x
    · simpa [hi] using hn i hi
    · exact (hide_of_notMem _ hi).ge
  have lo := (abs_le.mp (hgain C hC)).1
  have up := (abs_le.mp (hgain A hA)).2
  have hu := nonnegativeLoss hb heA hp
  rw [abs_le]
  constructor
  · linarith [lostPrice ha heC]
  · linarith [lostPrice ha heA]

/-- One positive support consumes at most six units of cover price. -/
theorem descendPriced (hV : UnitSpace V) (hp : 0 < p)
    (hx : x ∈ V) (hx' : 0 ≤ x) (hb : 0 ≤ b) (ha : ∀ i ∈ support x, a i = b i)
    (hg : BoundedGain V a) (hB : 3 < B) (hc : Covers V p h b B) :
    ∃ k : ι → ℤ, (∀ i ∈ support x, k i = 0) ∧ Descends V (support x) p h k ∧
      Covers (project V (support x)) p k b (B - 6) := by
  have hn (q : ι → ℤ) (hq : Circuit V q) (hpos : 0 ≤ q) (hs : support q ⊆ support x) :
      (p : ℤ) ∣ h ⬝ᵥ q := by
    by_contra he
    have low := hc q hq hpos he
    have high := (abs_le.mp (hg q hq)).2
    have eq : a ⬝ᵥ realVec q = b ⬝ᵥ realVec q := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : q i = 0
      · simp [hi]
      · rw [ha i (hs hi)]
    linarith
  obtain ⟨k, hk, hd⟩ := descendPositive hV hp hx hx' hn
  refine ⟨k, hk, hd, fun q hq hpos hcharge ↦ ?_⟩
  obtain ⟨A, hA, heA, hs⟩ := nonnegativeLift hV hx hx' hq
  have hnA : 0 ≤ A := by
    intro i
    by_cases hi : i ∈ support x
    · exact hs i hi
    · have eq : A i = q i := by simpa [hi] using congrFun heA i
      exact (hpos i).trans_eq eq.symm
  have hch : ¬(p : ℤ) ∣ h ⬝ᵥ A := by
    intro hne
    apply hcharge
    rw [← heA]
    exact (hd A hA.elementary.mem).dvd_iff.mpr hne
  have hl := hc A hA hnA hch
  have hg₁ := (abs_le.mp (hg A hA)).2
  have hg₂ := (abs_le.mp (hg.project hV hx hx' hb ha q hq)).1
  linarith [lostPrice ha heA]

omit [Fintype ι] in
private theorem union_hide (y z : ι → ℝ) :
    support y ∪ support (hide (support y) z) = support y ∪ support z := by
  ext i
  by_cases hi : i ∈ support y
  · exact iff_of_true (.inl hi) (.inl hi)
  · simp only [Set.mem_union, hi, false_or, mem_support, hide_of_notMem _ hi]

/-- Lemma 4.2. The new row induces the descended character on the
exterior lattice. Its representative is supported entirely on the exterior
and the exterior cover threshold is 18. The cover is evaluated on padded
vectors, which is exactly the restriction of b to the exterior. -/
theorem exteriorDescent (hV : UnitSpace V) (hp : 0 < p)
    (hg : ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3)
    (hs : SignedSplit V (realVec h) x y z a b)
    (hc : Covers V p h b 30) :
    let S := support y ∪ support z
    (∀ v : ι → ℤ, realVec v ∈ V → support v ⊆ S → (p : ℤ) ∣ h ⬝ᵥ v) ∧
    ∃ k : ι → ℤ, (∀ i ∈ S, k i = 0) ∧ Descends V S p h k ∧
      Covers (project V S) p k b 18 := by
  have ga : BoundedGain V a := by
    intro q hq
    rw [hs.represents _ hq.elementary.mem, realVec_dot]
    exact_mod_cast hg q hq
  have hy : ∀ i ∈ support y, a i = b i := hs.pos
  obtain ⟨k, _, hd, cover⟩ :=
    descendPriced hV hp hs.y_mem hs.y_nonneg hs.b_nonneg hy ga (by norm_num) hc
  let U := support y
  let z' := hide U z
  have hneg : ∀ i ∈ support z', (-a) i = b i := by
    intro i hi
    have hi' : z i ≠ 0 := by
      intro hz
      exact hi (by simp [z', hide, hz])
    simp [hs.neg _ hi']
  have ga' : BoundedGain (project V U) (-a) := by
    intro q hq
    rw [neg_dotProduct, abs_neg]
    exact ga.project hV hs.y_mem hs.y_nonneg hs.b_nonneg hy q hq
  obtain ⟨r, _, hd', cover'⟩ :=
    descendPriced (unit_project hV U) hp (hide_mem U hs.z_mem) (hide_nonneg U hs.z_nonneg)
      hs.b_nonneg hneg ga' (by norm_num) cover
  have he := hd.trans hd'
  change Descends V (support y ∪ support (hide (support y) z)) p h r at he
  rw [union_hide] at he
  rw [project_project, show U ∪ support (hide U z) = support y ∪ support z from union_hide y z,
    show (30 : ℝ) - 6 - 6 = 18 by norm_num] at cover'
  let S := support y ∪ support z
  refine ⟨fun v hv hsub ↦ he.vanish hv hsub, hide S r, fun i hi ↦ hide_of_mem _ hi, ?_, ?_⟩
  · intro v hv
    have eq : hide S r ⬝ᵥ hide S v = r ⬝ᵥ hide S v := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [eq]
    exact he v hv
  · intro q hq hpos hn
    apply cover' q hq hpos
    have eq : hide S r ⬝ᵥ q = r ⬝ᵥ q := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · have hz : q i = 0 := by simpa using project_zero hq.elementary.mem hi
        simp [hz]
      · rw [hide_of_notMem _ hi]
    rwa [← eq]

/-- Lemma 4.2 with the TU equation matrix and the paper's two primes.
Neither the outside budget nor the sizes of x,y,z enter the conclusion. -/
theorem descendingToExteriorProjection {κ : Type} [Fintype κ] {T : Matrix κ ι ℤ}
    (hT : T.IsTotallyUnimodular) (hp : p = 2 ∨ p = 3)
    (hg : ∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3)
    (hs : SignedSplit (null T) (realVec h) x y z a b)
    (hc : Covers (null T) p h b 30) :
    let S := support y ∪ support z
    (∀ v : ι → ℤ, realVec v ∈ null T → support v ⊆ S → (p : ℤ) ∣ h ⬝ᵥ v) ∧
    ∃ k : ι → ℤ, (∀ i ∈ S, k i = 0) ∧ Descends (null T) S p h k ∧
      Covers (project (null T) S) p k b 18 :=
  exteriorDescent (.of_null hT) (by omega) hg hs hc

end GroupOptimization.TrimodularIP.Representatives
