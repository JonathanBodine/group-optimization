import GroupOptimization.GroupConstrainedIP.Lemmas.LinearProgrammingAndFiniteIntervals
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictDistance

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM LP Circuits
open scoped Classical
variable {p n Δ : ℕ}

/-- Supply Lemma E.3(ii) with one integral lift per circuit line. Only the
images of lifts need be bounded, since the columns may be dependent. -/
theorem circuitImages (R : Mat ℤ p n) (b : Fin p → ℕ)
    (lift : ∀ f, Circuit (columns R) f → ∃ (v : Vec ℤ n) (t : ℝ), 0 < t ∧
      intVec ℝ (R *ᵥ v) = t • intVec ℝ f ∧ ∀ i, |intVec ℝ (R *ᵥ v) i| ≤ (b i : ℝ)) :
    ∃ V, Images R V ∧ ∀ i, V.sup (fun v ↦ ((R *ᵥ v) i).natAbs) ≤ b i := by
  let m := fun i ↦ (b i : ℤ)
  let S := {v | R *ᵥ v ≠ 0 ∧ R *ᵥ v ∈ Set.Icc (-m) m}
  let line := fun z : Vec ℤ p ↦ Submodule.span ℝ ({intVec ℝ z} : Set (Vec ℝ p))
  let L := fun v ↦ line (R *ᵥ v)
  have cover : Set.SurjOn L S (line '' {f | Circuit (columns R) f}) := by
    rintro _ ⟨f, hg, rfl⟩
    obtain ⟨v, t, ht, he, hb⟩ := lift f hg
    have hn : R *ᵥ v ≠ 0 := by
      intro hz
      have ne := smul_ne_zero ht.ne' (standardCircuit hg).elementary.ne
      exact ne (he.symm.trans (MinorBounds.realVec_eq_zero.mpr hz))
    have le (i) : |(R *ᵥ v) i| ≤ m i := by
      have h : |((R *ᵥ v) i : ℝ)| ≤ (b i : ℝ) := hb i
      unfold m
      exact_mod_cast h
    refine ⟨v, ⟨hn, fun i ↦ (abs_le.mp (le i)).1, fun i ↦ (abs_le.mp (le i)).2⟩, ?_⟩
    change Submodule.span ℝ ({intVec ℝ (R *ᵥ v)} : Set (Vec ℝ p)) = _
    rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht.ne')]
  obtain ⟨U, hu, hi, eq⟩ := cover.exists_subset_injOn_image_eq
  have fin : U.Finite := by
    apply Set.Finite.of_finite_image _ hi
    exact ((Set.finite_Icc (-m) m).image line).subset
      (by rintro _ ⟨v, hv, rfl⟩; exact ⟨_, (hu hv).2, rfl⟩)
  refine ⟨fin.toFinset, ?_, ?_⟩
  · rw [Images, Set.Finite.coe_toFinset]
    exact ⟨hi, fun v hv ↦ (hu (fin.mem_toFinset.mp hv)).1, eq⟩
  intro i
  apply Finset.sup_le
  intro v hv
  have bounds := (hu (fin.mem_toFinset.mp hv)).2
  have le : |(R *ᵥ v) i| ≤ m i :=
    abs_le.mpr ⟨bounds.1 _, bounds.2 _⟩
  rw [← Int.natCast_natAbs] at le
  exact Int.ofNat_le.mp le

open StrictIP
theorem close (I : Data) (hr : (overQ I.A).rank = I.n) (hA : RankMinors I.A Δ)
    {c : Vec ℚ I.n} {v : Vec ℚ I.n} (hv : region I.A I.b (toReal v))
    (hmin : ∀ z, region I.A I.b z → toReal c ⬝ᵥ toReal v ≤ toReal c ⬝ᵥ z)
    (hne : ∃ x, I.problem.Feasible x) :
    ∃ x, I.problem.Feasible x ∧ (∀ y, I.problem.Feasible y → evaluate c x ≤ evaluate c y) ∧
      ∀ i, |(overQ I.A *ᵥ (intVec ℚ x - v)) i| ≤ (((I.n + I.L.m - 1) * Δ : ℕ) : ℚ) := by
  have box (y) : region I.A I.b y ↔
      RealIntervals (fun _ ↦ none) (some ∘ I.b) (realMat I.A *ᵥ y) := by
    simp [RealIntervals,region,Pi.le_def,intVec]
  obtain ⟨V,hV,hb⟩ := circuitImages I.A (fun _ ↦ Δ) (by
    intro f hf
    obtain ⟨d,a,ha,he,h⟩ := boundedLift hr hA f hf
    have eq : intVec ℝ (I.A *ᵥ d) = (realMat I.A).mulVecLin (intVec ℝ d) :=
      MinorBounds.realVec_mulVec I.A d
    exact ⟨d,a,ha,eq.trans he,by rw [eq]; exact h⟩)
  obtain ⟨x,hx⟩ := hne
  have prox := (proximityInTwoCoordinateSystems I.L.G _ c I.L.γ I.L.r _ _ hv hmin
    ⟨x,(agrees I x).mp hx⟩).2
  obtain ⟨z,⟨hz,hopt⟩,h⟩ := prox _ I.A _ _ V box hV
  refine ⟨z,(agrees I z).mpr hz,fun y hy ↦ hopt y ((agrees I y).mp hy),fun i ↦ ?_⟩
  have hm : Fintype.card I.L.G = I.L.m := (Fintype.card_congr I.L.e.symm).trans (Fintype.card_fin _)
  have hi := (h i).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (hb i)))
  have e : intVec ℝ z - toReal v = toReal (intVec ℚ z - v) := by ext;simp [toReal,intVec,ratVec]
  rw [hr,hm,e,cast_mul] at hi
  change |((overQ I.A *ᵥ (intVec ℚ z - v)) i : ℝ)| ≤ _ at hi
  exact_mod_cast hi

end GroupOptimization.GroupConstrainedIP.Certificates
