import GeneralDeltaChallenges.Paper6Exchange
import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements

/-! # A circuit lift using minors of only one block

An elementary image has support in the block of any of its nonzero
coordinates. The cofactor construction from Paper II applied in that
block gives integral moves with the *block* determinant bound. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Polyhedra IP GroupConstrainedIP GroupConstrainedIP.MinorBounds
open Matrix Finset Circuits Function

variable {m n Δ : ℕ} {A : Mat ℤ m n}

namespace DiagonalBlock

variable (B : DiagonalBlock A Δ)

abbrev matrix := A.submatrix B.R B.C

theorem restrict (v : Vec ℝ n) (i : Fin B.r) :
    (realMat A *ᵥ v) (B.R i) = (realMat B.matrix *ᵥ (v ∘ B.C)) i := by
  simp only [mulVec, dotProduct]
  rw [← sum_subset (subset_univ (univ.image B.C)) (fun j _ hj ↦
    show realMat A (B.R i) j * v j = 0 from by
      have out : j ∉ Set.range B.C := fun ⟨k,hk⟩ ↦ hj (mem_image.mpr ⟨k,mem_univ k,hk⟩)
      simp [realMat,B.right i j out])]
  exact sum_image B.C.injective.injOn

theorem inside {K : Type} [CommRing K] (v : Fin B.s → K) (i : Fin B.r) :
    (A.map (Int.castRingHom K) *ᵥ extend B.C v 0) (B.R i) =
      (B.matrix.map (Int.castRingHom K) *ᵥ v) i := by
  simp only [mulVec, dotProduct]
  rw [← sum_subset (subset_univ (univ.image B.C)) (fun j _ hj ↦
    show A.map (Int.castRingHom K) (B.R i) j * extend B.C v 0 j = 0 from by
      have out : j ∉ Set.range B.C := fun ⟨k,hk⟩ ↦ hj (mem_image.mpr ⟨k,mem_univ k,hk⟩)
      rw [extend_apply' _ _ _ out, Pi.zero_apply, mul_zero]), sum_image B.C.injective.injOn]
  apply sum_congr rfl
  intro j _
  rw [B.C.injective.extend_apply]
  rfl

theorem outside {K : Type} [CommRing K] (v : Fin B.s → K) (i : Fin m)
    (hi : i ∉ Set.range B.R) :
    (A.map (Int.castRingHom K) *ᵥ extend B.C v 0) i = 0 := by
  simp only [mulVec, dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ Set.range B.C
  · obtain ⟨k,rfl⟩ := hj
    simp [B.below i k hi]
  rw [extend_apply' _ _ _ hj, Pi.zero_apply, mul_zero]

private theorem inBlock {x : Vec ℝ m} (hx : Elementary (columns A) x)
    {y : Vec ℝ B.r} (hy : y ∈ columns B.matrix) (hne : y ≠ 0)
    (hs : support y ⊆ support (x ∘ B.R)) :
    support y = support (x ∘ B.R) ∧ ∀ i, i ∉ Set.range B.R → x i = 0 := by
  obtain ⟨v,hv⟩ := hy
  let a := realMat A *ᵥ extend B.C v 0
  have atR (i) : a (B.R i) = y i := (B.inside v i).trans (congrFun hv i)
  have off (i) (hi : i ∉ Set.range B.R) : a i = 0 := B.outside v i hi
  have ha : a ≠ 0 := fun h ↦ hne (funext fun i ↦ (atR i).symm.trans (congrFun h _))
  have ss : support a ⊆ support x := by
    intro i hi
    by_cases h : i ∈ Set.range B.R
    · obtain ⟨k,rfl⟩ := h
      exact @hs k (fun hz ↦ hi ((atR k).trans hz))
    exact False.elim (hi (off i h))
  have eq := hx.minimal a ⟨extend B.C v 0,rfl⟩ ha ss
  refine ⟨Set.Subset.antisymm hs ?_, fun i hi ↦ ?_⟩
  · intro j hj hz
    have h : B.R j ∈ support a := eq.symm ▸ (show B.R j ∈ support x from hj)
    exact h ((atR j).trans hz)
  by_contra hn
  have h : i ∈ support a := eq.symm ▸ (show i ∈ support x from hn)
  exact h (off i hi)

theorem elementary {x : Vec ℝ m} (hx : Elementary (columns A) x)
    (i : Fin B.r) (hi : x (B.R i) ≠ 0) :
    Elementary (columns B.matrix) (x ∘ B.R) ∧ ∀ j, j ∉ Set.range B.R → x j = 0 := by
  have hne : x ∘ B.R ≠ 0 := fun h ↦ hi (congrFun h i)
  have hm : x ∘ B.R ∈ columns B.matrix := by
    obtain ⟨v,hv⟩ := hx.mem
    exact ⟨v ∘ B.C,funext fun j ↦ (B.restrict v j).symm.trans (congrFun hv _)⟩
  exact ⟨⟨hne,hm,fun _ hy hn hs ↦ (B.inBlock hx hy hn hs).1⟩,
    (B.inBlock hx hm hne (Set.Subset.refl _)).2⟩

end DiagonalBlock

theorem BlockBound.lift (h : BlockBound A Δ) {x : Vec ℝ m}
    (hx : Elementary (columns A) x) :
    ∃ (d : Vec ℤ n) (a : ℝ), 0 < a ∧ realVec (A *ᵥ d) = a • x ∧
      ∀ j, ((A *ᵥ d) j).natAbs ≤ Δ := by
  obtain ⟨i,hi⟩ := exists_coord hx.ne
  obtain ⟨B,k,rfl⟩ := h.cover i
  obtain ⟨hel,hout⟩ := B.elementary hx k hi
  obtain ⟨f,j,hf,hj,hz⟩ := adapted B.full hel hi
  have hj' : (x ∘ B.R) (f j) ≠ 0 := hj.symm ▸ hi
  let a := (orderedDet B.matrix f : ℝ) / (x ∘ B.R) (f j)
  have hn : a ≠ 0 := div_ne_zero (by exact_mod_cast hf) hj'
  let v := cofactor B.matrix f j
  let d := extend B.C v 0
  have hin (b) : (A *ᵥ d) (B.R b) = (B.matrix *ᵥ v) b := by
    simpa using B.inside v b
  have off (b) (hb : b ∉ Set.range B.R) : (A *ᵥ d) b = 0 := by
    simpa using B.outside v b hb
  have he : realVec (A *ᵥ d) = a • x := by
    funext b
    by_cases hb : b ∈ Set.range B.R
    · obtain ⟨b,rfl⟩ := hb
      rw [realVec_apply,hin]
      exact congrFun (cofactor_multiple hf hel.mem hj' hz) b
    rw [realVec_apply,off b hb,Pi.smul_apply,hout b hb,smul_zero,Int.cast_zero]
  have hc (b) : ((A *ᵥ d) b).natAbs ≤ Δ := by
    by_cases hb : b ∈ Set.range B.R
    · obtain ⟨b,rfl⟩ := hb
      rw [hin,show v = cofactor B.matrix f j from rfl,cofactor_image]
      exact B.minors _
    simp [off b hb]
  rcases hn.lt_or_gt with ha | ha
  · exact ⟨-d,-a,neg_pos.mpr ha,by rw [mulVec_neg,neg_smul,← he]; ext; simp,
      fun b ↦ by simpa [mulVec_neg] using hc b⟩
  exact ⟨d,a,ha,he,hc⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
