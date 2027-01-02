import GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowDiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Stability of a bounded stack under signs and repeated columns -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N n h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ}

/-- The stacked pivot already witnesses row independence of the top block. -/
theorem BoundedStack.of_pivot (ht : T.IsTotallyUnimodular)
    (hp : ∃ I, ((fromRows T W).submatrix id I).det ≠ 0)
    (hb : ∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d) :
    BoundedStack T W d := by
  refine ⟨ht, ?_, hp, hb⟩
  obtain ⟨I, hi⟩ := hp
  have hl : LinearIndependent ℚ (overQ (fromRows T W)).row := by
    apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ (fromRows T W))ᵀ).mpr
    refine ⟨I, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change (((fromRows T W).submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hi
  exact hl.comp Sum.inl Sum.inl_injective

/-- Column repetitions may introduce zero minors. Surjectivity lets us
choose a representative for every original pivot column. -/
theorem BoundedStack.copies (b : BoundedStack T W d) {π : Fin n → Fin N}
    (hs : Function.Surjective π) :
    BoundedStack (T.submatrix id π) (W.submatrix id π) d := by
  apply BoundedStack.of_pivot (b.tu.submatrix id π)
  · obtain ⟨σ, hσ⟩ := hs.hasRightInverse
    obtain ⟨I, hi⟩ := b.pivot
    refine ⟨σ ∘ I, ?_⟩
    have he : (fromRows (T.submatrix id π) (W.submatrix id π)).submatrix id (σ ∘ I) =
        (fromRows T W).submatrix id I := by
      ext (i | i) j <;> simp [hσ _]
    rwa [he]
  · intro I
    have he : (fromRows (T.submatrix id π) (W.submatrix id π)).submatrix id I =
        (fromRows T W).submatrix id (π ∘ I) := by
      ext (i | i) j <;> rfl
    rw [he]
    exact b.bound _

namespace SignedCopies

variable {ι κ : Type} {s : Fin N → ℤ}

def orient (A : Matrix ι (Fin N) ℤ) (s : Fin N → ℤ) : Matrix ι (Fin N) ℤ :=
  Matrix.of fun i j ↦ A i j * s j

theorem orient_minor (A : Matrix ι (Fin N) ℤ) (hs : ∀ i, |s i| = 1)
    [Fintype κ] [DecidableEq κ] (I : κ → ι) (J : κ → Fin N) :
    |((orient A s).submatrix I J).det| = |(A.submatrix I J).det| := by
  have he : (orient A s).submatrix I J = A.submatrix I J * diagonal (s ∘ J) := by
    ext i j
    rw [mul_diagonal]
    rfl
  rw [he, det_mul, det_diagonal, abs_mul, Finset.abs_prod]
  simp [hs]

theorem orient_tu (ht : T.IsTotallyUnimodular) (hs : ∀ i, |s i| = 1) :
    (orient T s).IsTotallyUnimodular := by
  intro m I J hi hj
  rw [Polyhedra.sign_iff_abs_le, orient_minor T hs]
  exact (Polyhedra.sign_iff_abs_le _).mp (ht m I J hi hj)

theorem orient_mul (A : Matrix ι (Fin N) ℤ) (s y : Fin N → ℤ) :
    orient A s *ᵥ y = A *ᵥ (fun i ↦ s i * y i) := by
  ext i
  simp [orient, Matrix.mulVec, dotProduct, mul_assoc]

end SignedCopies

open SignedCopies

theorem BoundedStack.reorient (b : BoundedStack T W d) {s : Fin N → ℤ}
    (hs : ∀ i, |s i| = 1) : BoundedStack (orient T s) (orient W s) d := by
  have he : fromRows (orient T s) (orient W s) = orient (fromRows T W) s := by
    ext (i | i) j <;> rfl
  apply BoundedStack.of_pivot (orient_tu b.tu hs)
  · obtain ⟨I, hi⟩ := b.pivot
    exact ⟨I, by rw [he, ← abs_ne_zero, orient_minor _ hs]; exact abs_ne_zero.mpr hi⟩
  · intro I
    rw [he, ← Int.ofNat_le, Int.natCast_natAbs, orient_minor _ hs, ← Int.natCast_natAbs,
      Int.ofNat_le]
    exact b.bound _

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # From binary word cuts to conformal cuts of signed words

The two splitting formulations
use the same gain direction and the same cutoff. Only the word and
the columns are expanded.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix GroupOptimization.DeltaModularIP.Shared.Lattice

namespace SignedCopies

variable {N h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ}

/-- Each positive coordinate is represented by that many active copies.
A zero coordinate keeps one inactive copy. Thus every label survives,
and an inactive copy is still zero after taking a subword. -/
theorem nonnegative_cut (cut : BinarySplitting a d B)
    (hr : r ≤ a) (b : BoundedStack T W d)
    (w : Fin N → ℕ) (p q : Fin r → ℤ) (n : ℕ)
    (ht : T *ᵥ (fun i ↦ (w i : ℤ)) = 0)
    (hq : q ⬝ᵥ p = 1) (hw : W *ᵥ (fun i ↦ (w i : ℤ)) = (n : ℤ) • p) (hn : B < n) :
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧
      W *ᵥ v = (j : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ (w i : ℤ) := by
  let u := fun i ↦ (w i : ℤ)
  let z := Bits.expand w u
  have hz (i) : z i = 0 ∨ z i = 1 := by
    unfold z Bits.expand
    split <;> simp
  have he : Bits.collect w z = u := Bits.collect_expand fun _ ↦ ⟨by simp [u], le_rfl⟩
  have hh := b.copies (Bits.label_surjective w)
  obtain ⟨y, j, hj, hjn, hy, hyw, hsub⟩ := cut _ _ hr hh z p q n hz
    (by rw [Bits.mulVec, he]; exact ht) hq (by rw [Bits.mulVec, he]; exact hw) hn
  rw [Bits.mulVec] at hy hyw
  refine ⟨Bits.collect w y, j, hj, hjn, hy, hyw, Bits.count_bounds (Bits.allowed_iff.mpr ?_)⟩
  intro i
  have hi := Bits.expand_bounds (w := w) (x := u) (fun _ ↦ le_rfl) i
  exact ⟨(hsub i).1, (hsub i).2.trans hi.2⟩

/-- Use a unit even at a zero coordinate, so reorientation preserves rank. -/
def direction (z : ℤ) : ℤ := if z < 0 then -1 else 1

theorem unit (z : ℤ) : |direction z| = 1 := by
  unfold direction
  split <;> simp

theorem restore (z : ℤ) : direction z * (z.natAbs : ℤ) = z := by
  rw [direction, Int.natCast_natAbs]
  split
  · rw [abs_of_neg ‹_›, neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (by omega), one_mul]

theorem conform {z t : ℤ} (ht : 0 ≤ t ∧ t ≤ (z.natAbs : ℤ)) :
    min 0 z ≤ direction z * t ∧ direction z * t ≤ max 0 z := by
  rw [direction]
  split <;> simp only [neg_one_mul, one_mul] <;> omega

end SignedCopies

open SignedCopies

theorem signedCopies :
    ∀ {a d B : ℕ}, BinarySplitting a d B →
      ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d → ProperCuts T W B := by
  intro a d B cut N h r T W hr b u p q n ht hq hw hn
  let s := fun i ↦ direction (u i)
  let w := fun i ↦ (u i).natAbs
  have hs : ∀ i, |s i| = 1 := fun i ↦ SignedCopies.unit _
  have he : (fun i ↦ s i * (w i : ℤ)) = u := funext fun i ↦ restore (u i)
  obtain ⟨v, j, hj, hjn, hv, hvw, hvb⟩ := nonnegative_cut cut hr (b.reorient hs) w p q n
    (by rw [orient_mul, he, ht]) hq (by rw [orient_mul, he, hw]) hn
  rw [orient_mul] at hv hvw
  exact ⟨_, j, hj, hjn, hv, hvw, fun i ↦ conform (hvb i)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-!
# Gain rank under signs and restriction

The gain rank is the distance between the row space of the top block
and the row space of the stack. Changing signs preserves both dimensions,
and restricting to fewer columns projects both spaces by the same map.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Module Cap SignedCopies

variable {N h r : ℕ}

/-- Moving the column factors onto the input vector commutes with real extension. -/
theorem real_orient_mul (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) (x : Fin N → ℝ) :
    realMatrix (orient T s) *ᵥ x = realMatrix T *ᵥ (fun i ↦ (s i : ℝ) * x i) := by
  ext i
  simp [realMatrix, orient, Matrix.mulVec, dotProduct, mul_assoc]

private def signMap (s : Fin N → ℤ) (F : Finset (Fin N)) :
    (Fin F.card → ℚ) →ₗ[ℚ] (Fin F.card → ℚ) where
  toFun x j := x j * (s (F.orderEmbOfFin rfl j) : ℚ)
  map_add' x y := by funext j; simp [add_mul]
  map_smul' t x := by funext j; simp [mul_assoc]

private theorem sign_injective {s : Fin N → ℤ} (hs : ∀ i, |s i| = 1) (F : Finset (Fin N)) :
    Function.Injective (signMap s F) := by
  intro x y he
  funext i
  have nz : s (F.orderEmbOfFin rfl i) ≠ 0 := abs_ne_zero.mp ((hs _).trans_ne one_ne_zero)
  exact mul_right_cancel₀ (show (s (F.orderEmbOfFin rfl i) : ℚ) ≠ 0 by exact_mod_cast nz)
    (congrFun he i)

private theorem signed_space (A : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ)
    (F : Finset (Fin N)) :
    rowSpace (restrictCols F (orient A s)) = (rowSpace (restrictCols F A)).map (signMap s F) := by
  rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
  funext i j
  exact Int.cast_mul _ _

/-- A common sign change on columns preserves gain rank on every support. -/
theorem gainRank_orient (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    {s : Fin N → ℤ} (hs : ∀ i, |s i| = 1) (F : Finset (Fin N)) :
    gainRank (orient T s) (orient W s) F = gainRank T W F := by
  have dim (U : Submodule ℚ (Fin F.card → ℚ)) :
      finrank ℚ (U.map (signMap s F)) = finrank ℚ U :=
    (Submodule.equivMapOfInjective _ (sign_injective hs F) U).finrank_eq.symm
  rw [gainRank, signed_space, signed_space, ← Submodule.map_sup, dim, dim, gainRank]

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Coordinates of a weighted signed union

Since the sum of the parts is binary, no coordinate can occur in two
parts. On a selected coordinate the signed union records exactly the
sign of its unique part, even if the part's real weight is zero.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.LocalStep

open Matrix Finset SignedCopies

variable {N h m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

def active (s : Fin m → ℤ) := univ.filter (fun i ↦ s i ≠ 0)

def weighted (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :=
  ∑ i, (b i * (s i : ℝ)) • realGain (f i)

private theorem other_zero (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    {i k : Fin m} {j : Fin N} (hi : f i j ≠ 0) (hk : k ≠ i) : f k j = 0 := by
  have eq := congrFun part.total j
  rw [Finset.sum_apply, ← add_sum_erase _ _ (mem_univ i)] at eq
  have le := single_le_sum (f := fun t ↦ f t j)
    (fun t _ ↦ by have := part.binary t j; omega) (mem_erase.mpr ⟨hk,mem_univ k⟩)
  have := part.binary i j
  have := part.binary k j
  have := hz j
  omega

variable {s : Fin m → ℤ} {b : Fin m → ℝ} {ε : ℝ}

private theorem inside (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    {j : Fin N} (hj : j ∈ unionSupport f (active s)) :
    ∃ i, s i ≠ 0 ∧ SignedUnion f s j = s i ∧ weighted f s b j = b i * (s i : ℝ) := by
  obtain ⟨i,hi,hf⟩ := (mem_filter.mp hj).2
  have one := (part.binary i j).resolve_left hf
  refine ⟨i,(mem_filter.mp hi).2,?_,?_⟩
  · rw [SignedUnion,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ i)]
    · simp [one]
    exact fun k _ hk ↦ by simp [other_zero part hz hf hk]
  rw [weighted,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ i)]
  · simp [realGain,one]
  exact fun k _ hk ↦ by simp [realGain,other_zero part hz hf hk]

theorem supported (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    On (unionSupport f (active s)) (weighted f s b) := by
  intro j hj
  rw [weighted,Finset.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : s i = 0
  · simp [hi]
  have hf : f i j = 0 := by
    by_contra hn
    exact hj (mem_filter.mpr ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,hi⟩,hn⟩)
  simp [realGain,hf]

theorem coordinate (part : Partition T z f) (hz : ∀ j, z j = 0 ∨ z j = 1)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ ε)
    {j : Fin N} (hj : j ∈ unionSupport f (active s)) :
    |SignedUnion f s j| = 1 ∧ |weighted f s b j| ≤ ε ∧
      (direction (SignedUnion f s j) : ℝ) * |weighted f s b j| = weighted f s b j := by
  obtain ⟨i,hi,hu,hw⟩ := inside (b := b) part hz hj
  rw [hu,hw]
  have := hs i
  rcases (show s i = -1 ∨ s i = 1 by omega) with e | e <;>
    simp [e,direction,abs_of_nonneg (hb i).1,(hb i).2]

end GroupOptimization.DeltaModularIP.Shared.Gain.LocalStep

end

/-! # Alternative certificates for the TU splitting hypothesis

A proper cut only needs to be found on a binary word. The quantitative
bound is preserved when passing from words to arbitrary signed vectors.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

theorem wordReduction :
    open Matrix in
    ∀ a d, TUSplitting a d ↔ ∃ B, 0 < B ∧ BinarySplitting a d B := by
  intro a d
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro N m r T W hr st u p q n hu ht hp hw hn
    have step := (cutEquivalence T W hB).mpr (h T W hr st.tu st.full st.pivot st.bound)
    obtain ⟨v,j,hj,hjn,hT,hW,hv⟩ := step u p q n ht hp hw hn
    refine ⟨v,j,hj,hjn,hT,hW,fun i ↦ ?_⟩
    have := hu i
    have := hv i
    omega
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro N m r T W hr tu full pivot bound
    exact (cutEquivalence T W hB).mp (signedCopies h T W hr ⟨tu,full,pivot,bound⟩)

theorem roundingReduction :
    open Matrix in
    ∀ a d, WordRounding a d → TUSplitting a d := fun a d h ↦ (wordReduction a d).mpr h.cuts

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Reorienting columns at a feasible word

Complement the coordinates selected by the word `z`. This exchanges `z`
with the zero word and translates gains by the fixed vector `-W z`,
so every pair witnessing a width bound still does so after reorientation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open SignedCopies Matrix Finset

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {z x : Fin N → ℤ}

/-- The sign is negative exactly on the selected coordinates of a binary word. -/
def around (z : Fin N → ℤ) : Fin N → ℤ := fun i ↦ 1 - 2 * z i

theorem around_unit (bz : ∀ i, z i = 0 ∨ z i = 1) : ∀ i, |around z i| = 1 := by
  intro i
  rcases bz i with e | e <;> norm_num [around, e]

private theorem around_bits (bz : ∀ i, z i = 0 ∨ z i = 1)
    (bx : ∀ i, x i = 0 ∨ x i = 1) :
    ∀ i, (z + around z * x) i = 0 ∨ (z + around z * x) i = 1 := by
  intro i
  rcases bz i with e | e <;> rcases bx i with f | f <;> norm_num [around, e, f]

/-- Undo the coordinate change on a binary word in the reoriented kernel. -/
theorem around_word (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (bx : ∀ i, x i = 0 ∨ x i = 1) (hx : orient T (around z) *ᵥ x = 0) :
    (∀ i, (z + around z * x) i = 0 ∨ (z + around z * x) i = 1) ∧
      T *ᵥ (z + around z * x) = 0 := by
  refine ⟨around_bits bz bx, ?_⟩
  rw [mulVec_add, ht, zero_add]
  rw [orient_mul] at hx
  exact hx

private theorem around_site (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    {v : Fin r → ℝ} (hv : v ∈ sites T W univ 1) :
    v - realGain (W *ᵥ z) ∈ sites (orient T (around z)) (orient W (around z)) univ 1 := by
  obtain ⟨p, ⟨x, _, bx, xt, xw⟩, rfl⟩ := hv
  have diff : (fun i ↦ around z i * (z + around z * x) i) = x - z := by
    funext i
    rcases bz i with e | e <;> simp [around, e]
    ring
  refine ⟨p - W *ᵥ z, ⟨z + around z * x, fun i hi ↦ by simp at hi,
    around_bits bz bx, ?_, ?_⟩, ?_⟩
  · rw [orient_mul, diff, mulVec_sub, xt, ht, sub_zero]
  · rw [orient_mul, diff, mulVec_sub, xw]
    simp
  · funext i
    simp [realGain]

/-- Translation cancels in the directional width of each witness pair. -/
theorem around_wide {K : ℝ} (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (w : Wide (sites T W univ 1) K) :
    Wide (sites (orient T (around z)) (orient W (around z)) univ 1) K := by
  intro a ha
  obtain ⟨v, hv, u, hu, bound⟩ := w a ha
  refine ⟨_, around_site bz ht hv, _, around_site bz ht hu, ?_⟩
  rwa [sub_sub_sub_cancel_right]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Null values after reorientation at a zero-residue word -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open SignedCopies Matrix

/-- The original value vanishes at the base word and at the translated
word. Their difference is the value in the reoriented coordinates. -/
theorem around_null {N h r M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {a : Fin r → ℤ}
    (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (hz : ∀ i, (M : ℤ) ∣ (W *ᵥ z) i) (rule : NullValue T W (a ᵥ* W) M) :
    NullValue (orient T (around z)) (orient W (around z)) (a ᵥ* (orient W (around z))) M := by
  intro x bx tx hx
  obtain ⟨byz, ty⟩ := around_word bz ht bx tx
  have gain : W *ᵥ (z + around z * x) = W *ᵥ z + orient W (around z) *ᵥ x := by
    rw [mulVec_add, orient_mul]
    rfl
  have val := rule (z + around z * x) byz ty (fun i ↦ by
    rw [gain, Pi.add_apply]
    exact dvd_add (hz i) (hx i))
  rw [← dotProduct_mulVec, gain, dotProduct_add, dotProduct_mulVec,
    rule z bz ht hz, zero_add, dotProduct_mulVec] at val
  exact val

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Stability of both raw minor bounds

Signs preserve the absolute determinant of each square submatrix.
Surjective copying preserves a pivot by choosing a copy of each pivot
column, and every new maximal minor is an old one with repetitions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J (Fin N) ℤ}

theorem MaxMinors.reorient (s : MaxMinors A d) {σ : Fin N → ℤ}
    (sign : ∀ i, |σ i| = 1) : MaxMinors (SignedCopies.orient A σ) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    exact ⟨I, by rw [← abs_ne_zero, SignedCopies.orient_minor _ sign, abs_ne_zero]; exact hi⟩
  intro I
  rw [← Int.ofNat_le, Int.natCast_natAbs, SignedCopies.orient_minor _ sign,
    ← Int.natCast_natAbs, Int.ofNat_le]
  exact s.bound I

theorem MaxMinors.copies (s : MaxMinors A d) {π : Fin n → Fin N}
    (surj : Function.Surjective π) : MaxMinors (A.submatrix id π) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    obtain ⟨ρ, inv⟩ := surj.hasRightInverse
    have eq : (A.submatrix id π).submatrix id (ρ ∘ I) = A.submatrix id I := by
      ext i j
      simp [inv _]
    exact ⟨ρ ∘ I, by rwa [eq]⟩
  exact fun I ↦ s.bound (π ∘ I)

theorem Frame.reorient (s : Frame T W d) {σ : Fin N → ℤ} (sign : ∀ i, |σ i| = 1) :
    Frame (signedCols T σ) (signedCols W σ) d := by
  have eq : fromRows (signedCols T σ) (signedCols W σ) =
      SignedCopies.orient (fromRows T W) σ := by
    ext (i | i) j <;> rfl
  exact ⟨s.top.reorient sign, by rw [eq]; exact s.joint.reorient sign⟩

theorem Frame.copies (s : Frame T W d) {π : Fin n → Fin N} (surj : Function.Surjective π) :
    Frame (T.submatrix id π) (W.submatrix id π) d := by
  have eq : fromRows (T.submatrix id π) (W.submatrix id π) =
      (fromRows T W).submatrix id π := by
    ext (i | i) j <;> rfl
  exact ⟨s.top.copies surj, by rw [eq]; exact s.joint.copies surj⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Signed cuts in a copy-closed family

Orient every coordinate using the sign of the given word, keeping
a unit sign at zero. Copy the resulting columns surjectively, with
one inactive copy at each zero. The closure hypothesis is applied
once to the combined operation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

open GroupOptimization.DeltaModularIP.Shared.Lattice SignedCopies

theorem signedCols_mul (T : Matrix (Fin h) (Fin N) ℤ) (σ y : Fin N → ℤ) :
    signedCols T σ *ᵥ y = T *ᵥ (fun i ↦ σ i * y i) := orient_mul T σ y

theorem ClassWords.proper (cut : ClassWords P a d B) (closed : CopyClosed P)
    (hr : r ≤ a) (frame : Frame T W d) (fit : Fits P T) : ProperCuts T W B := by
  intro u p q n ht hp hw large
  let σ := fun i ↦ direction (u i)
  let w := fun i ↦ (u i).natAbs
  let z := Bits.expand w (fun i ↦ (w i : ℤ))
  have sign : ∀ i, |σ i| = 1 := fun i ↦ SignedCopies.unit _
  have binary (i) : z i = 0 ∨ z i = 1 := by
    unfold z Bits.expand
    split <;> simp
  have recover : (fun i ↦ σ i * Bits.collect w z i) = u := by
    have he : Bits.collect w z = fun i ↦ (w i : ℤ) :=
      Bits.collect_expand (fun _ ↦ ⟨by positivity, le_rfl⟩)
    rw [he]
    exact funext fun i ↦ restore (u i)
  have surj := Bits.label_surjective w
  have copied := (frame.reorient sign).copies surj
  have member := closed T fit σ sign _ surj
  obtain ⟨y, j, small, lt, ker, gain, sub⟩ := cut _ _ hr copied member z p q n binary
    (by rw [Bits.mulVec, signedCols_mul, recover, ht]) hp
    (by rw [Bits.mulVec, signedCols_mul, recover, hw]) large
  rw [Bits.mulVec, signedCols_mul] at ker gain
  refine ⟨_, j, small, lt, ker, gain, ?_⟩
  have allowed := Bits.allowed_iff (w := w) (y := y) |>.mpr (fun i ↦
    ⟨(sub i).1, (sub i).2.trans (Bits.expand_bounds (w := w)
      (x := fun i ↦ (w i : ℤ)) (fun _ ↦ le_rfl) i).2⟩)
  exact fun i ↦ conform (Bits.count_bounds allowed i)

theorem ClassWords.splitting (cut : ClassWords P a d B) (closed : CopyClosed P)
    (pos : 0 < B) : ClassSplitting P a d :=
  ⟨B, pos, fun T W hr frame fit ↦
    (cutEquivalence T W pos).mp (cut.proper closed hr frame fit)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Selecting an actual panel candidate of minimum price

Missing entries have a false tag. Their payload is never used as a numerical
bound. Ties are settled by the machine's deterministic index selector.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel.Selection

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Entry (n : ℕ) where
  tag : Bool
  x : Fin n → ℤ
  empty : tag ≠ true → x = 0

variable {n l : ℕ}

def encode (a : Entry n) : Value :=
  .pair (.bit a.tag) (if a.tag then .integerVector a.x else .bit false)

theorem shape {v : Value} (h : Candidate (n := n) v) : ∃ a : Entry n, v = encode a := by
  rcases h with h | ⟨x,h⟩
  · exact ⟨⟨false,0,fun _ ↦ rfl⟩,h⟩
  exact ⟨⟨true,x,fun ht ↦ (ht rfl).elim⟩,h⟩

private theorem present {a : Entry n} {y : Fin n → ℤ}
    (h : encode a = withResult (.integerVector y)) : a.tag = true ∧ a.x = y := by
  have ht := Value.bit.inj (Value.pair.inj h).1
  have hv : Value.integerVector a.x = .integerVector y := by
    simpa only [encode, withResult, ite_eq_left ht] using (Value.pair.inj h).2
  refine ⟨ht,funext fun j ↦ ?_⟩
  exact Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun (eq_of_heq (Value.vec.inj hv).2) j))

variable (c : Fin n → ℤ) (a : Fin l → Entry n)

def Wins (i : Fin l) : Prop :=
  (a i).tag = true ∧ ∀ j, (a j).tag = true → c ⬝ᵥ (a i).x ≤ c ⬝ᵥ (a j).x

theorem exists_winner (h : ∃ i, (a i).tag = true) : ∃ i, Wins c a i := by
  let S := Finset.univ.filter fun i ↦ (a i).tag = true
  have mem (j) : j ∈ S ↔ (a j).tag = true := by simp [S]
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image S (fun k ↦ c ⬝ᵥ (a k).x) ⟨i,(mem i).mpr hi⟩
  exact ⟨j,(mem j).mp hj,fun k hk ↦ hm k ((mem k).mpr hk)⟩

theorem best {i : Fin l} (h : Wins c a i) :
    Best c (fun j ↦ encode (a j)) (encode (a i)) := by
  refine Or.inr ⟨(a i).x,i,?_,rfl,?_⟩
  · simp [encode,withResult,h.1]
  intro j y hy
  obtain ⟨ht,rfl⟩ := present hy
  exact h.2 j ht

theorem missing (h : ¬ ∃ i, (a i).tag = true) :
    Best c (fun j ↦ encode (a j)) noResult := by
  refine Or.inl ⟨rfl,fun i ↦ ?_⟩
  have ht := Bool.eq_false_iff.mpr (show (a i).tag ≠ true from fun hi ↦ h ⟨i,hi⟩)
  simp [encode,noResult,ht]

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel.Selection

end

/-! # A binary-time minimum over the tagged array

The arithmetic program receives the whole array and price vector. It
tests for a present entry before selecting a minimum, so no index is
required when the length is zero. Its register bounds are charged to
the actual inputs, including the widths of the candidate words.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n l : Ω → ℕ}
  {c : ∀ i, Fin (n i) → ℤ}

namespace Selection

private theorem score {x : ∀ i, Entry (n i)}
    (price : SP E (fun i ↦ .integerVector (c i))) (word : SP E (fun i ↦ encode (x i))) :
    SP E (fun i ↦ .rat (c i ⬝ᵥ (x i).x : ℤ)) := by
  refine Run.dotZ (x := c) (y := fun i ↦ (x i).x) price ?_
  refine (word.fst.holds.ite word.snd (zeroProgram price.len)).congr fun i ↦ ?_
  split
  · rfl
  next ht => rw [(x i).empty ht]; rfl

variable {a : ∀ i, Fin (l i) → Entry (n i)}

def array {n l : ℕ} (a : Fin l → Entry n) := Value.vec l fun j ↦ encode (a j)

private theorem test (price : SP E (fun i ↦ .integerVector (c i)))
    (items : SP E (fun i ↦ array (a i))) {k : ∀ i, Fin (l i)}
    (hk : SP E (fun i ↦ .idx (k i).val)) :
    SP E (fun i ↦ .bit (decide (Wins (c i) (a i) (k i)))) := by
  have x := items.get (i := k) hk
  have hx := score (x := fun i ↦ a i (k i)) price x
  refine (x.fst.holds.conj (items.len.all (R := fun i j ↦ (a i j).tag = true →
    c i ⬝ᵥ (a i (k i)).x ≤ c i ⬝ᵥ (a i j).x) ?_)).iff fun _ ↦ Iff.rfl
  intro D r hj
  have y := (items.pull r).get (i := fun i ↦ i.2) hj
  have hy := score (x := fun i : Steps l ↦ a i.1 i.2) (price.pull r) y
  exact y.fst.holds.imp (((hx.pull r).leQ hy).iff fun _ ↦ Int.cast_le)

private theorem select (price : SP E (fun i ↦ .integerVector (c i)))
    (items : SP E (fun i ↦ array (a i))) (ex : ∀ i, ∃ j, Wins (c i) (a i) j) :
    SP E (fun i ↦ encode (a i (Machine.pick (ex i)))) := by
  have index := items.len.selectIndex (R := fun i ↦ Wins (c i) (a i)) ex
    fun _ r hj ↦ test (k := fun i ↦ i.2) (price.pull r) (items.pull r) hj
  exact items.get (i := fun i ↦ Machine.pick (ex i)) index

theorem run (seed : Binary src (fun _ ↦ Seed.seed true))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (items : Binary src (fun i ↦ array (a i))) :
    Procedure src (fun i ↦ Best (c i) (fun j ↦ encode (a i j))) := by
  let C := fun i ↦ ∃ j, (a i j).tag = true
  have present : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map seed items fun _ g ↦ g.len.any (R := fun i j ↦ (a i j).tag = true) ?_
    exact fun _ r hj ↦ ((g.pull r).get (i := fun i ↦ i.2) hj).fst.holds
  refine Procedure.branch (C := C) present ?_ ?_
  · let π := Subtype.val (p := C)
    have ex := fun i ↦ exists_winner (c (π i)) (a (π i)) i.property
    have out := Binary.map (seed.pull π) ((price.pair items).pull π)
      fun _ g ↦ select (a := fun i ↦ a (π i)) (c := fun i ↦ c (π i)) g.fst g.snd ex
    exact out.result fun i ↦ best _ _ (Machine.pick_spec (ex i))
  have no : Binary src (fun _ ↦ noResult) :=
    Binary.map seed items fun D _ ↦ (Run.no D).both (.no D)
  exact (no.pull Subtype.val).result fun i ↦ missing _ _ i.property

end Selection

theorem bestCode {v : ∀ i, Fin (l i) → Value}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (price : Binary src (fun i ↦ .integerVector (c i)))
    (items : Binary src (fun i ↦ .vec (l i) (v i)))
    (ok : ∀ i j, Candidate (n := n i) (v i j)) :
    Procedure src (fun i ↦ Best (c i) (v i)) := by
  choose a ha using fun i j ↦ Selection.shape (ok i j)
  have he : v = fun i j ↦ Selection.encode (a i j) := funext fun i ↦ funext (ha i)
  rw [he] at items ⊢
  exact Selection.run (a := a) seed price items

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

end

/-! # Selecting a word from many branches

A spurious right side can produce a word even when its intended branch
is empty. Only a word satisfying the original problem may be offered.
For every nonempty branch the offered word is at least as good as all
words on that branch. These two properties suffice for global optimality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP

def Offer (D : Panel) (I : Box D.J.n) (c : Fin D.J.n → ℤ) (v : Fin D.j → ℤ)
    (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, D.feasible I x ∧ D.P *ᵥ x = v) ∨
  ∃ x, out = withResult (.integerVector x) ∧ D.feasible I x ∧
    ∀ y, D.feasible I y → D.P *ᵥ y = v → c ⬝ᵥ x ≤ c ⬝ᵥ y

variable {D : Panel} {k L : ℕ} {I : Box D.J.n} {c : Fin D.J.n → ℤ}
  {v : Fin D.j → ℤ} {out : Value}

theorem Offer.candidate (h : D.Offer I c v out) : Candidate (n := D.J.n) out := by
  rcases h with h|⟨x,he,_⟩
  · exact .inl h.1
  exact .inr ⟨x,he⟩

theorem Offer.attained (h : D.Offer I c v out) {x} (hx : D.feasible I x)
    (he : D.P *ᵥ x = v) :
    ∃ y, out = withResult (.integerVector y) ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  rcases h with h|⟨y,hy,_,best⟩
  · exact (h.2 ⟨x,hx,he⟩).elim
  exact ⟨y,hy,best _ hx he⟩

theorem Offer.sound {x} (h : D.Offer I c v (withResult (.integerVector x))) :
    D.feasible I x := by
  rcases h with ⟨h,_⟩|⟨y,hy,hf,_⟩
  · cases h
  have eq := (Value.pair.inj hy).2
  have e := eq_of_heq (Value.vec.inj eq).2
  have he : x = y := funext fun j ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun e j))
  exact he.symm ▸ hf

theorem combine {l : ℕ} {vs : Fin l → Fin D.j → ℤ} {offers : Fin l → Value}
    (h : D.Valid k L)
    (cover : ∀ y : Fin D.j → ℤ, (∀ a, |y a| ≤ ((D.J.n * L : ℕ) : ℤ)) → ∃ i, vs i = y)
    (valid : ∀ i, D.Offer I c (vs i) (offers i)) (best : Best c offers out) :
    D.optimal I c out := by
  rcases best with ⟨he,empty⟩|⟨x,i,he,hi,hb⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨j,hj⟩ := cover _ (h.cover hy)
    obtain ⟨z,hz,_⟩ := (valid j).attained hy hj.symm
    cases (empty j).symm.trans hz
  · have hx : D.feasible I x := Offer.sound ((hi.trans he) ▸ valid i)
    refine .inr ⟨x,he,hx,fun y hy ↦ ?_⟩
    obtain ⟨j,hj⟩ := cover _ (h.cover hy)
    obtain ⟨z,hz,hle⟩ := (valid j).attained hy hj.symm
    exact (hb j z hz).trans hle

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

/-! # Checking the original equations after a comparison call -/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {D : Ω → Panel} {k L M : ℕ}
  {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {v : ∀ i, Fin (D i).j → ℤ}
  {f : ∀ i, Fin (D i).J.h → ℤ} {t : ∀ i, Fin (D i).J.r → ℤ}

theorem checkCode {x : ∀ i, Fin (D i).J.n → ℤ}
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .bit (decide ((D i).H *ᵥ x i = (D i).b))) := by
  refine Binary.map arg.fst.fst.fst (arg.snd.pair word) fun _ h ↦ ?_
  have a := h.fst.fst.matrixVecZ h.snd
  have b := h.fst.snd.fst
  refine (b.len.all (R := fun i j ↦ ((D i).H *ᵥ x i) j = (D i).b j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  exact fun _ l j ↦ (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

theorem validate
    (h : ∀ i, (D i).Valid k L) (read : ∀ i, (D i).Reads M (v i) (f i) (t i))
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (call : Procedure src (fun i ↦ ((D i).J.retarget (f i) (t i)).optimal (I i) (c i))) :
    Procedure src (fun i ↦ (D i).Offer (I i) (c i) (v i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  refine StepCode.dispatch (Y := fun i ↦ Fin (D i).J.n → ℤ)
    (pack := fun _ ↦ Value.integerVector) call ?_ ?_
  · intro Ξ π x word hx
    have test := checkCode (D := fun i ↦ D (π i)) (I := fun i ↦ I (π i))
      (c := fun i ↦ c (π i)) (x := x) (arg.pull π) word
    refine Procedure.branch test ?_ ?_
    · refine (((yes.pull π).pair word).pull Subtype.val).result fun i ↦ ?_
      have hw := (hx i.val).1
      exact .inr ⟨x i.val,rfl,⟨hw.1,i.property,hw.2.2.1⟩,
        fun y hy hp ↦ (hx i.val).2 y ((read _).exact hy hp)⟩
    refine ((empty.pull π).pull Subtype.val).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy,hp⟩
    exact i.property ((h _).transmit hy ((read _).exact hy hp) (hx i.val).1).2.1
  · intro Ξ π none
    refine (empty.pull π).result fun i ↦ .inl ⟨rfl,?_⟩
    rintro ⟨y,hy,hp⟩
    exact none i ⟨y,(read _).exact hy hp⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

end

/-! # Forming a legal comparison query and filtering its reply -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {D : Ω → Panel} {k L M : ℕ}
  {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {v : ∀ i, Fin (D i).j → ℤ}

theorem retargetCode {f : ∀ i, Fin (D i).J.h → ℤ} {t : ∀ i, Fin (D i).J.r → ℤ}
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (values : Binary src (fun i ↦ .pair (.integerVector (f i)) (.integerVector (t i)))) :
    Binary src (fun i ↦ ((D i).J.retarget (f i) (t i)).query (I i) (c i)) := by
  have data := arg.fst.fst
  have rows := data.snd.snd.snd.snd
  have tail := rows.fst.pair (values.fst.pair rows.snd.snd)
  have body := data.snd.snd.fst.pair (data.snd.snd.snd.fst.pair tail)
  exact (data.fst.pair ((data.snd.fst.fst.pair values.snd).pair body)).pair arg.fst.snd

theorem offerCode {P : Task → Prop} (solver : UniformExact P)
    (h : ∀ i, (D i).Valid k L) (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ))
    (cover : ∀ i, (D i).Covers P M)
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (target : Binary src (fun i ↦ .integerVector (v i))) :
    Procedure src (fun i ↦ (D i).Offer (I i) (c i) (v i)) := by
  obtain ⟨f,t,values,read⟩ := readsCode M h hw arg target
  have query := retargetCode (f := f) (t := t) arg values
  obtain ⟨q,d,e,run⟩ := solver
  exact validate h read arg (Procedure.pre
    ⟨q,d,e,fun i ↦ run _ (cover i (f i) (t i) (read i).1) (I i) (c i)⟩ query)

end GroupOptimization.DeltaModularIP.Shared.Gain.Panel

/-! # The two complementary targets of one branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

def aim (J : Base) (j : Fin J.L.m) : Bool → J.L.G
  | false => J.L.e j
  | true => J.L.r - J.L.e j

variable (J : Base) (A : Duo J.n)

def request (u : ∀ d, Fin (A.part d).h → ℤ) (j : Fin J.L.m) (d : Bool) : Base :=
  ⟨J.n,(A.part d).h,(A.part d).T,u d,{ J.L with r := aim J j d },(A.part d).extra⟩

def Reads (u : ∀ d, Fin (A.part d).h → ℤ) : Prop :=
  ∀ x, J.T *ᵥ x = J.f → ∀ d, (A.part d).T *ᵥ x = u d

def Offer (I : Box J.n) (c : Fin J.n → ℤ) (j : Fin J.L.m) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.feasible I x ∧ label J.L.γ (A.keep false x) = J.L.e j) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.feasible I x ∧
    ∀ y, J.feasible I y → label J.L.γ (A.keep false y) = J.L.e j → c ⬝ᵥ x ≤ c ⬝ᵥ y

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

end

/-! # Restriction to the two blocks of a branch -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c x y : Fin J.n → ℤ}
  {u : ∀ d, Fin (A.part d).h → ℤ} {j : Fin J.L.m} {out : Value}

theorem sum_keep {N : ℕ} (A : Duo N) (x : Fin N → ℤ) :
    A.keep false x + A.keep true x = x := by
  ext i
  cases hi : A.side i <;> simp [keep,hi]

theorem Supported.mul_keep {N : ℕ} {A : Duo N} (h : A.Supported)
    (x : Fin N → ℤ) (d : Bool) :
    (A.part d).T *ᵥ A.keep d x = (A.part d).T *ᵥ x := by
  ext i
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases hj : A.side j = d
  · simp [keep,hj]
  simp [h d i j hj]

theorem Supported.off {N : ℕ} {A : Duo N} {I : Box N} {x : Fin N → ℤ}
    (h : A.Supported) {d e : Bool} (ne : d ≠ e) (hx : (A.box e I).Contains x) :
    (A.part d).T *ᵥ x = 0 := by
  ext i
  simp only [mulVec,dotProduct,Pi.zero_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : A.side j = d
  · have b := hx j
    have b' : x j = 0 := by
      simp only [box,keep,hj,ite_eq_right ne] at b
      exact le_antisymm b.2 b.1
    simp [b']
  simp [h d i j hj]

theorem Reads.part_ok (support : A.Supported) (read : A.Reads J u)
    (hx : J.feasible I x) (hj : label J.L.γ (A.keep false x) = J.L.e j) (d : Bool) :
    (request J A u j d).feasible (A.box d I) (A.keep d x) := by
  refine ⟨?_,(support.mul_keep x d).trans (read x hx.2.1 d),?_⟩
  · intro i
    simp only [box,keep]
    split
    · exact hx.1 i
    exact ⟨le_rfl,le_rfl⟩
  change label J.L.γ (A.keep d x) = aim J j d
  cases d
  · exact hj
  rw [aim,eq_sub_iff_add_eq,add_comm,← hj,← label_add,sum_keep,hx.2.2]

theorem pieces (support : A.Supported)
    (hx : (request J A u j false).feasible (A.box false I) x)
    (hy : (request J A u j true).feasible (A.box true I) y) :
    I.Contains (x+y) ∧ label J.L.γ (x+y) = J.L.r ∧
    ∀ d, (A.part d).T *ᵥ (x+y) = u d := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := hx.1 i
    have k := hy.1 i
    cases e : A.side i <;> simp [box,keep,e] at h k <;> simp only [Pi.add_apply] <;> omega
  · rw [label_add, show label J.L.γ x = J.L.e j from hx.2.2,
      show label J.L.γ y = J.L.r - J.L.e j from hy.2.2,add_sub_cancel]
  intro d
  rw [mulVec_add]
  cases d
  · rw [support.off (by decide : false ≠ true) hy.1,add_zero]
    exact hx.2.1
  rw [support.off (by decide : true ≠ false) hx.1,zero_add]
  exact hy.2.1

theorem Reads.recover (read : A.Reads J u) (space : rowSpace J.T = A.space)
    (ok : ∀ d, (A.part d).T *ᵥ x = u d) (hy : J.T *ᵥ y = J.f) : J.T *ᵥ x = J.f := by
  have diff (d) : (A.part d).T *ᵥ (x-y) = 0 := by
    rw [mulVec_sub,ok,read y hy,sub_self]
  have := int_combined_kernel_mono space.le (diff false) (diff true)
  rwa [mulVec_sub,hy,sub_eq_zero] at this

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

end

/-! # Offering the sum of the two minimizers

The representative used to compute the right sides may have had
fractional entries. We test the original equations before returning
the combined word. A failed test certifies the entire branch empty.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c x y : Fin J.n → ℤ}
  {u : ∀ d, Fin (A.part d).h → ℤ} {j : Fin J.L.m} {out : Value}

def Wins (R : Base) (B : Box R.n) (v w : Fin R.n → ℤ) : Prop :=
  R.feasible B w ∧ ∀ y, R.feasible B y → v ⬝ᵥ w ≤ v ⬝ᵥ y

theorem Reads.missing (support : A.Supported) (read : A.Reads J u) (d : Bool)
    (no : ¬ ∃ z, (request J A u j d).feasible (A.box d I) z) :
    Offer J A I c j noResult :=
  .inl ⟨rfl,fun ⟨_,hx,hj⟩ ↦ no ⟨_,read.part_ok support hx hj d⟩⟩

theorem Reads.validated (support : A.Supported) (read : A.Reads J u)
    (space : rowSpace J.T = A.space)
    (hx : Wins (request J A u j false) (A.box false I) c x)
    (hy : Wins (request J A u j true) (A.box true I) c y) :
    (J.T *ᵥ (x+y) = J.f → Offer J A I c j (withResult (.integerVector (x+y)))) ∧
    (J.T *ᵥ (x+y) ≠ J.f → Offer J A I c j noResult) := by
  obtain ⟨inBox,ok,both⟩ := pieces support hx.1 hy.1
  constructor
  · intro eq
    refine .inr ⟨x+y,rfl,⟨inBox,eq,ok⟩,fun v hv hj ↦ ?_⟩
    have bound : c ⬝ᵥ x + c ⬝ᵥ y ≤ c ⬝ᵥ A.keep false v + c ⬝ᵥ A.keep true v :=
      add_le_add (hx.2 _ (read.part_ok support hv hj false))
        (hy.2 _ (read.part_ok support hv hj true))
    rwa [← dotProduct_add,← dotProduct_add,sum_keep] at bound
  exact fun ne ↦ .inl ⟨rfl,fun ⟨_,hv,_⟩ ↦ ne (read.recover space both hv.2.1)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

end

/-! # Testing the sum of the two returned words -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {A : ∀ i, Duo (J i).n}
  {I : ∀ i, Box (J i).n} {c x y : ∀ i, Fin (J i).n → ℤ}
  {u : ∀ i d, Fin ((A i).part d).h → ℤ} {j : ∀ i, Fin (J i).L.m}

theorem checkCode
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (word : Binary src (fun i ↦ .integerVector (x i))) :
    Binary src (fun i ↦ .bit (decide ((J i).T *ᵥ x i = (J i).f))) := by
  refine Binary.map arg.fst (arg.snd.fst.pair word) fun _ h ↦ ?_
  have a := h.fst.fst.matrixVecZ h.snd
  have b := h.fst.snd
  refine (b.len.all (R := fun i j ↦ ((J i).T *ᵥ x i) j = (J i).f j) ?_).iff
    (fun _ ↦ funext_iff.symm)
  exact fun _ l j ↦ (((a.pull l).entry j).eqQ ((b.pull l).entry j)).iff fun _ ↦ by norm_cast

theorem addCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (left : Binary src (fun i ↦ .integerVector (x i)))
    (right : Binary src (fun i ↦ .integerVector (y i))) :
    Binary src (fun i ↦ .integerVector (x i + y i)) := by
  refine Binary.map seed (left.pair right) fun _ h ↦ ?_
  exact h.fst.addHeights h.snd

theorem check
    (support : ∀ i, (A i).Supported) (read : ∀ i, Reads (J i) (A i) (u i))
    (space : ∀ i, rowSpace (J i).T = (A i).space)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (left : Binary src (fun i ↦ .integerVector (x i)))
    (right : Binary src (fun i ↦ .integerVector (y i)))
    (hx : ∀ i, Wins (request (J i) (A i) (u i) (j i) false) ((A i).box false (I i)) (c i) (x i))
    (hy : ∀ i, Wins (request (J i) (A i) (u i) (j i) true) ((A i).box true (I i)) (c i) (y i)) :
    Procedure src (fun i ↦ Offer (J i) (A i) (I i) (c i) (j i)) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.fst.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have ok := fun i ↦ (read i).validated (support i) (space i) (hx i) (hy i)
  have word := addCode (J := J) arg.fst left right
  refine Procedure.branch (checkCode arg word) ?_ ?_
  · exact ((yes.pair word).pull Subtype.val).result fun i ↦ (ok i.val).1 i.property
  exact ((no.pair no).pull Subtype.val).result fun i ↦ (ok i.val).2 i.property

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

end

/-! # Encoding both requests of a product branch

The left factor asks for the chosen group element. The right factor
uses subtraction in the common table to compute the complementary
target. The cost and column labels stay unchanged, with coordinates
outside the chosen factor pinned to zero at both box endpoints.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {A : ∀ i, Duo (J i).n} {I : ∀ i, Box (J i).n}
    {c : ∀ i, Fin (J i).n → ℤ} {u : ∀ i d, Fin ((A i).part d).h → ℤ}
    {j : ∀ i, Fin (J i).L.m}

private theorem aimCode {E : Env Ω}
    (labels : SP E (fun i ↦ (J i).L.input)) (idx : SP E (fun i ↦ .idx (j i).val)) (d : Bool) :
    SP E (fun i ↦ .groupIndex (J i).L.e (aim (J i) (j i) d)) := by
  have chosen : SP E (fun i ↦ .element (J i).L.e ((J i).L.e (j i))) :=
    idx.congr fun _ ↦ by simp [Value.element]
  cases d with
  | false => exact chosen
  | true =>
    exact labels.labellingGroup.groupSub (a := fun i ↦ (J i).L.r)
      (b := fun i ↦ (J i).L.e (j i)) labels.snd.snd chosen

private theorem keepCode {E : Env Ω} {v : ∀ i, Fin (J i).n → ℤ}
    (side : SP E (fun i ↦ .vec (J i).n fun k ↦ .bit ((A i).side k)))
    (data : SP E (fun i ↦ .integerVector (v i))) (d : Bool) :
    SP E (fun i ↦ .integerVector ((A i).keep d (v i))) := by
  refine data.len.vector fun F l k ↦ ?_
  have test := (side.pull l).get (i := fun i ↦ i.2) k
  have entry := (data.pull l).entry k
  cases d with
  | false =>
    exact (test.falsity.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : (A i.1).side i.2 <;> simp [keep, h]
  | true =>
    exact (test.holds.ite entry (Run.zeroQ F)).congr fun i ↦ by
      cases h : (A i.1).side i.2 <;> simp [keep, h]

theorem requestCode (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) (d : Bool) :
    Binary src (fun i ↦ (request (J i) (A i) (u i) (j i) d).input
      ((A i).box d (I i)) (c i)) := by
  have block : Binary src (fun i ↦ ((A i).part d).input) := by
    cases d
    · exact parts.snd.fst
    exact parts.snd.snd
  have labels := arg.snd.snd.snd.fst
  have query := arg.snd.snd.snd.snd
  have aimIdx := Binary.map arg.fst (labels.pair idx) fun _ h ↦
    aimCode (J := J) (j := j) h.fst h.snd d
  have masked (v : ∀ i, Fin (J i).n → ℤ) (data : Binary src (fun i ↦ .integerVector (v i))) :
      Binary src (fun i ↦ .integerVector ((A i).keep d (v i))) :=
    Binary.map arg.fst (parts.fst.pair data) fun _ h ↦
      keepCode (J := J) (A := A) (v := v) h.fst h.snd d
  have lo := masked (fun i ↦ (I i).lower) query.fst.fst
  have hi := masked (fun i ↦ (I i).upper) query.fst.snd
  have table := labels.fst.pair (labels.snd.fst.pair aimIdx)
  exact arg.fst.pair ((block.fst.pair (target d)).pair
    (block.snd.pair (table.pair ((lo.pair hi).pair query.snd))))

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

/-! # Independent calls for complementary group targets -/


/-! # Combining offers indexed by the left block label

Every feasible word determines an index through the group tabulation.
The offer at that index bounds its cost, and every offered word is feasible.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Duo

open Matrix GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c : Fin J.n → ℤ}
  {j : Fin J.L.m} {out : Value}

theorem Offer.candidate (h : Offer J A I c j out) : Panel.Candidate (n := J.n) out := by
  rcases h with h | ⟨x,he,_⟩
  · exact .inl h.1
  exact .inr ⟨x,he⟩

private theorem Offer.sound {x : Fin J.n → ℤ}
    (h : Offer J A I c j (withResult (.integerVector x))) : J.feasible I x := by
  rcases h with ⟨h,_⟩ | ⟨y,hy,hf,_⟩
  · cases h
  have eq := eq_of_heq (Value.vec.inj (Value.pair.inj hy).2).2
  have he : x = y := funext fun i ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun eq i))
  exact he.symm ▸ hf

theorem combine {offers : Fin J.L.m → Value}
    (valid : ∀ j, Offer J A I c j (offers j)) (best : Panel.Best c offers out) :
    J.optimal I c out := by
  have cover (y : Fin J.n → ℤ) (hy : J.feasible I y) :
      ∃ j z, offers j = withResult (.integerVector z) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y := by
    obtain ⟨j,hj⟩ := J.L.e.surjective (label J.L.γ (A.keep false y))
    rcases valid j with h | ⟨z,hz,_,le⟩
    · exact (h.2 ⟨y,hy,hj.symm⟩).elim
    exact ⟨j,z,hz,le y hy hj.symm⟩
  rcases best with ⟨he,empty⟩ | ⟨x,i,he,hi,hb⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨j,z,hz,_⟩ := cover y hy
    cases (empty j).symm.trans hz
  · have hx : J.feasible I x := Offer.sound ((hi.trans he) ▸ valid i)
    refine .inr ⟨x,he,hx,fun y hy ↦ ?_⟩
    obtain ⟨j,z,hz,hle⟩ := cover y hy
    exact (hb j z hz).trans hle

end GroupOptimization.DeltaModularIP.Shared.Gain.Duo

/-! # Checking a proposed answer in the original equations -/


/-! # Pricing disjoint equation blocks with a common group target -/


/-! # An independent support at no greater weighted absolute cost

Fix the signs of the input and work with nonnegative coordinates.
Among lifts costing no more, choose one of minimum support. A supported
kernel direction would contradict minimality by the first-zero step.
-/

noncomputable section
namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

namespace AbsoluteBasic

variable {J : Type} {N : ℕ}

/-- A support-minimal nonnegative lift is basic even with zero prices. -/
theorem nonnegative (A : Matrix J (Fin N) ℝ) (x c : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) :
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i) ∧ nz y ⊆ nz x ∧
      A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧
      ∀ w : Fin N → ℝ, (∀ i, y i = 0 → w i = 0) → A *ᵥ w = 0 → w = 0 := by
  classical
  let P (k : ℕ) := ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i) ∧ nz y ⊆ nz x ∧
    A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧ (nz y).card = k
  have ex : ∃ k, P k := ⟨_,x,hx,Subset.rfl,rfl,le_rfl,rfl⟩
  obtain ⟨y,hy,hs,he,hle,hm⟩ := Nat.find_spec ex
  refine ⟨y,hy,hs,he,hle,fun w hw hk ↦ ?_⟩
  by_contra hn
  obtain ⟨z,hz,hze,hzl,hsub⟩ := reduce hy hc hw hk hn
  exact (card_lt_card hsub).not_ge (hm.trans_le (Nat.find_min' ex
    (show P (nz z).card from ⟨z,hz,hsub.1.trans hs,hze.trans he,hzl.trans hle,rfl⟩)))

def flip (x y : Fin N → ℝ) : Fin N → ℝ := fun i ↦ if x i < 0 then -y i else y i

def signed (A : Matrix J (Fin N) ℝ) (x : Fin N → ℝ) : Matrix J (Fin N) ℝ :=
  Matrix.of fun j ↦ flip x (A j)

theorem flip_twice (x y : Fin N → ℝ) : flip x (flip x y) = y := by
  funext i
  unfold flip
  split <;> simp

theorem flip_abs (x : Fin N → ℝ) : flip x (fun i ↦ |x i|) = x := by
  funext i
  simp only [flip]
  split
  · rw [abs_of_neg ‹_›,neg_neg]
  exact abs_of_nonneg (not_lt.mp ‹_›)

theorem signed_mul (A : Matrix J (Fin N) ℝ) (x y : Fin N → ℝ) :
    signed A x *ᵥ y = A *ᵥ flip x y := by
  funext j
  simp only [Matrix.mulVec,dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [signed,of_apply,flip]
  split <;> simp

end AbsoluteBasic

open AbsoluteBasic (nonnegative signed signed_mul flip_abs flip_twice mem_nz)

/-- Preserve the real right side and the original orthant while removing
all dependencies among the columns in the support. -/
theorem abs_basic {J : Type} {N : ℕ} (A : Matrix J (Fin N) ℤ) (x c : Fin N → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ∃ y : Fin N → ℝ, realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧
      (∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0)) ∧
      (∑ i, c i * |y i|) ≤ (∑ i, c i * |x i|) ∧
      ∀ w : Fin N → ℝ, (∀ i, y i = 0 → w i = 0) → realMatrix A *ᵥ w = 0 → w = 0 := by
  obtain ⟨y,hy,hs,he,hle,hind⟩ := nonnegative (signed (realMatrix A) x)
    (fun i ↦ |x i|) c (fun i ↦ abs_nonneg _) hc
  rw [signed_mul,signed_mul,flip_abs] at he
  refine ⟨AbsoluteBasic.flip x y,he,?_,?_,?_⟩
  · intro i
    rcases lt_trichotomy (x i) 0 with neg|zero|pos
    · simp [AbsoluteBasic.flip,neg,neg.not_ge,hy i]
    · have hz : y i = 0 := by
        by_contra hn
        exact (mem_nz.mp (hs (mem_nz.mpr hn))) (by simp [zero])
      simp [AbsoluteBasic.flip,hz]
    simp [AbsoluteBasic.flip,pos.not_ge,pos.not_gt,hy i]
  · have eq (i) : |AbsoluteBasic.flip x y i| = y i := by
      unfold AbsoluteBasic.flip
      split <;> simp [abs_of_nonneg (hy i)]
    simp only [eq]
    exact hle
  intro w hw hk
  have hz : AbsoluteBasic.flip x w = 0 := by
    refine hind _ (fun i hi ↦ ?_) ?_
    · have z := hw i (by simp [AbsoluteBasic.flip,hi])
      simp [AbsoluteBasic.flip,z]
    rw [signed_mul,flip_twice,hk]
  rw [← flip_twice x w,hz]
  funext i
  simp [AbsoluteBasic.flip]

end GroupOptimization.DeltaModularIP.Shared.Gain

end

/-! # Bounded denominators for an absolute-value objective

At a basic point the factorial-scaled vector is integral. Retaining
the orthant is useful when all the original coordinates are nonnegative.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Finset Matrix

theorem absolute_preimage {N d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J (Fin N) ℤ} (minor : MaxMinors A d) (x c : Fin N → ℝ) (b : J → ℤ)
    (hc : ∀ i, 0 ≤ c i) (hx : realMatrix A *ᵥ x = fun j ↦ (b j : ℝ)) :
    ∃ y : Fin N → ℝ, realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)) ∧
      (∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0)) ∧
      (∑ i, c i * |y i|) ≤ (∑ i, c i * |x i|) ∧
      ∀ i, ∃ t : ℤ, (d.factorial : ℝ) * y i = t := by
  obtain ⟨y,he,sign,price,ind⟩ := abs_basic A x c hc
  have eq := he.trans hx
  let F := univ.filter (fun i ↦ y i ≠ 0)
  refine ⟨y,eq,sign,price,lift_independent minor F y b ?_ eq ?_⟩
  · intro i hi
    by_contra h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact fun w hw ↦ ind w (fun i hi ↦ hw i (by simp [F,hi]))

theorem support_card {N K : ℕ} (z : Fin N → ℤ)
    (small : (∑ i, |(z i : ℝ)|) ≤ (K : ℝ)) : (univ.filter (fun i ↦ z i ≠ 0)).card ≤ K := by
  let S := univ.filter (fun i ↦ z i ≠ 0)
  have bound : (S.card : ℝ) ≤ K := by
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, |(z i : ℝ)| := by
        refine sum_le_sum fun i hi ↦ ?_
        have hn := (mem_filter.mp hi).2
        have h : 1 ≤ |z i| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Int.natAbs_pos.mpr hn)
        exact_mod_cast h
      _ ≤ ∑ i, |(z i : ℝ)| := sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; positivity)
      _ ≤ _ := small
  exact_mod_cast bound

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # A fractional cover excludes a small nonzero gain

Minimize cover cost towards an independent support. Any nonzero
coordinate left there is at least 1/d!, so a positive word on this
support would be covered by less than one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem cover_bound {N b d : ℕ} {c x : Fin N → ℝ}
    (hc : ∀ i, 0 ≤ c i) (sum : (∑ i, c i) ≤ (b : ℝ))
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial)) :
    (d.factorial : ℝ) * ∑ i, c i * |x i| < 1 := by
  have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  let τ := 1 / (((b : ℝ) + 1) * d.factorial)
  calc
    _ ≤ (d.factorial : ℝ) * ∑ i, c i * τ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) hd.le
      rw [abs_of_nonneg (box i).1]
      exact mul_le_mul_of_nonneg_left (box i).2 (hc i)
    _ ≤ (d.factorial : ℝ) * (b * τ) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sum (by unfold τ; positivity)) hd.le
    _ = (b : ℝ) / (b + 1) := by unfold τ; field_simp
    _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)

/-- A small real lift with integral gain has gain zero under a bounded
fractional cover. The equation matrix retains its original labels. -/
theorem noSmallGain :
    ∀ {N h r b d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N), WordCover T F b →
        ∀ (x : Fin N → ℝ) (v : Fin r → ℤ), On F x →
          (∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial)) →
          realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = realGain v → v = 0 := by
  intro N h r b d T W s F cover x v hx box ht hw
  obtain ⟨c,hc,sum,hit⟩ := cover
  have stacked := stacked_reading (L := 1) (p := v) ht (by simpa using hw)
  obtain ⟨y,he,sign,price,den⟩ := absolute_preimage s.minors x c _ hc stacked
  obtain ⟨yt,yw⟩ := split_reading he
  have pos (i) := (sign i).1 (box i).1
  by_contra ne
  have nz : y ≠ 0 := by
    rintro rfl
    apply ne
    simpa [realGain,funext_iff] using yw.symm
  obtain ⟨u,bu,ut,un,sub⟩ := positive_subword s.tu s.full y pos nz yt
  have hu : On F u := by
    intro i hi
    exact sub i (le_antisymm ((sign i).2 (hx i hi).le) (pos i))
  have one := hit u ⟨hu,bu,ut,un⟩
  have cheap : c ⬝ᵥ realGain u ≤ (d.factorial : ℝ) * ∑ i, c i * |y i| := by
    rw [dotProduct,mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [mul_left_comm,abs_of_nonneg (pos i)]
    apply mul_le_mul_of_nonneg_left _ (hc i)
    obtain ⟨t,eq⟩ := den i
    have hd : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    rcases bu i with z|z
    · simp only [realGain,z,Int.cast_zero]
      exact mul_nonneg hd.le (pos i)
    have py : 0 < y i := (pos i).lt_of_ne (fun e ↦ by have := sub i e.symm; omega)
    have pt : 0 < t := by exact_mod_cast ((mul_pos hd py).trans_eq eq)
    rw [eq]
    simp only [realGain,z,Int.cast_one]
    exact_mod_cast (show 1 ≤ t by omega)
  exact (cover_bound hc sum box).not_ge (one.trans (cheap.trans
    (mul_le_mul_of_nonneg_left price (by positivity))))

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Exchanging positions between two parts of a word

Moving a signed word from one part to another preserves the total.
Nonnegativity then implies the binary constraint coordinatewise.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Exchange

open Matrix Finset

variable {N h r m : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {z u : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {i j : Fin m}

def move (i j : Fin m) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) (t : Fin m) :
    Fin N → ℤ := f t - (if t = i then u else 0) + (if t = j then u else 0)

theorem total (i j : Fin m) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) :
    ∑ t, move i j u f t = ∑ t, f t := by
  simp [move,sum_add_distrib,sum_sub_distrib]

theorem account (ij : i ≠ j) (u : Fin N → ℤ) (f : Fin m → Fin N → ℤ) (φ : (Fin N → ℤ) → ℤ) :
    ∑ t, φ (move i j u f t) = ∑ t, φ (f t) +
      (φ (f i - u) - φ (f i)) + (φ (f j + u) - φ (f j)) := by
  have part (t : Fin m) : φ (move i j u f t) = φ (f t) +
      (if t = i then φ (f i - u) - φ (f i) else 0) +
      (if t = j then φ (f j + u) - φ (f j) else 0) := by
    by_cases hi : t = i
    · subst t
      simp [move,ij]
    by_cases hj : t = j
    · subst t
      simp [move,ij.symm]
    simp [move,hi,hj]
  simp_rw [part]
  simp [sum_add_distrib]

theorem exchange (ij : i ≠ j) (hz : ∀ l, z l = 0 ∨ z l = 1)
    (hf : Partition T z f) (ht : T *ᵥ u = 0)
    (h₁ : W *ᵥ f i - W *ᵥ u ≠ 0) (h₂ : W *ᵥ f j + W *ᵥ u ≠ 0)
    (box : ∀ l, min 0 ((f i - f j) l) ≤ u l ∧ u l ≤ max 0 ((f i - f j) l)) :
    Partition T z (move i j u f) := by
  have sum := (total i j u f).trans hf.total
  have pos (t : Fin m) (l : Fin N) : 0 ≤ move i j u f t l := by
    have hl := box l
    simp only [Pi.sub_apply] at hl
    have hi := hf.binary i l
    have hj := hf.binary j l
    by_cases e : t = i
    · subst t
      simp only [move,ite_true,ite_eq_right ij,add_zero,Pi.sub_apply]
      omega
    by_cases e' : t = j
    · subst t
      simp only [move,ite_eq_right ij.symm,ite_true,sub_zero,Pi.add_apply]
      omega
    simpa [move,e,e'] using (show 0 ≤ f t l by have := hf.binary t l; omega)
  refine ⟨?_,?_,?_,sum⟩
  · intro t l
    have hle : move i j u f t l ≤ z l := by
      rw [← sum,Finset.sum_apply]
      exact single_le_sum (fun t _ ↦ pos t l) (mem_univ t)
    have := pos t l
    have := hz l
    omega
  · intro t
    simp only [move,mulVec_add,mulVec_sub,hf.ker]
    split_ifs <;> simp [ht]
  intro t
  by_cases e : t = i
  · subst t
    intro he
    exact h₁ (by rw [← mulVec_sub,show f i - u = 0 by simpa [move,ij] using he,mulVec_zero])
  by_cases e' : t = j
  · subst t
    intro he
    exact h₂ (by rw [← mulVec_add,show f j + u = 0 by simpa [move,ij.symm] using he,mulVec_zero])
  simpa [move,e,e'] using hf.nonempty t

end GroupOptimization.DeltaModularIP.Shared.Gain.Exchange

/-! # Rounding on two oppositely signed parts

The fractional word has magnitude 1/J on both parts. Its signed gain
is the difference of the two gains divided by J.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Exchange

open Matrix Finset

variable {N h r m L J : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {f : Fin m → Fin N → ℤ} {i j : Fin m} {ε : ℝ} {p : Fin r → ℤ}

def signs (i j t : Fin m) : ℤ := (if t = i then 1 else 0) - (if t = j then 1 else 0)

theorem signs_card (i j : Fin m) :
    (univ.filter (fun t ↦ signs i j t ≠ 0)).card ≤ 2 := by
  have h : univ.filter (fun t ↦ signs i j t ≠ 0) ⊆ {i,j} := by
    intro t ht
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact (mem_filter.mp ht).2 (by simp [signs,hn.1,hn.2])
  exact (card_le_card h).trans (card_le_two ..)

theorem signed_pair (i j : Fin m) (f : Fin m → Fin N → ℤ) :
    SignedUnion f (signs i j) = f i - f j := by
  simp [SignedUnion,signs,sub_smul,ite_smul,sum_sub_distrib]

theorem read_pair (i j : Fin m) (v : Fin m → Fin r → ℤ) (b : ℝ) :
    (∑ t, (b * (signs i j t : ℝ)) • realGain (v t)) =
      b • realGain (v i - v j) := by
  have sub : realGain (v i - v j) = realGain (v i) - realGain (v j) := by
    ext
    simp [realGain]
  simp [sub,signs,mul_sub,sub_smul,smul_sub,mul_ite,ite_smul,sum_sub_distrib]

theorem pair (round : OnParts T W f 2 L ε) (hj : 0 < J)
    (small : 1 / (J : ℝ) ≤ ε)
    (gain : readings W f i - readings W f j = (J : ℤ) • ((L : ℤ) • p)) :
    ∃ u : Fin N → ℤ, T *ᵥ u = 0 ∧ W *ᵥ u = (L : ℤ) • p ∧
      ∀ l, min 0 ((f i - f j) l) ≤ u l ∧ u l ≤ max 0 ((f i - f j) l) := by
  have hs (t) : -1 ≤ signs i j t ∧ signs i j t ≤ 1 := by
    unfold signs
    split_ifs <;> decide
  have he : (∑ t, (1 / (J : ℝ) * (signs i j t : ℝ)) • realGain (readings W f t)) =
      (L : ℝ) • realGain p := by
    rw [read_pair,gain]
    ext
    simp only [realGain,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
  simpa only [signed_pair] using round (signs i j) (fun _ ↦ 1 / (J : ℝ)) p hs (signs_card i j)
    (fun _ ↦ ⟨by positivity,small⟩) he

end GroupOptimization.DeltaModularIP.Shared.Gain.Exchange

end

/-!
# A primitive integral row as the first coordinate

The Bézout functional splits the lattice into the prescribed row and
its complementary kernel. Coordinates of the standard rows in this
basis give the integral inverse matrix.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

open Matrix Module

variable {n : ℕ}

private theorem first_basis (a b : Fin (n+1) → ℤ) (h : b ⬝ᵥ a = 1) :
    ∃ B : Basis (Fin (n+1)) ℤ (Fin (n+1) → ℤ), B 0 = a := by
  let f : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ b ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ _ _
      map_smul' := fun t x ↦ dotProduct_smul _ _ _ }
  let K := LinearMap.ker f
  let g := (LinearMap.toSpanSingleton ℤ _ a).coprod K.subtype
  have fa : f a = 1 := h
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨t, x⟩ hx
      change t • a + x.val = 0 at hx
      have ht := congrArg f hx
      rw [map_add, map_smul, fa, show f x.val = 0 from x.property, map_zero, add_zero,
        smul_eq_mul, mul_one] at ht
      subst t
      rw [zero_smul, zero_add] at hx
      exact Prod.ext rfl (Subtype.ext hx)
    · intro x
      have hx : x - f x • a ∈ K := by
        change f (x - f x • a) = 0
        rw [map_sub, map_smul, fa, smul_eq_mul, mul_one, sub_self]
      exact ⟨(f x, ⟨_, hx⟩), add_sub_cancel _ _⟩
  let B := ((Basis.singleton Unit ℤ).prod (finBasis ℤ K)).map (LinearEquiv.ofBijective g hg)
  let e := B.indexEquiv (Pi.basisFun ℤ _)
  let e' := e.trans (Equiv.swap (e (.inl ())) 0)
  have e0 : e'.symm 0 = .inl () := e'.symm_apply_eq.mpr (by simp [e'])
  refine ⟨B.reindex e', ?_⟩
  rw [Basis.reindex_apply, e0]
  simp [B, Basis.prod_apply, g]

theorem primitive_matrix (a b : Fin (n+1) → ℤ) (h : b ⬝ᵥ a = 1) :
    ∃ U V : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      U * V = 1 ∧ V * U = 1 ∧ U.row 0 = a := by
  obtain ⟨B, hB⟩ := first_basis a b h
  let U := Matrix.of fun i j ↦ B i j
  let V := Matrix.of fun i j ↦ B.repr ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i) j
  have vu : V * U = 1 := by
    ext i j
    have eq := congrFun (B.sum_repr ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i)) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, V, U,
      Matrix.of_apply] using eq
  exact ⟨U, V, mul_eq_one_comm.mp vu, vu, hB⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-!
# Turning a primitive direction into the first coordinate

Right multiplication by the basis matrix takes nonzero integral
functionals to nonzero integral functionals. The integral inverse
transports points of the transformed hull back to the original hull.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

open Matrix

variable {r : ℕ} {U V : Matrix (Fin r) (Fin r) ℤ} {S : Set (Fin r → ℝ)} {D : ℝ}

private theorem wide_turn (uv : U * V = 1) (wide : Wide S D) :
    Wide ((fun x ↦ realMatrix U *ᵥ x) '' S) D := by
  intro c hc
  have nz : c ᵥ* U ≠ 0 := by
    intro e
    apply hc
    have h := congrArg (· ᵥ* V) e
    rwa [vecMul_vecMul, uv, vecMul_one, zero_vecMul] at h
  obtain ⟨x, hx, y, hy, h⟩ := wide _ nz
  refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
  have cast : realGain (c ᵥ* U) = realGain c ᵥ* realMatrix U :=
    funext fun i ↦ (Int.castRingHom ℝ).map_vecMul U c i
  dsimp only
  rw [← mulVec_sub, dotProduct_mulVec, ← cast]
  exact h

private theorem hull_turn (vu : V * U = 1) {z : Fin r → ℤ}
    (hz : realGain z ∈ convexHull ℝ ((fun x ↦ realMatrix U *ᵥ x) '' S)) :
    realGain (V *ᵥ z) ∈ convexHull ℝ S := by
  have cast : realGain (V *ᵥ z) = realMatrix V *ᵥ realGain z :=
    funext fun i ↦ (Int.castRingHom ℝ).map_mulVec V z i
  rw [cast]
  have sub : (fun x ↦ realMatrix U *ᵥ x) '' S ⊆
      (realMatrix V).mulVecLin ⁻¹' convexHull ℝ S := by
    rintro _ ⟨x, hx, rfl⟩
    change realMatrix V *ᵥ (realMatrix U *ᵥ x) ∈ convexHull ℝ S
    have inv : realMatrix V * realMatrix U = 1 := by
      rw [realMatrix, realMatrix, ← Matrix.map_mul, vu]
      simp
    rw [mulVec_mulVec, inv, one_mulVec]
    exact subset_convexHull ℝ S hx
  exact convexHull_min sub ((convex_convexHull ℝ S).linear_preimage _) hz

/-- Use the prescribed primitive direction as the first coordinate. -/
theorem turn {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ} {a b : Fin (n+1) → ℤ}
    (prim : b ⬝ᵥ a = 1) (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, realGain a ⬝ᵥ (x - y) ≤ (3/2 : ℝ) * D) :
    ∃ R : Set (Fin (n+1) → ℝ), (S.Finite → R.Finite) ∧ Wide R D ∧
      (∀ x ∈ R, ∀ y ∈ R, x 0 - y 0 ≤ (3/2 : ℝ) * D) ∧
      ((∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ R) →
        ∃ z : Fin (n+1) → ℤ, realGain z ∈ convexHull ℝ S) := by
  obtain ⟨U, V, uv, vu, rfl⟩ := primitive_matrix a b prim
  refine ⟨_, fun fin ↦ fin.image _, wide_turn uv wide, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := short x hx y hy
    rw [dotProduct_sub] at h
    exact h
  · rintro ⟨z, hz⟩
    exact ⟨V *ᵥ z, hull_turn vu hz⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-!
# Shortening a family without changing its group sum

In a smallest subfamily with the prescribed group sum, no two
nonempty prefixes have the same sum. Otherwise removing their
difference leaves a smaller witness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem short_remainder {G : Type} [AddCommGroup G] [Fintype G] {N m : ℕ}
    (f : Fin m → Fin N → ℤ) (L : (Fin N → ℤ) →+ G) :
    ∃ s : Finset (Fin m), s.card ≤ Fintype.card G ∧ L (∑ j ∈ s, f j) = L (∑ j, f j) := by
  classical
  let total (s : Finset (Fin m)) := L (∑ j ∈ s, f j)
  let candidates := univ.filter (fun s ↦ total s = total univ)
  obtain ⟨s, hs, best⟩ := candidates.exists_min_image Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp hs).2
  refine ⟨s, ?_, eq⟩
  let pref (i : s) := s.filter (· ≤ i.val)
  have sep (i j : s) (lt : i < j) : total (pref i) ≠ total (pref j) := by
    intro same
    have sub : pref i ⊆ pref j := by
      intro k hk
      obtain ⟨h, le⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h, le.trans lt.le⟩
    have rem : pref j \ pref i ⊆ s := sdiff_subset.trans (filter_subset ..)
    have ne : (pref j \ pref i).Nonempty :=
      ⟨j.val, mem_sdiff.mpr ⟨mem_filter.mpr ⟨j.property, le_rfl⟩,
        fun h ↦ lt.not_ge (mem_filter.mp h).2⟩⟩
    apply (card_lt_card (sdiff_ssubset rem ne)).not_ge
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold total at same eq ⊢
    rw [sum_sdiff_eq_sub rem, sum_sdiff_eq_sub sub, map_sub, map_sub, same, sub_self, sub_zero, eq]
  have inj : Function.Injective (total ∘ pref) := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h ↦ sep j i h he.symm)
      (le_of_not_gt fun h ↦ sep i j h he)
  simpa using Fintype.card_le_of_injective _ inj

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Discarding circuits to reach a prescribed modulus

Decompose a binary kernel vector into positive circuits by removing
one circuit at a time. Matching the total residue with a small subfamily
then leaves a binary vector whose gain is zero modulo M.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h r M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem binary_sub {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1)
    {y : Fin N → ℤ} (pos : 0 ≤ y) (le : y ≤ x) :
    ∀ i, (x - y) i = 0 ∨ (x - y) i = 1 := by
  intro i
  have hi : 0 ≤ y i := pos i
  have bound : y i ≤ x i := le i
  have bit := bin i
  rw [Pi.sub_apply]
  omega

theorem circuit_partition (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1) (ht : T *ᵥ x = 0) :
    ∃ m : ℕ, ∃ f : Fin m → Fin N → ℤ,
      (∀ j, PositiveCircuit T univ (f j)) ∧ (∑ j, f j) = x := by
  induction hn : (∑ i, x i).toNat using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases nz : x = 0
    · exact ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp [nz]⟩
    have word : PositiveWord T univ x := ⟨fun i hi ↦ (hi (mem_univ i)).elim, bin, ht, nz⟩
    obtain ⟨y, hy, le⟩ := positive_subcircuit tu full word
    have pos : 0 ≤ y := fun i ↦ (hy.1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
    have ker : T *ᵥ (x - y) = 0 := by rw [mulVec_sub, ht, hy.1.2.2.1, sub_zero]
    have smaller : (∑ i, (x - y) i).toNat < n := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hy.1.2.2.2
      have sum : 0 < ∑ i, y i :=
        sum_pos' (fun i _ ↦ pos i) ⟨j, mem_univ j, lt_of_le_of_ne (pos j) (Ne.symm hj)⟩
      have lim : ∑ i, y i ≤ ∑ i, x i := sum_le_sum fun i _ ↦ le i
      simp only [Pi.sub_apply, sum_sub_distrib]
      omega
    obtain ⟨m, f, circ, total⟩ := ih _ smaller (binary_sub bin pos le) ker rfl
    refine ⟨m + 1, Fin.cons y f, ?_, by simp [Fin.sum_univ_succ, total]⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa using hy
    | succ j => simpa using circ j

theorem discard_circuits (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    {x : Fin N → ℤ} (bin : ∀ i, x i = 0 ∨ x i = 1) (ht : T *ᵥ x = 0)
    (W : Matrix (Fin r) (Fin N) ℤ) (hM : 0 < M) :
    ∃ (z : Fin N → ℤ) (m : ℕ) (f : Fin m → Fin N → ℤ) (s : Finset (Fin m)),
      (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧ (∀ i, (M : ℤ) ∣ (W *ᵥ z) i) ∧
        s.card ≤ M^r ∧ (∀ j, PositiveCircuit T univ (f j)) ∧ z = x - ∑ j ∈ s, f j := by
  obtain ⟨m, f, circ, total⟩ := circuit_partition tu full bin ht
  have : NeZero M := ⟨hM.ne'⟩
  let L : (Fin N → ℤ) →+ (Fin r → ZMod M) :=
    { toFun := fun y i ↦ ((W *ᵥ y) i : ZMod M)
      map_zero' := by ext; simp
      map_add' := by intro y z; ext; simp [mulVec_add] }
  obtain ⟨s, size, res⟩ := short_remainder f L
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at size
  rw [total] at res
  refine ⟨x - ∑ j ∈ s, f j, m, f, s, ?_, ?_, ?_, size, circ, rfl⟩
  · have pos (j) : 0 ≤ f j :=
      fun i ↦ ((circ j).1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
    exact binary_sub bin (sum_nonneg fun j _ ↦ pos j)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun j _ _ ↦ pos j).trans_eq total)
  · rw [mulVec_sub, mulVec_sum, ht, sum_eq_zero (fun j _ ↦ (circ j).1.2.2.1), sub_zero]
  · have hz : L (x - ∑ j ∈ s, f j) = 0 := by rw [map_sub, res, sub_self]
    exact fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (congrFun hz i)

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Bounding traces of binary words by a packing limit

Every part of a positive circuit partition is supported on the
original word. The packing limit therefore bounds the number of
parts, and each lifted part contributes at most one in absolute value.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F : Finset (Fin N)}

private theorem partition_bound (lim : PackLimit T F k) {x : Fin N → ℤ}
    (onF : On F x) (bin : ∀ i, x i = 0 ∨ x i = 1) {m : ℕ} {f : Fin m → Fin N → ℤ}
    (circ : ∀ j, PositiveCircuit T univ (f j)) (total : ∑ j, f j = x) : m ≤ k := by
  have sum (i) : ∑ j, f j i = x i := by rw [← Finset.sum_apply, total]
  have pos (j i) : 0 ≤ f j i :=
    ((circ j).1.2.1 i).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
  apply lim m f
  · intro j
    refine ⟨?_, (circ j).1.2⟩
    intro i hi
    have le : f j i ≤ ∑ a, f a i := single_le_sum (fun a _ ↦ pos a i) (mem_univ j)
    exact le_antisymm (le.trans_eq ((sum i).trans (onF i hi))) (pos j i)
  · intro i
    rw [sum i]
    exact (bin i).elim (fun e ↦ e.trans_le zero_le_one) Eq.le

/-- Any lift of a binary word on F is bounded coordinatewise by the
maximum allowed number of pairwise disjoint positive words on F. -/
theorem Coupled.word_bound (c : Coupled T E π) (tu : T.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ T).row) (lim : PackLimit T F k) {x : Fin N → ℤ}
    (onF : On F x) (bin : ∀ i, x i = 0 ∨ x i = 1) (ker : T *ᵥ x = 0)
    {y : Fin n → ℝ} (hy : realMatrix E *ᵥ y = 0) (proj : y ∘ π = realGain x) :
    ∀ i, |y i| ≤ (k : ℝ) := by
  obtain ⟨m, f, circ, total⟩ := circuit_partition tu full bin ker
  have size := partition_bound lim onF bin circ total
  choose g hg lift small using fun j ↦ c.circuit (circ j)
  have eq : y = ∑ j, g j := by
    apply sub_eq_zero.mp
    apply c.faithful
    · rw [mulVec_sub, hy, mulVec_sum, sum_eq_zero (fun j _ ↦ hg j), sub_zero]
    · change y ∘ π - (∑ j, g j) ∘ π = 0
      rw [sub_eq_zero, proj, ← total]
      funext i
      have hi (j) : g j (π i) = (f j i : ℝ) := congrFun (lift j) i
      simp only [realGain, Function.comp_apply, Finset.sum_apply, hi, Int.cast_sum]
  intro i
  rw [eq, Finset.sum_apply]
  calc
    _ ≤ ∑ j, |g j i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := sum_le_sum fun j _ ↦ small j i
    _ = (m : ℝ) := by simp
    _ ≤ (k : ℝ) := by exact_mod_cast size

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# Rounding only once in the whole lifted system

A fractional point over the original unit box can be rounded in all
coordinates within distance strictly less than one. The projection is
a word on the same support and hence a sum of at most k circuits.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem traceBound :
    open scoped Classical in
    ∀ {N h n e k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
      (π : Fin N → Fin n) (F : Finset (Fin N)),
      Coupled T E π → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      PackLimit T F k → ∀ y : Fin n → ℝ,
      realMatrix E *ᵥ y = 0 → On F (y ∘ π) →
      (∀ i, 0 ≤ y (π i) ∧ y (π i) ≤ 1) → ∀ j, |y j| < (k : ℝ) + 1 := by
  intro N h n e k T E π F c tu full lim y hy onF box
  obtain ⟨z,hz,close⟩ := round_kernel c.tu c.full y hy
  have ker : realMatrix E *ᵥ realGain z = 0 := by
    rw [real_image,hz]
    ext
    simp [realGain]
  have proj := c.down _ ker
  change realMatrix T *ᵥ realGain (z ∘ π) = 0 at proj
  rw [real_image] at proj
  have kt : T *ᵥ (z ∘ π) = 0 := by simpa [realGain,funext_iff] using proj
  have bin (i) : z (π i) = 0 ∨ z (π i) = 1 := by
    have h := abs_lt.mp (close (π i))
    have lo : -1 < z (π i) := by exact_mod_cast (show -1 < (z (π i) : ℝ) by linarith [(box i).1])
    have hi : z (π i) < 2 := by exact_mod_cast (show (z (π i) : ℝ) < 2 by linarith [(box i).2])
    omega
  have support : On F (z ∘ π) := by
    intro i hi
    refine (bin i).resolve_right (fun e ↦ ?_)
    have h : y (π i) = 0 := onF i hi
    simpa [e,h] using close (π i)
  have bound := c.word_bound tu full lim support bin kt ker rfl
  intro j
  have h : |(z j : ℝ)| ≤ k := bound j
  linarith [abs_sub_abs_le_abs_sub (y j) (z j : ℝ),close j]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Filtering a fractional packing by the sign of a trace coordinate -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F : Finset (Fin N)}
  {ι : Type} [Fintype ι] {f : ι → Fin N → ℤ} {g : ι → Fin n → ℝ} {w : ι → ℝ}

private theorem weighted_trace (c : Coupled T E π)
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row)
    (lim : PackLimit T F k) (circ : ∀ i, PositiveCircuit T F (f i))
    (ker : ∀ i, realMatrix E *ᵥ g i = 0) (proj : ∀ i, g i ∘ π = realGain (f i))
    (cap : ∀ j, ∑ i, w i * (f i j : ℝ) ≤ 1)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ w i) (j : Fin n) :
    |∑ i, v i * g i j| < (k : ℝ) + 1 := by
  let y := ∑ i, v i • g i
  have entry (a) : y a = ∑ i, v i * g i a := by simp [y]
  have reading (a) : y (π a) = ∑ i, v i * (f i a : ℝ) := by
    rw [entry]
    exact sum_congr rfl fun i _ ↦ congrArg (v i * ·) (congrFun (proj i) a)
  rw [← entry]
  apply traceBound _ _ _ _ c tu full lim
  · simp [y,mulVec_sum,mulVec_smul,ker]
  · intro a ha
    change y (π a) = 0
    rw [reading]
    exact sum_eq_zero fun i _ ↦ by simp [(circ i).1.1 a ha]
  intro a
  rw [reading]
  have pos (i) : 0 ≤ (f i a : ℝ) := by
    rcases (circ i).1.2.1 a with e|e <;> simp [e]
  exact ⟨sum_nonneg (fun i _ ↦ mul_nonneg (hv i).1 (pos i)),
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i).2 (pos i)).trans (cap a)⟩

theorem tracePacking :
    open scoped Classical in
    ∀ {N h n e k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
      (π : Fin N → Fin n) (F : Finset (Fin N)),
      Coupled T E π → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      PackLimit T F k → ∀ {ι : Type} [Fintype ι]
      (f : ι → Fin N → ℤ) (g : ι → Fin n → ℝ) (w : ι → ℝ),
      (∀ i, PositiveCircuit T F (f i)) → (∀ i, realMatrix E *ᵥ g i = 0) →
      (∀ i, g i ∘ π = realGain (f i)) → (∀ i, 0 ≤ w i) →
      (∀ j, ∑ i, w i * (f i j : ℝ) ≤ 1) →
      ∀ j, (∑ i, if g i j = 0 then 0 else w i) < 2 * ((k : ℝ) + 1) := by
  intro N h n e k T E π F c tu full lim ι _ f g w circ ker proj nn cap j
  let u i := if 0 < g i j then w i else 0
  let v i := if g i j < 0 then w i else 0
  have plus := weighted_trace c tu full lim circ ker proj cap u
    (fun i ↦ by unfold u; split <;> simp [nn i]) j
  have minus := weighted_trace c tu full lim circ ker proj cap v
    (fun i ↦ by unfold v; split <;> simp [nn i]) j
  have step (i) : (if g i j = 0 then (0 : ℝ) else w i) = u i * g i j - v i * g i j := by
    rcases c.unit_lift (circ i) (ker i) (proj i) j with e|e
    · simp [e,u,v]
    rcases le_total 0 (g i j) with h|h
    · rw [abs_of_nonneg h] at e
      norm_num [u,v,e]
    rw [abs_of_nonpos h] at e
    have h' : g i j = -1 := by linarith
    norm_num [u,v,h']
  rw [sum_congr rfl (fun i _ ↦ step i),sum_sub_distrib]
  linarith [(abs_lt.mp plus).2,(abs_lt.mp minus).1]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Finding a residue-zero centre with bounded traces

Round in the coupled kernel so the error is bounded on the auxiliary
coordinates too. Discarding circuits to correct the residue increases
the bound by at most one per discarded circuit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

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
theorem traceCenter :
    ∀ {N h n e r d M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n) (W : Matrix (Fin r) (Fin N) ℤ),
      0 < M → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      Coupled T E π → (∃ y, InFace T univ d y) →
      ∃ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧
        (∀ i, (M : ℤ) ∣ (W *ᵥ z) i) ∧ Near T E π z d (M^r) := by
  intro N h n e r d M T E π W hM tu full c face
  obtain ⟨y, hy⟩ := face
  obtain ⟨a, bin, ker, near⟩ := round_face c hy
  obtain ⟨z, m, f, s, bz, hz, res, size, circ, eq⟩ := discard_circuits tu full bin ker W hM
  refine ⟨z, bz, hz, res, ?_⟩
  rw [eq]
  exact near_sub c near circ size

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # An integral slice through a wide finite hull

Take the floor of the midpoint of the first-coordinate range. Mix each
point with a point on the segment joining the two extrema, keeping one
quarter of the original point. This fixes the first coordinate and
preserves differences modulo the direction of that segment.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

open Matrix

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)}

private theorem ends (fin : S.Finite) (wide : Wide S 4) :
    ∃ l ∈ S, ∃ u ∈ S, 4 ≤ u 0 - l 0 ∧ ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0 := by
  classical
  let a : Fin (n+1) → ℤ := Pi.single 0 1
  have ha : a ≠ 0 := fun e ↦ by simpa [a] using congrFun e 0
  obtain ⟨v, hv, w, hw, hd⟩ := wide a ha
  have eq : realGain a = Pi.single 0 (1 : ℝ) := by
    funext i
    by_cases h : i = 0 <;> simp [realGain, a, h]
  rw [eq, single_dotProduct, one_mul, Pi.sub_apply] at hd
  have ne : fin.toFinset.Nonempty := ⟨v, fin.mem_toFinset.mpr hv⟩
  obtain ⟨l, hl, low⟩ := fin.toFinset.exists_min_image (fun x ↦ x 0) ne
  obtain ⟨u, hu, top⟩ := fin.toFinset.exists_max_image (fun x ↦ x 0) ne
  refine ⟨l, fin.mem_toFinset.mp hl, u, fin.mem_toFinset.mp hu, ?_, fun x hx ↦
    ⟨low x (fin.mem_toFinset.mpr hx), top x (fin.mem_toFinset.mpr hx)⟩⟩
  exact hd.trans (sub_le_sub (top v (fin.mem_toFinset.mpr hv)) (low w (fin.mem_toFinset.mpr hw)))

private theorem along {l u : Fin (n+1) → ℝ} (hl : l ∈ S) (hu : u ∈ S)
    {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : a ≤ d) :
    l + a • (d⁻¹ • (u - l)) ∈ convexHull ℝ S := by
  have eq : l + a • (d⁻¹ • (u - l)) = (1 - a / d) • l + (a / d) • u := by
    rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
    abel
  rw [eq]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S hl) (subset_convexHull ℝ S hu)
    (sub_nonneg.mpr ((div_le_one hd).mpr hb)) (div_nonneg ha hd.le) (sub_add_cancel _ _)

theorem slice (fin : S.Finite) (wide : Wide S 4) :
    ∃ (t : ℤ) (e : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ),
      (∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x - p y = (1/4 : ℝ) • (x - y - (x 0 - y 0) • e) := by
  obtain ⟨l, hl, u, hu, width, bounds⟩ := ends fin wide
  let d := u 0 - l 0
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) width
  let e := d⁻¹ • (u - l)
  have he : e 0 = 1 := inv_mul_cancel₀ hd.ne'
  let t := ⌊(l 0 + u 0) / 2⌋
  let a (x : Fin (n+1) → ℝ) := (4 * (t : ℝ) - x 0) / 3 - l 0
  let p (x : Fin (n+1) → ℝ) := (1/4 : ℝ) • x + (3/4 : ℝ) • (l + a x • e)
  refine ⟨t, e, p, ?_, ?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := bounds x hx
    have ha : 0 ≤ a x := by
      unfold a t
      linarith [Int.lt_floor_add_one ((l 0 + u 0) / 2)]
    have hb : a x ≤ d := by
      unfold a d t
      linarith [Int.floor_le ((l 0 + u 0) / 2)]
    refine ⟨convex_convexHull ℝ S (subset_convexHull ℝ S hx) (along hl hu hd ha hb)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    simp only [p, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    ring
  · intro x _ y _
    funext i
    simp only [p, a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-! # Lifting a lattice point from the projection of an integral slice -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-- Reinserting the common first coordinate is affine, so the preimage
of the original hull contains the hull of the projected points. -/
theorem slice_pull {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {t : ℤ}
    {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (hp : ∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) {z : Fin n → ℤ}
    (hz : realGain z ∈ convexHull ℝ ((fun x ↦ p x ∘ Fin.succ) '' S)) :
    ∃ u : Fin (n+1) → ℤ, realGain u ∈ convexHull ℝ S := by
  let f : (Fin n → ℝ) → Fin (n+1) → ℝ := fun y ↦ Fin.cons (t : ℝ) y
  have sub : (fun x ↦ p x ∘ Fin.succ) '' S ⊆ f ⁻¹' convexHull ℝ S := by
    rintro _ ⟨x, hx, rfl⟩
    have eq : f (p x ∘ Fin.succ) = p x := by
      funext i
      cases i using Fin.cases with
      | zero => exact (hp x hx).2.symm
      | succ i => simp [f]
    rw [Set.mem_preimage, eq]
    exact (hp x hx).1
  have cv : Convex ℝ (f ⁻¹' convexHull ℝ S) := by
    intro x hx y hy a b ha hb hab
    have eq : f (a • x + b • y) = a • f x + b • f y := by
      funext i
      cases i using Fin.cases with
      | zero => simp [f, ← add_mul, hab]
      | succ i => simp [f]
    rw [Set.mem_preimage, eq]
    exact convex_convexHull ℝ S hx hy ha hb hab
  have eq : realGain (Fin.cons t z) = f (realGain z) := by
    funext i
    cases i using Fin.cases <;> simp [realGain, f]
  exact ⟨Fin.cons t z, eq.symm ▸ (show f (realGain z) ∈ convexHull ℝ S from
    convexHull_min sub cv hz)⟩

end GroupOptimization.DeltaModularIP.Shared.Gain.Flat

/-! # Testing a linear objective on mixtures of cube corners -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain.ResidualDual

open Matrix Finset

variable {N h : ℕ}

def corner (b : Fin N → Bool) (i : Fin N) : ℤ := if b i then 1 else -1

private theorem mean_row (w : (Fin N → Bool) → ℝ) (c : Fin N → ℤ) :
    realGain c ⬝ᵥ (∑ b, w b • realGain (corner b)) =
      ∑ b, w b * ((c ⬝ᵥ corner b : ℤ) : ℝ) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, realGain, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

private theorem mean_box (w : (Fin N → Bool) → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hs : ∑ b, w b = 1) (i : Fin N) :
    |(∑ b, w b • realGain (corner b)) i| ≤ 1 := by
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) hs
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hw b), realGain, corner]
  split <;> simp

/-- The negative of a centered mixture is a feasible kernel point.
Its upper bound yields the lower bound required by dual pricing. -/
theorem mixture {T : Matrix (Fin h) (Fin N) ℤ} (c : Fin N → ℤ) (K : ℕ)
    (small : ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
      realGain c ⬝ᵥ x ≤ (K : ℝ))
    (w : (Fin N → Bool) → ℝ) (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1)
    (ht : ∀ j, ∑ b, w b * ((T *ᵥ corner b) j : ℝ) = ((0 : Fin h → ℤ) j : ℝ)) :
    ((-(K : ℤ) : ℤ) : ℝ) ≤ ∑ b, w b * ((c ⬝ᵥ corner b : ℤ) : ℝ) := by
  let x := ∑ b, w b • realGain (corner b)
  have hx : realMatrix T *ᵥ x = 0 := by
    funext j
    change realGain (T j) ⬝ᵥ x = 0
    unfold x
    rw [mean_row]
    simpa only [Pi.zero_apply, Int.cast_zero, Matrix.mulVec] using ht j
  have h := small (-x) (fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact mean_box w hw hs i)
    (by rw [mulVec_neg, hx, neg_zero])
  unfold x at h
  rw [dotProduct_neg, mean_row] at h
  rw [Int.cast_neg, Int.cast_natCast]
  exact neg_le.mp h

end GroupOptimization.DeltaModularIP.Shared.Gain.ResidualDual

/-! # A rational row approximation from bounded kernel support

Price the corners of the cube with their T-images as gains. Testing the
dual inequalities on the signs of the residual gives its ℓ¹ bound.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix ResidualDual

variable {N h : ℕ}

private theorem residual_corner (v : Fin N → ℚ) :
    ∃ b : Fin N → Bool, v ⬝ᵥ (fun i ↦ (corner b i : ℚ)) = ∑ i, |v i| := by
  refine ⟨fun i ↦ decide (0 ≤ v i), Finset.sum_congr rfl fun i _ ↦ ?_⟩
  by_cases hi : 0 ≤ v i
  · simp [corner, hi, abs_of_nonneg hi]
  · simp [corner, hi, abs_of_neg (lt_of_not_ge hi)]

theorem residual_dual {T : Matrix (Fin h) (Fin N) ℤ} (c : Fin N → ℤ) (K : ℕ)
    (small : ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
      realGain c ⬝ᵥ x ≤ (K : ℝ)) :
    ∃ p : Fin h → ℚ, (∑ i, |(c i : ℚ) - (p ᵥ* overQ T) i|) ≤ (K : ℚ) := by
  obtain ⟨p, hp⟩ := DualPrice.exists_price (v := fun b ↦ T *ᵥ corner b)
    (c := fun b ↦ c ⬝ᵥ corner b) (t := 0) (V := -(K : ℤ)) (mixture c K small)
  let q := fun i ↦ (c i : ℚ)
  obtain ⟨b, hb⟩ := residual_corner (p ᵥ* overQ T - q)
  let u := fun i ↦ (corner b i : ℚ)
  have ht : overQ T *ᵥ u = fun j ↦ ((T *ᵥ corner b) j : ℚ) :=
    funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec T (corner b) j).symm
  have hc : q ⬝ᵥ u = ((c ⬝ᵥ corner b : ℤ) : ℚ) := by
    simp [q, u, dotProduct]
  have bound : -(K : ℚ) + p ⬝ᵥ (overQ T *ᵥ u) ≤ q ⬝ᵥ u := by
    rw [ht, hc]
    simpa only [Pi.zero_apply, Int.cast_zero, sub_zero, Int.cast_neg,
      Int.cast_natCast, dotProduct] using hp b
  rw [dotProduct_mulVec] at bound
  refine ⟨p, ?_⟩
  calc
    _ = ∑ i, |(p ᵥ* overQ T - q) i| := Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    _ = (p ᵥ* overQ T - q) ⬝ᵥ u := hb.symm
    _ ≤ (K : ℚ) := by rw [sub_dotProduct]; linarith

end GroupOptimization.DeltaModularIP.Shared.Gain

/-!
# An integral residual supported on few columns

Use the dual TU row space to describe the coset of the price row.
Absolute-value minimization there gives an integral vector, even
when the original set of equation rows is dependent.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Cap Finset

private theorem rational_cast {N t : ℕ} (A : Matrix (Fin t) (Fin N) ℤ)
    (q : Fin N → ℚ) :
    realMatrix A *ᵥ (fun i ↦ (q i : ℝ)) = (fun j ↦ ((overQ A *ᵥ q) j : ℝ)) := by
  ext j
  simp [realMatrix,overQ,mulVec,dotProduct]

theorem sparseResidual :
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
      ∀ (c : Fin N → ℤ) (K : ℕ),
        (∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
          realGain c ⬝ᵥ x ≤ (K : ℝ)) →
        ∃ z : Fin N → ℤ, (univ.filter (fun i ↦ z i ≠ 0)).card ≤ K ∧
          (fun i ↦ ((c i - z i : ℤ) : ℚ)) ∈ Cap.rowSpace T := by
  intro N h T tu c K small
  obtain ⟨p,bound⟩ := residual_dual c K small
  obtain ⟨t,A,_,ha,uta,_⟩ := Saturation.exists_tu_presentation_of_atMost_one
    (atMost_dual_iff.mpr (Binary.tu_lift tu).1)
  have dual (q : Fin N → ℚ) : q ∈ rowSpace T ↔ overQ A *ᵥ q = 0 := by
    have eq : rowSpace T = Binary.dual (rowSpace A) := by rw [ha.2,Binary.dual_dual]
    rw [eq,dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
    rfl
  have mem : p ᵥ* overQ T ∈ rowSpace T := by
    rw [rowSpace_eq_range]
    exact ⟨p,by rw [mulVecLin_apply,mulVec_transpose]; rfl⟩
  let q := (fun i ↦ (c i : ℚ)) - p ᵥ* overQ T
  have image : overQ A *ᵥ q = (fun j ↦ ((A *ᵥ c) j : ℚ)) := by
    unfold q
    rw [mulVec_sub,(dual _).mp mem,sub_zero]
    exact funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec A c j).symm
  have cast : realMatrix A *ᵥ (fun i ↦ (q i : ℝ)) = (fun j ↦ ((A *ᵥ c) j : ℝ)) := by
    rw [rational_cast,image]
    simp
  obtain ⟨y,he,_,cost,den⟩ := absolute_preimage (MaxMinors.of_tu uta ha.1)
    _ (fun _ ↦ 1) (A *ᵥ c) (fun _ ↦ zero_le_one) cast
  simp only [Nat.factorial_one,Nat.cast_one,one_mul] at den cost
  choose z hz using den
  refine ⟨z,support_card z ?_,(dual _).mpr ?_⟩
  · have s : (∑ i, |q i|) ≤ (K : ℚ) := bound
    simp_rw [← hz]
    exact cost.trans (by exact_mod_cast s)
  · have eq : A *ᵥ z = A *ᵥ c := by
      funext i
      apply Int.cast_injective (α := ℝ)
      refine ((Int.castRingHom ℝ).map_mulVec A z i).trans ?_
      exact (congrFun (congrArg (realMatrix A *ᵥ ·) (funext hz).symm) i).trans (congrFun he i)
    change overQ A *ᵥ (fun i ↦ ((c - z) i : ℚ)) = 0
    have castDiff : overQ A *ᵥ (fun i ↦ ((c - z) i : ℚ)) =
        (fun j ↦ ((A *ᵥ (c-z)) j : ℚ)) :=
      funext fun j ↦ ((Int.castRingHom ℚ).map_mulVec A (c-z) j).symm
    rw [castDiff,mulVec_sub,eq,sub_self]
    ext
    simp

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Reading and restoring the retained coordinates of a lift -/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

variable {N : ℕ} {J : Type} {F : Finset (Fin N)}

/-- The discarded coordinates have zero contribution to every row. -/
private theorem restrict_mul {K : Type} [Semiring K] (A : Matrix J (Fin N) K)
    {x : Fin N → K} (hx : On F x) :
    A.submatrix id (F.orderEmbOfFin rfl) *ᵥ (x ∘ F.orderEmbOfFin rfl) = A *ᵥ x := by
  funext j
  change (∑ i, A j (F.orderEmbOfFin rfl i) * x (F.orderEmbOfFin rfl i)) =
    ∑ i, A j i * x i
  calc
    _ = ∑ i ∈ F, A j i * x i := by
      refine sum_bij (fun i _ ↦ F.orderEmbOfFin rfl i)
        (fun i _ ↦ F.orderEmbOfFin_mem rfl i)
        (fun _ _ _ _ he ↦ (F.orderEmbOfFin rfl).injective he) ?_ (fun _ _ ↦ rfl)
      intro i hi
      have hm : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k, mem_univ _, rfl⟩
    _ = _ := sum_subset (subset_univ F) fun i _ hi ↦ mul_eq_zero_of_right _ (hx i hi)

theorem restrict_real (A : Matrix J (Fin N) ℤ) {x : Fin N → ℝ} (hx : On F x) :
    realMatrix (restrictCols F A) *ᵥ (x ∘ F.orderEmbOfFin rfl) = realMatrix A *ᵥ x :=
  restrict_mul (realMatrix A) hx

theorem restrict_int (A : Matrix J (Fin N) ℤ) {x : Fin N → ℤ} (hx : On F x) :
    restrictCols F A *ᵥ (x ∘ F.orderEmbOfFin rfl) = A *ᵥ x :=
  restrict_mul A hx

/-- Invert the order of the retained coordinates and pad by zero elsewhere. -/
theorem pad_word (F : Finset (Fin N)) (y : Fin F.card → ℤ)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ∃ z : Fin N → ℤ, On F z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧ z ∘ F.orderEmbOfFin rfl = y := by
  let e := F.orderIsoOfFin rfl
  let z := fun i ↦ if h : i ∈ F then y (e.symm ⟨i, h⟩) else 0
  refine ⟨z, fun i hi ↦ by simp [z, hi], ?_, ?_⟩
  · intro i
    unfold z
    split
    · exact hy _
    · exact .inl rfl
  funext i
  change z (e i).val = y i
  simp [z, (e i).property]

end GroupOptimization.DeltaModularIP.Shared.Gain

/-! # Rounding after deletion and rank loss

Delete the prescribed set in the real box. Divide all remaining
readings by the requested modulus, clear d! on that support, then
apply the compressed solver and extend the answer by zeros.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Gain

open Matrix Finset

theorem Rounds.support {N h r a d L : ℕ} {ε : ℝ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {F : Finset (Fin N)}
    (solve : Rounds a (roundCap a d) ε L) (hL : 0 < L) (s : BoundedStack T W d)
    (rank : gainRank T W F ≤ a) (x : Fin N → ℝ) (p : Fin r → ℤ) (hx : On F x)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ ε) (ht : realMatrix T *ᵥ x = 0)
    (hw : realMatrix W *ᵥ x = ((L * d.factorial : ℕ) : ℝ) • realGain p) :
    ∃ y : Fin N → ℤ, On F y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧
      W *ᵥ y = ((L * d.factorial : ℕ) : ℤ) • p := by
  obtain ⟨z,hz,zt,zw⟩ := s.divide hL hx ht hw
  let π := F.orderEmbOfFin rfl
  have eq : realMatrix W *ᵥ x = (L : ℝ) • realGain (W *ᵥ z) := by
    rw [hw,zw,Nat.cast_mul,mul_smul]
    ext
    simp [realGain]
  obtain ⟨y,hy,yt,yw⟩ := solve.transfer (s.tu.submatrix id π) (s.restricted_cap F)
    rank (x ∘ π) (z ∘ π) (fun i ↦ box (π i)) ((restrict_real T hx).trans ht)
    ((restrict_int T hz).trans zt)
    (by rw [restrict_real W hx,restrict_int W hz]; exact eq)
  obtain ⟨v,hv,bv,ev⟩ := pad_word F y hy
  refine ⟨v,hv,bv,?_,?_⟩
  · rw [← restrict_int T hv,ev]
    exact yt
  rw [← restrict_int W hv,ev,yw,restrict_int W hz,zw,Nat.cast_mul,mul_smul]

theorem thinReduction :
    open Module in
    ∀ a d c, SmallLift a (roundCap a d) → ThinLift a d c := by
  intro a d c lift
  obtain ⟨ε,L,hε,hL,solve⟩ := lift
  obtain ⟨δ,hδ,del⟩ := smallDeletion d c ε hε
  refine ⟨δ,L * d.factorial,hδ,Nat.mul_pos hL (Nat.factorial_pos d),?_⟩
  intro N h r T W s F S hc rank x p hx box ht hw
  obtain ⟨y,hy,by',eq⟩ := del _ s.minors F S hc x _ hx box (stacked_reading ht hw)
  obtain ⟨yt,yw⟩ := split_reading eq
  exact Rounds.support solve hL s rank y p hy by' yt yw

theorem smallLift_zero (d : ℕ) : SmallLift 0 d := by
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro N h r T W hr s x p hx ht hw
  obtain rfl := Nat.eq_zero_of_le_zero hr
  exact ⟨0,fun _ ↦ Or.inl rfl,mulVec_zero _,funext fun i ↦ Fin.elim0 i⟩

end GroupOptimization.DeltaModularIP.Shared.Gain
