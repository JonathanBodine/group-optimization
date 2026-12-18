import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegerSummands

/-!
# Enforcing an additional equation in a signed box

First price the equations of the initial TU kernel over the rationals.
Rounding the price and the residual together gives an integral residual.
The positive coordinates of this residual give a set of bounded weight.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Stages
open Polyhedra Matrix Finset IP
open scoped Classical

variable {p n : ℕ} {T : Mat ℤ p n} {w h : Vec ℤ n} {L : ℤ}

def Box (T : Mat ℤ p n) (h : Vec ℤ n) (x : Vec ℚ n) :=
  T.map (Int.castRingHom ℚ) *ᵥ x = intVec ℚ 0 ∧
  (∀ i, ((min 0 (h i) : ℤ) : ℚ) ≤ x i) ∧ (∀ i, x i ≤ ((max 0 (h i) : ℤ) : ℚ))

theorem rational_bound (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → w ⬝ᵥ z ≤ L)
    {x : Vec ℚ n} (hx : Box T h x) : intVec ℚ w ⬝ᵥ x ≤ L := by
  obtain ⟨z,hz,he,hc⟩ := Ports.Kernel.box_cost tu (fun i ↦ min 0 (h i)) (fun i ↦ max 0 (h i))
    0 (-intVec ℚ w) x hx.1 (fun j ↦ ⟨hx.2.1 j,hx.2.2 j⟩)
  simp only [neg_dotProduct,neg_le_neg_iff] at he
  refine he.trans ?_
  change intVec ℚ w ⬝ᵥ intVec ℚ z ≤ L
  simpa [intVec, dotProduct] using (Int.cast_le (R := ℚ)).mpr (hb z hz hc)

theorem box_finite (h : Vec ℤ n) : {z | Ports.Within z h}.Finite :=
  Set.Finite.pi' fun i ↦ Set.finite_Icc (min 0 (h i)) (max 0 (h i))

/-- The Farkas multiplier is an unnormalized distribution on the box.
The zero multiplier causes no exception. -/
theorem weighted_gain (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → w ⬝ᵥ z ≤ L)
    {ι : Type} [Fintype ι] (x : ι → Vec ℤ n) (hx : ∀ i, Ports.Within (x i) h)
    (a : ι → ℚ) (ha : 0 ≤ a)
    (he : (∑ i, a i • (T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ (x i))) = 0) :
    (∑ i, a i * (intVec ℚ w ⬝ᵥ intVec ℚ (x i))) ≤ (∑ i, a i) * L := by
  let m := ∑ i, a i
  have hl : 0 ≤ m := sum_nonneg fun i _ ↦ ha i
  rcases hl.eq_or_lt with hz | hm
  · have h0 : a = 0 := funext fun i ↦ (sum_eq_zero_iff_of_nonneg
      (s := univ) (fun j _ ↦ ha j)).mp hz.symm i (mem_univ i)
    simp [h0]
  let y := ∑ i, a i • intVec ℚ (x i)
  have hy : Box T h (m⁻¹ • y) := by
    refine ⟨?_, ?_, ?_⟩
    · change (T.map (Int.castRingHom ℚ)).mulVecLin (m⁻¹ • y) = intVec ℚ 0
      unfold y
      rw [map_smul, map_sum]
      simp_rw [map_smul, mulVecLin_apply]
      rw [he, smul_zero]
      ext
      simp [intVec]
    · intro j
      change (↑(min 0 (h j)) : ℚ) ≤ m⁻¹ * y j
      rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
      unfold m y
      rw [sum_mul, Finset.sum_apply]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hx i j).1) (ha i)
    · intro j
      change m⁻¹ * y j ≤ (↑(max 0 (h j)) : ℚ)
      rw [← div_eq_inv_mul, div_le_iff₀ hm, mul_comm (↑(max 0 (h j)) : ℚ)]
      unfold m y
      rw [sum_mul, Finset.sum_apply]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hx i j).2) (ha i)
  have h := rational_bound tu hb hy
  rw [dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hm, mul_comm (L : ℚ)] at h
  simpa only [m, y, dotProduct_sum, dotProduct_smul, smul_eq_mul] using h

theorem price (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → w ⬝ᵥ z ≤ L) :
    ∃ v : Vec ℚ p, ∀ z, Ports.Within z h →
      (intVec ℚ w - (T.map (Int.castRingHom ℚ))ᵀ *ᵥ v) ⬝ᵥ intVec ℚ z ≤ L := by
  classical
  let B := {z | Ports.Within z h}
  let _ : Fintype B := (box_finite h).fintype
  let A : Matrix B (Fin p) ℚ := fun z ↦ -(T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ z.1)
  let b : B → ℚ := fun z ↦ L - intVec ℚ w ⬝ᵥ intVec ℚ z.1
  have hh (a : B → ℚ) (ha : 0 ≤ a) (he : a ᵥ* A = 0) : 0 ≤ a ⬝ᵥ b := by
    have ht := weighted_gain tu hb (fun z : B ↦ z.1) (fun z ↦ z.2) a ha
    have he' : (∑ i : B, a i • (T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ i.1)) = 0 := by
      ext j
      simpa [A, vecMul, dotProduct, Finset.sum_apply] using congrFun he j
    rw [dotProduct]
    simp only [b, mul_sub, sum_sub_distrib, ← sum_mul]
    exact sub_nonneg.mpr (ht he')
  obtain ⟨v, hv⟩ := (Matrix.exists_mulVec_le_iff A b).mpr hh
  refine ⟨v, fun z hz ↦ ?_⟩
  have hh := hv ⟨z, hz⟩
  change -(T.map (Int.castRingHom ℚ) *ᵥ intVec ℚ z) ⬝ᵥ v ≤
    L - intVec ℚ w ⬝ᵥ intVec ℚ z at hh
  rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm v]
  rw [neg_dotProduct] at hh
  linarith

/-- The extremal corner for a given sign pattern. -/
def corner (r : Vec ℚ n) (h : Vec ℤ n) : Vec ℤ n :=
  fun j ↦ if 0 ≤ r j then max 0 (h j) else min 0 (h j)

theorem corner_ok (r : Vec ℚ n) (h : Vec ℤ n) : Ports.Within (corner r h) h := by
  intro j
  unfold corner
  split <;> omega

/-- Every signed kernel gain equals the gain of an integral row whose
maximum on the entire signed box is bounded. -/
theorem residual (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → w ⬝ᵥ z ≤ L) :
    ∃ u : Vec ℤ n, (∀ z, T *ᵥ z = 0 → w ⬝ᵥ z = u ⬝ᵥ z) ∧
      ∀ z, Ports.Within z h → u ⬝ᵥ z ≤ L := by
  obtain ⟨v, hv⟩ := price tu hb
  let r := intVec ℚ w - (T.map (Int.castRingHom ℚ))ᵀ *ᵥ v
  let M := T.map (Int.castRingHom ℚ)
  let A := Tᵀ.fromCols (1 : Mat ℤ n n)
  let y := Sum.elim v r
  let c := Sum.elim (0 : Vec ℚ p) (intVec ℚ (corner r h))
  have ht : TotallyUnimodular A := tu.transpose.fromCols_one
  have hy : A.map (Int.castRingHom ℚ) *ᵥ y = intVec ℚ w := by
    have eq : A.map (Int.castRingHom ℚ) = Mᵀ.fromCols 1 := by
      ext i (j | j)
      · rfl
      simp [A,Matrix.one_apply]
    rw [eq,fromCols_mulVec,one_mulVec]
    change Mᵀ *ᵥ v + r = _
    exact add_sub_cancel _ _
  obtain ⟨x,hx,hc,hu⟩ := Ports.Kernel.box_cost ht (fun j ↦ ⌊y j⌋) (fun j ↦ ⌈y j⌉)
    w c y hy (fun j ↦ ⟨Int.floor_le _,Int.le_ceil _⟩)
  let u := x ∘ Sum.inr
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    unfold A at hx
    rw [fromCols_mulVec,one_mulVec] at hx
    have he : Tᵀ *ᵥ (x ∘ Sum.inl) + u = w := hx
    rw [← he,add_dotProduct,mulVec_transpose,← dotProduct_mulVec,hz,dotProduct_zero,zero_add]
  have hm : u ⬝ᵥ corner r h ≤ L := by
    have ec (z : Fin p ⊕ Fin n → ℚ) : c ⬝ᵥ z = (z ∘ Sum.inr) ⬝ᵥ intVec ℚ (corner r h) := by
      rw [dotProduct_comm _ (intVec ℚ _)]
      simp [c,dotProduct,Fintype.sum_sum_type]
    rw [ec,ec] at hc
    have hr := hc.trans (hv _ (corner_ok r h))
    apply (Int.cast_le (R := ℚ)).mp
    simpa [u,intVec,dotProduct] using hr
  intro z hz
  refine le_trans (sum_le_sum fun j _ ↦ ?_) hm
  unfold corner
  split
  · next hj =>
    have hp : 0 ≤ u j := le_trans (Int.floor_nonneg.mpr hj) (hu (.inr j)).1
    exact mul_le_mul_of_nonneg_left (hz j).2 hp
  next hj =>
    have hp : u j ≤ 0 := (hu (.inr j)).2.trans (Int.ceil_nonpos.mpr (le_of_not_ge hj))
    exact mul_le_mul_of_nonpos_left (hz j).1 hp

section
variable {L : ℕ} {S : Finset (Fin n)}

def Miss (z : Vec ℤ n) (S : Finset (Fin n)) : Prop := ∀ j ∈ S, z j = 0

theorem Miss.mono {z : Vec ℤ n} {U : Finset (Fin n)} (hz : Miss z S) (hs : U ⊆ S) :
    Miss z U := fun j hj ↦ hz j (hs hj)

theorem weight_union (h : Vec ℤ n) (S U : Finset (Fin n)) :
    weight h (S ∪ U) ≤ weight h S + weight h U := by
  rw [weight, weight, weight, ← sum_union_inter]
  exact Nat.le_add_right _ _

def positive (h u : Vec ℤ n) := univ.filter fun j ↦ 0 < u j * h j

theorem positive_le (h u : Vec ℤ n) (hu : ∀ z, Ports.Within z h → u ⬝ᵥ z ≤ (L : ℤ)) :
    weight h (positive h u) ≤ L := by
  let z := (positive h u : Set (Fin n)).indicator h
  have hz : Ports.Within z h := by
    intro j
    simp only [z, Set.indicator]
    split <;> omega
  rw [← Int.ofNat_le, weight, Nat.cast_sum]
  refine le_trans ?_ (hu _ hz)
  rw [dotProduct, ← sum_subset (subset_univ (positive h u))
    (show ∀ j ∈ univ, j ∉ positive h u → u j * z j = 0 from
      fun j _ hj ↦ by simp [z, hj])]
  refine sum_le_sum fun i hi ↦ ?_
  have hp := (mem_filter.mp hi).2
  have hn : u i ≠ 0 := left_ne_zero_of_mul (ne_of_gt hp)
  rw [show z i = h i from Set.indicator_of_mem hi _, Int.natCast_natAbs,
    ← abs_of_pos hp, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hn)

theorem miss_nonpos {z u : Vec ℤ n} (hz : Ports.Within z h) (hm : Miss z (positive h u)) :
    u ⬝ᵥ z ≤ 0 := by
  refine sum_nonpos fun j _ ↦ ?_
  by_cases hj : 0 < u j * h j
  · rw [hm j (mem_filter.mpr ⟨mem_univ _, hj⟩), mul_zero]
  have hb := hz j
  rcases le_total 0 (u j) with hu | hu
  · have he := mul_le_mul_of_nonneg_left hb.2 hu
    rw [mul_max_of_nonneg _ _ hu, mul_zero] at he
    exact he.trans (max_le le_rfl (not_lt.mp hj))
  have he := mul_le_mul_of_nonpos_left hb.1 hu
  rcases le_total 0 (h j) with hj' | hj'
  · rw [min_eq_left hj', mul_zero] at he
    exact he
  rw [min_eq_right hj'] at he
  exact he.trans (not_lt.mp hj)

def shrink (h : Vec ℤ n) (S : Finset (Fin n)) :=
  fun j ↦ if j ∈ S then 0 else h j

theorem shrink_iff {z : Vec ℤ n} :
    Ports.Within z (shrink h S) ↔ Ports.Within z h ∧ Miss z S := by
  constructor
  · intro hz
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have hb := hz j
      unfold shrink at hb
      split at hb <;> omega
    have hb := hz j
    rw [shrink, ite_eq_left hj] at hb
    omega
  rintro ⟨hz, hm⟩ j
  rw [shrink]
  split
  · next hj => simp [hm j hj]
  exact hz j

theorem smaller (h u : Vec ℤ n) (S : Finset (Fin n)) :
    weight h (positive (shrink h S) u) = weight (shrink h S) (positive (shrink h S) u) := by
  refine sum_congr rfl fun j hj ↦ ?_
  have hn := right_ne_zero_of_mul (ne_of_gt (mem_filter.mp hj).2)
  unfold shrink at hn ⊢
  split at hn
  · contradiction
  next hm => rw [ite_eq_right hm]

theorem one_side (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → Miss z S → w ⬝ᵥ z ≤ (L : ℤ)) :
    ∃ U, weight h U ≤ L ∧
      ∀ z, T *ᵥ z = 0 → Ports.Within z h → Miss z S → Miss z U → w ⬝ᵥ z ≤ 0 := by
  obtain ⟨u, he, hu⟩ := residual (h := shrink h S) tu (w := w) (L := L)
    (fun z ht hz ↦ hb z ht (shrink_iff.mp hz).1 (shrink_iff.mp hz).2)
  refine ⟨positive (shrink h S) u, (smaller h u S).trans_le (positive_le _ _ hu), ?_⟩
  intro z ht hz hm hu
  rw [he z ht]
  exact miss_nonpos (shrink_iff.mpr ⟨hz, hm⟩) hu

theorem more (tu : TotallyUnimodular T)
    (hb : ∀ z, T *ᵥ z = 0 → Ports.Within z h → Miss z S → |w ⬝ᵥ z| ≤ (L : ℤ)) :
    ∃ U, S ⊆ U ∧ weight h U ≤ weight h S + 2 * L ∧
      ∀ z, T *ᵥ z = 0 → Ports.Within z h → Miss z U → w ⬝ᵥ z = 0 := by
  obtain ⟨A, hA, ha⟩ := one_side tu (w := w) (L := L) fun z ht hz hm ↦
    (le_abs_self _).trans (hb z ht hz hm)
  obtain ⟨B, hB, hb⟩ := one_side tu (w := -w) (L := L) fun z ht hz hm ↦ by
    rw [neg_dotProduct]; exact (neg_le_abs _).trans (hb z ht hz hm)
  refine ⟨S ∪ (A ∪ B), subset_union_left, ?_, ?_⟩
  · refine (weight_union ..).trans (Nat.add_le_add_left ?_ _)
    exact (weight_union ..).trans (by omega)
  intro z ht hz hm
  have hs := hm.mono subset_union_left
  have hp := ha z ht hz hs ((hm.mono subset_union_right).mono subset_union_left)
  have hn := hb z ht hz hs ((hm.mono subset_union_right).mono subset_union_right)
  rw [neg_dotProduct] at hn
  omega

end

end GroupOptimization.GroupConstrainedIP.Stages
