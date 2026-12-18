import GroupOptimization.GroupConstrainedIP.Lemmas.MinorBounds
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitProximity

/-!
# Rounding in two coordinate systems

Round each coefficient down and retain a short subcollection of the
integer copies with the same total label. The discarded copies give a
zero-label displacement whose image and remainder both conform.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Distance
open Matrix Polyhedra Finset IP Circuits
open scoped Classical nonZeroDivisors

section
variable {ι : Type} {x y : ι → ℝ}

def Conforms (x y : ι → ℝ) : Prop :=
  ∀ i, (y i = 0 → x i = 0) ∧ 0 ≤ x i * y i

theorem Conforms.scale (h : Conforms x y) {a : ℝ} (ha : 0 ≤ a) : Conforms (a • x) y := by
  intro i
  refine ⟨fun hi ↦ by simp [(h i).1 hi], ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonneg ha (h i).2

end

section
variable {ι A G κ : Type} [AddCommGroup A] [AddCommGroup G]
variable {x : ι → ℝ}

private theorem conforms_sum {v : κ → ι → ℝ} (s : Finset κ)
    (h : ∀ j, Conforms (v j) x) :
    Conforms (∑ j ∈ s, v j) x := by
  intro i
  rw [Finset.sum_apply, Finset.sum_mul]
  exact ⟨fun hi ↦ sum_eq_zero fun j _ ↦ (h j i).1 hi, sum_nonneg fun j _ ↦ (h j i).2⟩

private theorem conforms_add {v w : ι → ℝ} (hv : Conforms v x) (hw : Conforms w x) :
    Conforms (v + w) x := by
  intro i
  rw [Pi.add_apply, add_mul]
  exact ⟨fun hi ↦ by rw [(hv i).1 hi, (hw i).1 hi, add_zero],
    add_nonneg (hv i).2 (hw i).2⟩

private theorem coord_bound {v : κ → ι → ℝ} (s : Finset κ)
    {B : ι → ℕ} (h : ∀ j i, |v j i| ≤ (B i : ℝ)) (i : ι) :
    |(∑ j ∈ s, v j) i| ≤ (s.card : ℝ) * B i := by
  rw [Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (B i : ℝ) := sum_le_sum fun j _ ↦ h j i
    _ = _ := by simp

variable [Fintype G]

/-- A real expansion indexed by κ, with a per-coordinate cap for each move. -/
private theorem round_sum [Fintype κ] (P : A →+ (ι → ℝ)) (label : A →+ G)
    {B : ι → ℕ} {v : κ → A} {a : κ → ℝ}
    (U : Submodule ℝ (ι → ℝ)) (hm : ∀ j, P (v j) ∈ U)
    (h : ∀ j, Conforms (P (v j)) x) (hv : ∀ j i, |P (v j) i| ≤ (B i : ℝ))
    (ha : ∀ j, 0 ≤ a j) (he : (∑ j, a j • P (v j)) = x) :
    ∃ d : A, label d = 0 ∧ P d ∈ U ∧ Conforms (P d) x ∧ Conforms (x - P d) x ∧
      ∀ i, |(x - P d) i| ≤ ((Fintype.card κ + Fintype.card G - 1 : ℕ) : ℝ) * B i := by
  classical
  let r (j : κ) := a j - (⌊a j⌋₊ : ℝ)
  have hr (j : κ) : 0 ≤ r j := sub_nonneg.mpr (Nat.floor_le (ha j))
  have hu (j : κ) : r j ≤ 1 := by
    unfold r
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  let f (j : κ) := r j • P (v j)
  have hc (j : κ) : Conforms (f j) x := (h j).scale (hr j)
  have hb (j : κ) (i : ι) : |f j i| ≤ (B i : ℝ) := by
    rw [show f j i = r j * P (v j) i from rfl, abs_mul, abs_of_nonneg (hr j)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu j)).trans (hv j i)
  let s : Finset (Σ _ : κ, ℕ) := univ.sigma fun j ↦ range ⌊a j⌋₊
  let w (e : Σ _ : κ, ℕ) := v e.1
  have split : (∑ j, f j) + (∑ e ∈ s, P (w e)) = x := by
    rw [← he]
    unfold s
    rw [sum_sigma, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [w, f, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul,
      r, sub_add_cancel]
  obtain ⟨t, ht, hg, hk⟩ := Decomposition.short_subsum (fun e ↦ label (w e)) s
  let d := ∑ e ∈ s \ t, w e
  have hd : label d = 0 := by
    unfold d
    rw [map_sum, sum_sdiff_eq_sub ht, hg, sub_self]
  have hp : P d = ∑ e ∈ s \ t, P (w e) := map_sum _ _ _
  have rem : x - P d = (∑ j, f j) + ∑ e ∈ t, P (w e) := by
    rw [hp, sum_sdiff_eq_sub ht, ← split]
    abel
  refine ⟨d, hd, ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [hp]; exact U.sum_mem fun e _ ↦ hm e.1
  · rw [hp]
    exact conforms_sum _ fun e ↦ h e.1
  · rw [rem]
    exact conforms_add (conforms_sum _ hc) (conforms_sum _ fun e ↦ h e.1)
  rw [rem, Pi.add_apply]
  apply (abs_add_le _ _).trans
  apply (add_le_add (coord_bound univ hb i) (coord_bound (v := fun e ↦ P (w e)) t
    (fun e ↦ hv e.1) i)).trans
  rw [← add_mul, card_univ, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

end

section
open Module MinorBounds
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K]

/-- Select a basis from existing columns, including at rank zero. -/
theorem column_basis (M : Matrix ι κ K) :
    ∃ (r : ℕ) (J : Fin r → κ), r = M.rank ∧
      LinearIndependent K (M.submatrix id J).col ∧
      LinearMap.range (M.submatrix id J).mulVecLin = LinearMap.range M.mulVecLin := by
  classical
  obtain ⟨b, hb, he, hi⟩ := exists_linearIndependent K (Set.range M.col)
  let := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  choose J hJ using fun j ↦ (show ∃ u, M.col u = (e j).val from hb (e j).property)
  have hc : (M.submatrix id J).col = Subtype.val ∘ e := funext hJ
  have hsub : LinearIndependent K (M.submatrix id J).col := hc.symm ▸ hi.comp e e.injective
  have hr : LinearMap.range (M.submatrix id J).mulVecLin = LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin, range_mulVecLin, hc, e.surjective.range_comp, Subtype.range_val, he]
  refine ⟨_, J, ?_, hsub, hr⟩
  rw [Matrix.rank, ← hr, range_mulVecLin, finrank_span_eq_card hsub, Fintype.card_fin]

variable {r : ℕ} {A : Matrix ι κ ℤ}

theorem integer_independent (L : Type) [Field L] [CharZero L] (M : Matrix ι (Fin r) ℤ) :
    LinearIndependent L (M.map (Int.castRingHom L)).col ↔ Full M := by
  rw [independent_iff_square, full_iff]
  apply exists_congr
  intro f
  have he : ((M.map (Int.castRingHom L)).submatrix f id).det = (orderedDet M f : L) :=
    (Int.cast_det _).symm
  rw [he, Int.cast_ne_zero]

theorem integer_rank_le [CharZero K] (L : Type) [Field L] [CharZero L]
    (A : Matrix ι κ ℤ) :
    (A.map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom L)).rank := by
  obtain ⟨r, J, hr, hk, _⟩ := column_basis (A.map (Int.castRingHom K))
  have hl : LinearIndependent L ((A.map (Int.castRingHom L)).submatrix id J).col :=
    (integer_independent L (A.submatrix id J)).mpr ((integer_independent K _).mp hk)
  apply le_trans _ (rank_submatrix_le _ id J)
  rw [Matrix.rank_eq_finrank_span_cols (Matrix.submatrix _ _ _),
    finrank_span_eq_card hl, Fintype.card_fin, hr]

/-- The real column dimension in the decomposition equals the rational rank. -/
theorem columns_rank (A : Matrix ι κ ℤ) :
    finrank ℝ (columns A) = (A.map (Int.castRingHom ℚ)).rank :=
  le_antisymm (integer_rank_le (K := ℝ) ℚ A) (integer_rank_le (K := ℚ) ℝ A)

end

variable {n p : ℕ} {G : Type} [AddCommGroup G]

def label (γ : Vec G n) : Vec ℤ n →+ G where
  toFun := evaluate γ
  map_zero' := by simp [evaluate]
  map_add' := by intro x y; simp [evaluate,add_smul,sum_add_distrib]

def image (P : Vec ℝ n →ₗ[ℝ] Vec ℝ p) : Vec ℤ n →+ Vec ℝ p where
  toFun z := P (intVec ℝ z)
  map_zero' := by rw [show intVec ℝ (0 : Vec ℤ n) = 0 by ext; simp [intVec],map_zero]
  map_add' x y := by rw [← map_add]; congr 1; ext; simp [intVec]

theorem round [Fintype G] (γ : Vec G n) (P : Vec ℝ n →ₗ[ℝ] Vec ℝ p)
    {U : Submodule ℝ (Vec ℝ p)} (hu : RationalSpace U) (B : Fin p → ℕ)
    (lift : ∀ f, Circuit U f → ∃ (d : Vec ℤ n) (b : ℝ), 0 < b ∧
      P (intVec ℝ d) = b • intVec ℝ f ∧ ∀ i, |P (intVec ℝ d) i| ≤ (B i : ℝ))
    (z : Vec ℝ p) (hz : z ∈ U) :
    ∃ d : Vec ℤ n, evaluate γ d = 0 ∧ P (intVec ℝ d) ∈ U ∧
      Conforms (P (intVec ℝ d)) z ∧ Conforms (z - P (intVec ℝ d)) z ∧
      ∀ i, |(z - P (intVec ℝ d)) i| ≤ (((Module.finrank ℝ U + Fintype.card G - 1) * B i : ℕ) : ℝ) := by
  obtain ⟨k,hk,f,c,⟨hf,he⟩,hc⟩ := (conformalDecomposition _ _ hu).1 _ hz
  choose v b hb hv hB using fun j ↦ lift _ (hf j).1
  let a (j) := c j / b j
  have ha (j) : 0 ≤ a j := (div_pos (hc j) (hb j)).le
  have hm (j) : image P (v j) ∈ U := by
    change P (intVec ℝ (v j)) ∈ U
    rw [hv]; exact U.smul_mem _ (hf j).1.2.1
  have hconf (j) : Conforms (image P (v j)) z := by
    change Conforms (P (intVec ℝ (v j))) z
    rw [hv]
    apply Conforms.scale _ (hb j).le
    intro i
    refine ⟨fun h ↦ Int.cast_eq_zero.mpr (((hf j).2 i).1 h),?_⟩
    rw [mul_comm]; exact ((hf j).2 i).2
  have he' : (∑ j, a j • image P (v j)) = z := by
    refine Eq.trans ?_ he.symm
    refine sum_congr rfl fun j _ ↦ ?_
    change a j • P (intVec ℝ (v j)) = _
    rw [hv,smul_smul,show a j * b j = c j from div_mul_cancel₀ _ (hb j).ne']
  obtain ⟨d,hd,hu',hp,hr,hm'⟩ := round_sum (image P) (label γ) (v := v) (B := B)
    U hm hconf hB ha he'
  refine ⟨d,hd,hu',hp,hr,fun i ↦ (hm' i).trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

theorem cast_cost (c : Vec ℚ n) (x : Vec ℤ n) :
    ((evaluate c x : ℚ) : ℝ) = ratVec ℝ c ⬝ᵥ intVec ℝ x := by
  simp [evaluate,ratVec,intVec,dotProduct,mul_comm]

theorem minimum (X : Set (Vec ℤ n)) (c : Vec ℚ n) (hne : X.Nonempty)
    (b : ℝ) (hl : ∀ x ∈ X, b ≤ ((evaluate c x : ℚ) : ℝ)) :
    ∃ x ∈ X, ∀ y ∈ X, evaluate c x ≤ evaluate c y := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ c
  have hp : (0 : ℝ) < |(d.val : ℝ)| := abs_pos.mpr (by exact_mod_cast nonZeroDivisors.ne_zero d.property)
  have hi (i) : ∃ z : ℤ, (z : ℚ) = d.val * c i := by
    obtain ⟨z,hz⟩ := hd i
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose a ha using hi
  let f (x : Vec ℤ n) := d.val * evaluate a x
  have hpos : 0 < (d.val : ℝ)^2 := sq_pos_of_ne_zero (abs_pos.mp hp)
  have he (x : Vec ℤ n) : (f x : ℝ) = (d.val : ℝ)^2 * ((evaluate c x : ℚ) : ℝ) := by
    have h (j) : (a j : ℝ) = d.val * (c j : ℝ) := by exact_mod_cast ha j
    simp only [f,evaluate,zsmul_eq_mul,Int.cast_mul,Int.cast_sum,Rat.cast_sum,
      Rat.cast_mul,Rat.cast_intCast,h,sq,Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by push_cast; ring
  have hb : ∀ z ∈ f '' X, ⌊(d.val : ℝ)^2 * b⌋ ≤ z := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← Int.cast_le (R := ℝ),he]
    exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_left (hl x hx) hpos.le)
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := Int.exists_least_of_bdd (P := (· ∈ f '' X)) ⟨_,hb⟩ (hne.image _)
  refine ⟨x,hx,fun y hy ↦ ?_⟩
  have ht := (Int.cast_le (R := ℝ)).mpr (h _ ⟨y,hy,rfl⟩)
  rw [he,he] at ht
  exact_mod_cast (le_of_mul_le_mul_left ht hpos)

private theorem between {x y d : Vec ℝ p} (hd : Conforms d (y-x))
    (hr : Conforms (y-x-d) (y-x)) {l u} (hx : RealIntervals l u x) (hy : RealIntervals l u y) :
    RealIntervals l u (x+d) ∧ RealIntervals l u (y-d) := by
  have hb (i) : (0 ≤ d i ∧ x i + d i ≤ y i) ∨ (d i ≤ 0 ∧ y i ≤ x i + d i) := by
    have h₁ := hd i
    have h₂ := hr i
    simp only [Pi.sub_apply] at h₁ h₂
    rcases lt_trichotomy (x i) (y i) with h | h | h
    · have h' := sub_pos.mpr h
      exact Or.inl ⟨nonneg_of_mul_nonneg_left h₁.2 h',by linarith [nonneg_of_mul_nonneg_left h₂.2 h']⟩
    · have := h₁.1 (sub_eq_zero.mpr h.symm); left; constructor <;> linarith
    · have h' := sub_neg.mpr h
      exact Or.inr ⟨nonpos_of_mul_nonneg_left h₁.2 h',by linarith [nonpos_of_mul_nonneg_left h₂.2 h']⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i t ht <;> simp only [Pi.add_apply,Pi.sub_apply] <;>
    rcases hb i with h | h <;>
    first | linarith [hx.1 i t ht,hy.1 i t ht] | linarith [hx.2 i t ht,hy.2 i t ht]

theorem proximity [Fintype G] (γ : Vec G n) (c : Vec ℚ n) (r : G)
    (F : Vec ℝ n → Prop) (x : Vec ℝ n) (hx : F x)
    (hmin : ∀ y, F y → ratVec ℝ c ⬝ᵥ x ≤ ratVec ℝ c ⬝ᵥ y)
    (P : Vec ℝ n →ₗ[ℝ] Vec ℝ p) {U : Submodule ℝ (Vec ℝ p)}
    (hu : RationalSpace U) (B : Fin p → ℕ)
    (lift : ∀ f, Circuit U f → ∃ (d : Vec ℤ n) (b : ℝ), 0 < b ∧
      P (intVec ℝ d) = b • intVec ℝ f ∧ ∀ i, |P (intVec ℝ d) i| ≤ (B i : ℝ))
    (l u : Fin p → Option ℤ) (box : ∀ y, F y ↔ P y - P x ∈ U ∧ RealIntervals l u (P y)) :
    let good := fun z ↦ F (intVec ℝ z) ∧ evaluate γ z = r
    (∃ z, good z) → ∃ z, (good z ∧ ∀ y, good y → evaluate c z ≤ evaluate c y) ∧
      ∀ i, |P (intVec ℝ z - x) i| ≤ (((Module.finrank ℝ U + Fintype.card G - 1) * B i : ℕ) : ℝ) := by
  intro good hne
  obtain ⟨z,hz,hopt⟩ := minimum {z | good z} c hne (ratVec ℝ c ⬝ᵥ x)
    (fun z hz ↦ by rw [cast_cost]; exact hmin _ hz.1)
  obtain ⟨hm,hi⟩ := (box _).mp hz.1
  obtain ⟨d,hd,hδ,h₁,h₂,hb⟩ := round γ P hu B lift _ hm
  have hs := between h₁ h₂ ((box _).mp hx).2 hi
  have hv : intVec ℝ (z-d) = intVec ℝ z - intVec ℝ d := by ext; simp [intVec]
  have ha : F (x+intVec ℝ d) := by
    rw [box,map_add,add_sub_cancel_left]; exact ⟨hδ,hs.1⟩
  have ht : good (z-d) := by
    refine ⟨?_,?_⟩
    · rw [hv,box,map_sub,sub_right_comm]
      exact ⟨U.sub_mem hm hδ,hs.2⟩
    · change label γ (z-d) = _
      rw [map_sub,show label γ d = 0 from hd,sub_zero]
      exact hz.2
  have hle : evaluate c (z-d) ≤ evaluate c z := by
    have h := hmin _ ha
    rw [dotProduct_add] at h
    apply (Rat.cast_le (K := ℝ)).mp
    rw [cast_cost,cast_cost,hv,dotProduct_sub]
    linarith
  refine ⟨z-d,⟨ht,fun y hy ↦ hle.trans (hopt y hy)⟩,fun i ↦ ?_⟩
  rw [hv,map_sub,map_sub,sub_right_comm]
  exact hb i

end GroupOptimization.GroupConstrainedIP.Distance
