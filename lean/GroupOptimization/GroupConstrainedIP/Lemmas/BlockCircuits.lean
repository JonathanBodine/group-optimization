import GroupOptimization.GroupConstrainedIP.Lemmas.MinorBounds
import GroupOptimization.GroupConstrainedIP.Lemmas.FractionalMinors

/-!
# Circuit lines after retaining matched blocks

The identity rows recover every input coordinate. A column-space circuit
of the block matrix therefore uses just one block. On that block the
original matrix retains all the rows needed to certify minimal support.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.MinorBounds
open Function Matrix Polyhedra IP Circuits
open scoped Classical nonZeroDivisors

section
variable {ι : Type} {U : Submodule ℝ (ι → ℝ)} {x y : ι → ℝ}

/-- Any vector supported on an elementary support is on the same line. -/
theorem Elementary.line (hx : Elementary U x) (hy : y ∈ U) (hs : support y ⊆ support x) :
    ∃ a : ℝ, y = a • x := by
  obtain ⟨i, hi⟩ := exists_coord hx.ne
  refine ⟨y i / x i, sub_eq_zero.mp ?_⟩
  by_contra h
  have he := hx.minimal _ (U.sub_mem hy (U.smul_mem (y i / x i) hx.mem)) h (by
    intro j hj
    change y j - y i / x i * x j ≠ 0 at hj
    by_contra hj'
    have hxj : x j = 0 := not_ne_iff.mp hj'
    have hyj : y j = 0 := not_ne_iff.mp (mt (@hs j) hj')
    simp [hxj, hyj] at hj)
  have hz : i ∈ support (y - (y i / x i) • x) := he.symm ▸ (show i ∈ support x from hi)
  exact hz (show y i - y i / x i * x i = 0 by rw [div_mul_cancel₀ _ hi, sub_self])

theorem Elementary.of_support (hx : Elementary U x) (hy : y ∈ U) (hne : y ≠ 0)
    (hs : support y ⊆ support x) : Elementary U y := by
  have he := hx.minimal _ hy hne hs
  exact ⟨hne, hy, fun v hv hv' hvs ↦ (hx.minimal v hv hv' (hvs.trans hs)).trans he.symm⟩

end

variable {n p : ℕ}

theorem rational_range (M : Mat ℚ p n) :
    RationalSpace (LinearMap.range (M.map (Rat.castHom ℝ)).mulVecLin) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun i : Fin p × Fin n ↦ M i.1 i.2)
  have hne : (d.val : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
  have hc (i j) : ∃ z : ℤ, (z : ℚ) = d.val * M i j := by
    obtain ⟨z,hz⟩ := hd (i,j)
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose B hB using hc
  let A := Matrix.of B
  let R := M.map (Rat.castHom ℝ)
  have he : realMat A = (d.val : ℝ) • R := by
    ext i j
    have ht := congrArg (Rat.castHom ℝ) (hB i j)
    simpa [realMat,A,R] using ht
  refine ⟨n,A,?_⟩
  rw [columns,he]
  ext x
  change (∃ y, R *ᵥ y = x) ↔ ∃ y, ((d.val : ℝ) • R) *ᵥ y = x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(d.val : ℝ)⁻¹ • y,by rw [smul_mulVec,mulVec_smul,smul_inv_smul₀ hne]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨(d.val : ℝ) • y,by rw [smul_mulVec,mulVec_smul]⟩

theorem unit_bound {T : Mat ℤ p n} {f : Vec ℤ p}
    (ht : TotallyUnimodular T) (hf : Full T)
    (hc : GroupConstrainedIP.Circuit (columns T) f) (i : Fin p) : |f i| ≤ 1 := by
  have hc' : Circuit (columns T) f := by
    refine ⟨⟨realVec_eq_zero.not.mpr hc.1,hc.2.1,fun y hy hn ↦ ?_⟩,hc.2.2.1⟩
    rw [support_realVec]; exact hc.2.2.2 _ hn hy
  have hb := circuit_of_frame hf hc' i
  have ha : height T ≤ 1 := by
    apply le_trans (Nat.div_le_self _ _)
    refine Finset.sup_le fun j _ ↦ ?_
    have := abs_le.mp (Affine.tu_minor ht j id)
    unfold magn orderedDet
    omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast hb.trans ha

theorem elementary_image {T R : Mat ℝ p n} {a : Fin p → ℕ} {b : Fin n → ℕ}
    (h : ∀ i j, T i j = if a i = b j then R i j else 0)
    (r : Fin n → Fin p) (hr : ∀ j, a (r j) = b j)
    (hr' : ∀ x j, (R *ᵥ x) (r j) = x j)
    {v : Vec ℝ n} (hv : Elementary (LinearMap.range T.mulVecLin) (T *ᵥ v)) :
    Elementary (LinearMap.range R.mulVecLin) (R *ᵥ v) ∧
    ∀ x j, (T *ᵥ x) (r j) = x j := by
  let cut (d : ℕ) (x : Vec ℝ n) := fun j ↦ if d = b j then x j else 0
  have keep (x : Vec ℝ n) (i : Fin p) : (T *ᵥ x) i = (R *ᵥ cut (a i) x) i := by
    simp only [mulVec,dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [cut,h]
  have hT (x : Vec ℝ n) (j) : (T *ᵥ x) (r j) = x j := by
    rw [keep,hr',hr]
    simp [cut]
  have inj : Injective T.mulVec := fun x y he ↦ funext fun j ↦
    (hT x j).symm.trans ((congrFun he (r j)).trans (hT y j))
  have hn : v ≠ 0 := fun h ↦ hv.ne (by rw [h,mulVec_zero])
  obtain ⟨j,hj⟩ := exists_coord hn
  let d := b j
  have hd : cut d v = v := by
    have hp (i) : (T *ᵥ cut d v) i = if d = a i then (T *ᵥ v) i else 0 := by
      rw [keep,keep v]
      split_ifs with he
      · rw [show cut (a i) (cut d v) = cut (a i) v by rw [he]; ext l; by_cases hh : a i = b l <;> simp [cut,hh]]
      · rw [show cut (a i) (cut d v) = 0 by
            ext l
            simp only [cut,Pi.zero_apply]
            split_ifs <;> grind,mulVec_zero,Pi.zero_apply]
    have hne : T *ᵥ cut d v ≠ 0 := by
      intro e
      have eq := congrFun (inj (e.trans (T.mulVec_zero).symm)) j
      exact hj (by simpa [cut,d] using eq)
    have he := hv.minimal (T *ᵥ cut d v) ⟨cut d v,rfl⟩ hne (by
      intro i hi e
      exact hi (by rw [hp,e,ite_self]))
    funext l
    by_cases hl : d = b l
    · simp [cut,hl]
    have he' : v l = 0 := by
      by_contra hz
      have hh : r l ∈ support (T *ᵥ v) := by rw [mem_support,hT]; exact hz
      rw [← he,mem_support,hT] at hh
      exact hh (by simp [cut,hl])
    simp [cut,he']
  refine ⟨⟨fun he ↦ hn (funext fun j ↦ (hr' v j).symm.trans (congrFun he _)),⟨v,rfl⟩,?_⟩,hT⟩
  rintro _ ⟨x,rfl⟩ hx hs
  change R *ᵥ x ≠ 0 at hx
  change support (R *ᵥ x) ⊆ support (R *ᵥ v) at hs
  have hx' : cut d x = x := by
    funext l
    by_cases hl : d = b l
    · simp [cut,hl]
    have hz : v l = 0 := by simpa [cut,hl] using (congrFun hd l).symm
    have he : x l = 0 := by
      by_contra hn
      exact hs (show r l ∈ support (R *ᵥ x) by rw [mem_support,hr']; exact hn)
        (by rw [hr',hz])
    simp [cut,he]
  have hs' : support (T *ᵥ x) ⊆ support (T *ᵥ v) := by
    intro i hi
    rw [mem_support,keep] at hi ⊢
    by_cases he : a i = d
    · rw [he,hx'] at hi
      rw [he,hd]; exact hs hi
    have hz : cut (a i) x = 0 := by
      ext l
      have := congrFun hx' l
      simp only [cut,Pi.zero_apply] at *
      split_ifs at * <;> grind
    exact (hi (by rw [hz,mulVec_zero,Pi.zero_apply])).elim
  obtain ⟨c,hc⟩ := hv.line (show T *ᵥ x ∈ LinearMap.range T.mulVecLin from ⟨x,rfl⟩) hs'
  have he : x = c • v := inj (by rw [mulVec_smul,hc])
  rw [he,mulVec_smul] at hx
  have hc0 : c ≠ 0 := fun e ↦ hx (by rw [e,zero_smul])
  change support (R *ᵥ x) = _
  rw [he,mulVec_smul]
  ext i
  simp [mem_support,hc0]

end GroupOptimization.GroupConstrainedIP.MinorBounds
