import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Bounds

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Deleted
open Polyhedra Matrix IP IP.Near GroupSFM GroupSFM.Machine Circuits
open scoped Classical

variable {d p n ω : ℕ}

variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)} {h k : ℕ}

theorem span_zero {L : Type} [Fintype L] {x : L → ℚ} {Z : Set (L → ℚ)}
    (h : ∀ r ∈ Z, r ⬝ᵥ x = 0) {y : L → ℚ} (hy : y ∈ Submodule.span ℚ Z) : y ⬝ᵥ x = 0 := by
  induction hy using Submodule.span_induction with
  | mem r hr => exact h _ hr
  | zero => exact zero_dotProduct _
  | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
  | smul a b _ hb => rw [smul_dotProduct,hb,smul_zero]

theorem rows_of_rank {I : Type} [Fintype I] (A : Matrix I (Fin n) ℚ)
    (h : n ≤ A.rank) : ∃ f, (A.submatrix f id).det ≠ 0 := by
  obtain ⟨b,hb,hs,hl⟩ := exists_linearIndependent ℚ (Set.range A.row)
  let : Fintype b := ((Set.finite_range A.row).subset hb).fintype
  have hc : Fintype.card b = Fintype.card (Fin n) := by
    rw [← finrank_span_eq_card hl,Subtype.range_coe,hs,← A.rank_eq_finrank_span_row]
    rw [Fintype.card_fin]
    exact le_antisymm (by simpa using A.rank_le_card_width) h
  let e := Fintype.equivOfCardEq hc.symm
  choose f hf using fun v : b ↦ hb v.property
  let C := A.submatrix (f ∘ e) id
  have eq : C.row = (Subtype.val : b → _) ∘ e := by ext i a; exact congrFun (hf (e i)) a
  have hli : LinearIndependent ℚ C.row := by rw [eq]; exact hl.comp e e.injective
  exact ⟨_, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero⟩

/-- Extend the vanishing rows by a row not vanishing on the given direction. -/
theorem circuitBasis {I : Type} [Fintype I] {D : Matrix I (Fin n) ℤ}
    {v : Fin n → ℤ} (hv : IndexedCircuitDirection D v) (hn : D *ᵥ v ≠ 0) :
    ∃ (f : Fin n → I) (j : Fin n) (a : ℤ), (D.submatrix f id).det ≠ 0 ∧
      D.submatrix f id *ᵥ v = Pi.single j a := by
  let u := D *ᵥ v
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hn
  let Z := {t // u t = 0}
  let S := {t // u t = 0 ∨ t = i}
  let F := overQ (D.submatrix (Subtype.val : S → I) id)
  let B := overQ (D.submatrix (Subtype.val : Z → I) id)
  have lt : Submodule.span ℚ (Set.range B.row) < Submodule.span ℚ (Set.range F.row) := by
    refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
    · rintro _ ⟨z,rfl⟩
      exact ⟨⟨z,Or.inl z.property⟩,rfl⟩
    intro bad
    have eq (t : I) : (overQ D).row t ⬝ᵥ intVec ℚ v = (u t : ℚ) := by
      simp [dotProduct,intVec,overQ,u,mulVec]
    have h0 : ∀ r ∈ Set.range B.row, r ⬝ᵥ intVec ℚ v = 0 := by
      rintro _ ⟨z,rfl⟩
      exact (eq z).trans (by simp [z.property])
    have hm : (overQ D).row i ∈ Submodule.span ℚ (Set.range F.row) :=
      Submodule.subset_span ⟨⟨i,Or.inr rfl⟩,rfl⟩
    have hit := span_zero h0 (bad hm)
    rw [eq] at hit
    exact hi (by exact_mod_cast hit)
  have lt' := Submodule.finrank_lt_finrank_of_lt lt
  rw [← B.rank_eq_finrank_span_row,← F.rank_eq_finrank_span_row] at lt'
  have er : B.rank + 1 = n := hv.2.2
  obtain ⟨r,hr⟩ := rows_of_rank F (by omega)
  let f := (Subtype.val : S → I) ∘ r
  let M := D.submatrix f id
  have ne : M.det ≠ 0 := by
    change (M.map fun x ↦ (x : ℚ)).det ≠ 0 at hr
    rw [← Int.cast_det] at hr
    exact_mod_cast hr
  have nz : M *ᵥ v ≠ 0 := fun ht ↦ hv.1
    (Matrix.mulVec_injective_of_det_ne_zero ne (ht.trans (M.mulVec_zero).symm))
  obtain ⟨j,hj⟩ : ∃ j, (M *ᵥ v) j ≠ 0 := Function.ne_iff.mp nz
  have fj : f j = i := (r j).property.resolve_left hj
  refine ⟨f,j,u i,ne,?_⟩
  ext b
  change u (f b) = _
  rw [Pi.single_apply]
  split_ifs with e
  · rw [e,fj]
  exact (r b).property.resolve_right fun h ↦ ne (det_zero_of_row_eq e
    (show M b = M j by change D (f b) = D (f j); rw [fj,show f b = i from h]))

theorem direction_bound {I : Type} [Fintype I] {D : Matrix I (Fin n) ℤ}
    {v : Fin n → ℤ} (hv : IndexedCircuitDirection D v) (hn : D *ᵥ v ≠ 0)
    (hd : AllMinors D 1) (x : Fin n → ℤ)
    (he : AllMinors (D.fromRows (Matrix.of fun _ : Fin 1 ↦ x)) ω) :
    (x ⬝ᵥ v).natAbs ≤ ω := by
  obtain ⟨f,j,a,nz,eq⟩ := circuitBasis hv hn
  let B := D.submatrix f id
  have du : B.det.natAbs = 1 := by
    have : B.det.natAbs ≤ 1 := hd _ _ _
    have : B.det ≠ 0 := nz
    omega
  have hu : IsUnit B.det := Int.isUnit_iff.mpr (by omega)
  have v' : v = a • (B⁻¹ *ᵥ Pi.single j 1) := by
    have hp : Pi.single j a = a • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
      ext b
      by_cases h : b = j <;> simp [h]
    have h := congrArg (B⁻¹ *ᵥ ·) eq
    rwa [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,hp,mulVec_smul] at h
  have da : a.natAbs ∣ Finset.univ.gcd (fun j ↦ (v j).natAbs) := by
    apply Finset.dvd_gcd
    intro b _
    rw [v',Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact dvd_mul_right _ _
  rw [hv.2.1,Nat.dvd_one] at da
  have up : (B.updateRow j x).det.natAbs ≤ ω := by
    let m := fun l ↦ if l = j then Sum.inr (0 : Fin 1) else Sum.inl (f l)
    have e : B.updateRow j x =
        (D.fromRows (Matrix.of fun _ : Fin 1 ↦ x)).submatrix m id := by
      ext l t
      by_cases h : l = j <;> simp [updateRow_apply,h,m]; rfl
    rw [e]
    exact he _ _ _
  have e : B.det * (x ⬝ᵥ v) = a * (B.updateRow j x).det := by
    have hs := congrArg (fun z ↦ x ⬝ᵥ (B.adjugate *ᵥ z)) eq
    change x ⬝ᵥ (B.adjugate *ᵥ (B *ᵥ v)) = x ⬝ᵥ (B.adjugate *ᵥ Pi.single j a) at hs
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,dotProduct_smul,
      dotProduct_mulVec,dotProduct_single] at hs
    have ec : (x ᵥ* B.adjugate) j = (B.updateRow j x).det := by
      have h : (B.updateRow j x)ᵀ = Bᵀ.updateCol j x := by
        ext i k
        simp [updateRow_apply,updateCol_apply]
      rw [← det_transpose,h,← cramer_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose,
        mulVec_transpose]
    rw [smul_eq_mul,ec,mul_comm _ a] at hs
    exact hs
  have hh := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_mul,du,da,one_mul,one_mul] at hh
  exact hh.trans_le up

theorem bound_component (hc : CorrectPair A h k ω J R) (i : R) {v}
    (hv : BlockDirection A J R v) :
    ((fun j : ↥(Jᶜ) ↦ A i j) ⬝ᵥ v).natAbs ≤ ω := by
  let e := (Fintype.equivFin ↥(Jᶜ)).symm
  let D := (T₀ A J R).submatrix id e
  let x := fun j : ↥(Jᶜ) ↦ A i j
  have h0 : AllMinors (T₀ A J R) 1 := by
    apply Extra.unit_rows (core hc)
    rintro (j|j)
    · refine Or.inr ⟨j,?_⟩
      change (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ) j = _
      ext a; simp [Matrix.one_apply,Pi.single_apply,eq_comm]
    exact Or.inl ⟨j,rfl⟩
  have h1 : AllMinors ((T₀ A J R).fromRows (Matrix.of fun _ : Fin 1 ↦ x)) ω := by
    apply Extra.unit_rows (additional hc i)
    rintro ((j|j)|j)
    · refine Or.inr ⟨j,?_⟩
      change (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ) j = _
      ext a; simp [Matrix.one_apply,Pi.single_apply,eq_comm]
    · exact Or.inl ⟨Sum.inl j,rfl⟩
    exact Or.inl ⟨Sum.inr j,rfl⟩
  have hn : D *ᵥ (v ∘ e) ≠ 0 := by
    intro q
    apply hv.1
    unfold D at q
    rw [submatrix_mulVec_equiv] at q
    have z : T₀ A J R *ᵥ v = 0 := by simpa [Function.comp_assoc] using q
    unfold T₀ at z
    rw [fromRows_mulVec,one_mulVec] at z
    exact funext fun j ↦ congrFun z (.inl (e j))
  have hh : AllMinors (D.fromRows (Matrix.of fun _ : Fin 1 ↦ x ∘ e)) ω := by
    convert Extra.sub h1 id e using 1
    ext (a|a) j <;> rfl
  have hd := direction_bound hv hn (Extra.sub h0 id e) (x ∘ e) hh
  have he : (x ∘ e) ⬝ᵥ (v ∘ e) = x ⬝ᵥ v := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [he] at hd
  exact hd

theorem enlarge {I L : Type} [Fintype I] (v : I → L → ℚ) (s : Finset I) :
    ∃ t : Finset I, s ⊆ t ∧
      (∀ i, v i ∈ Submodule.span ℚ (v '' t) → i ∈ t) ∧
      Submodule.span ℚ (v '' t) = Submodule.span ℚ (v '' s) := by
  let t := Finset.univ.filter fun i ↦ v i ∈ Submodule.span ℚ (v '' s)
  have inc : s ⊆ t := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Submodule.subset_span (Set.mem_image_of_mem v hi)⟩
  have eq : Submodule.span ℚ (v '' t) = Submodule.span ℚ (v '' s) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono inc))
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  exact ⟨t,inc,fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ hi⟩,eq⟩

theorem span_coe {I L : Type} (v : I → L) (s : Finset I) :
    Set.range (fun a : s ↦ v a.val) = v '' ↑s := by
  ext x
  exact ⟨fun ⟨i,h⟩ ↦ ⟨i,i.property,h⟩,fun ⟨i,hi,h⟩ ↦ ⟨⟨i,hi⟩,h⟩⟩

/-- Close the columns first, then the rows on the remaining columns. Newly
included rows already belonged to the old totally unimodular core. -/
theorem keepClosed (hc : CorrectPair A h k ω J R) (ho : 0 < ω) :
    ∃ J R, RetainedPair A h k J R ∧ CorrectPair A h k ω J R := by
  obtain ⟨L,hL,cL,sL⟩ := enlarge (overQ A).col J
  let C := overQ (A.submatrix id (Subtype.val : ↥(Lᶜ) → Fin n))
  obtain ⟨W,hW,cW,sW⟩ := enlarge C.row R
  let col : ↥(Lᶜ) → ↥(Jᶜ) := fun j ↦ ⟨j,Finset.mem_compl.mpr fun h ↦
    (Finset.mem_compl.mp j.property) (hL h)⟩
  let row : ↥(Wᶜ) → ↥(Rᶜ) := fun i ↦ ⟨i,Finset.mem_compl.mpr fun h ↦
    (Finset.mem_compl.mp i.property) (hW h)⟩
  have kept : Kept A h k L W := by
    refine ⟨?_,?_,hc.1.2.2.submatrix row col⟩
    · have eq (F : Finset (Fin n)) :
          (overQ (A.submatrix id (Subtype.val : F → Fin n))).rank =
            Module.finrank ℚ (Submodule.span ℚ ((overQ A).col '' F)) := by
        rw [rank_eq_finrank_span_cols,← span_coe]
        rfl
      rw [eq,sL,← eq]
      exact hc.1.1
    have eq (F : Finset (Fin p)) : (overQ (IP.Near.restrict A F Lᶜ)).rank =
        Module.finrank ℚ (Submodule.span ℚ (C.row '' F)) := by
      rw [rank_eq_finrank_span_row,← span_coe]
      rfl
    rw [eq,sW,← eq]
    exact ((overQ (IP.Near.restrict A R Jᶜ)).rank_submatrix_le id col).trans hc.1.2.1
  refine ⟨L,W,⟨⟨cL,cW⟩,kept⟩,kept,fun i _ ↦ ?_⟩
  by_cases hi : i ∈ R
  · have inc : insert i Wᶜ ⊆ insert i Rᶜ := Finset.insert_subset_insert i (Finset.compl_subset_compl.mpr hW)
    exact Extra.sub (hc.2 _ hi) (fun a : ↥(insert i Wᶜ) ↦ ⟨a,inc a.property⟩) col
  have inc : insert i Wᶜ ⊆ Rᶜ := Finset.insert_subset (Finset.mem_compl.mpr hi)
    (Finset.compl_subset_compl.mpr hW)
  intro d f g
  exact (Extra.sub (Extra.tu_all hc.1.2.2) (fun a : ↥(insert i Wᶜ) ↦ ⟨a,inc a.property⟩)
    col d f g).trans ho


end GroupOptimization.GroupConstrainedIP.Deleted
