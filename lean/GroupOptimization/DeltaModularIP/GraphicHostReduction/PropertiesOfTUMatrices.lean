import GroupOptimization.DeltaModularIP.GraphicHostReduction.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.PortMinor Function

variable {p n : ℕ} {M : Matrix (Fin p) (Fin n) ℤ}

private theorem propertiesOfTUMatrices_aux_chart (hM : TU M) (B : Fin p → Fin n)
    (hB : ColumnBasis M B) :
    IsUnit (M.submatrix id B).det ∧
      ∃ N : Matrix (Fin p) (Fin n) ℤ,
        overQ N = ((overQ M).submatrix id B)⁻¹ * overQ M ∧ TU N := by
  let P := M.submatrix id B
  have hu : IsUnit P.det := by
    have h := (Polyhedra.sign_iff_abs_le P.det).mp
      ((isTotallyUnimodular_iff M).mp hM p id B)
    change P.det ≠ 0 at hB
    rw [abs_le] at h
    rw [Int.isUnit_iff]
    omega
  refine ⟨hu, P⁻¹ * M, ?_, ?_⟩
  · have hi : (overQ P)⁻¹ = overQ P⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [overQ, overQ, ← Matrix.map_mul, nonsing_inv_mul _ hu,
        Matrix.map_one _ (map_zero _) (map_one _)]
    change overQ (P⁻¹ * M) = (overQ P)⁻¹ * overQ M
    rw [hi]
    exact Matrix.map_mul
  · apply Polyhedra.tu_basis_coordinates P M _ hu
    have eq : P.fromCols M = M.submatrix id (Sum.elim B id) := by
      ext i (j | j) <;> rfl
    rw [eq]
    exact hM.submatrix _ _

private theorem propertiesOfTUMatrices_aux_fundamental (B : Fin p → Fin n)
    (hB : ColumnBasis M B) (N : Matrix (Fin p) (Fin n) ℤ)
    (eq : overQ N = ((overQ M).submatrix id B)⁻¹ * overQ M) (tu : TU N)
    (f : Fin n) (hf : f ∉ Set.range B) : FundamentalCircuit M B f := by
  have basis := (propertiesOfTUMatrices_aux_basis B).mpr hB
  obtain ⟨x,hx,hxf,_,hs⟩ := fundamental _ _ basis f hf
  have ident : (overQ N).submatrix id B = 1 := by
    rw [eq, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr basis)]
  have inj : Injective B := by
    have li : LinearIndependent ℚ ((overQ M).col ∘ B) :=
      Matrix.linearIndependent_col_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr basis))
    exact li.injective.of_comp
  have formula (y) (hy : y ∈ kernel M) (sy : support y ⊆ insert f (Set.range B))
      (i : Fin p) : y (B i) = -(N i f : ℚ) * y f := by
    have zero : overQ N *ᵥ y = 0 := by
      rw [eq, ← mulVec_mulVec, show overQ M *ᵥ y = 0 from hy, mulVec_zero]
    have onB : ∑ j, (overQ N) i (B j) * y (B j) = y (B i) := by
      change ((overQ N).submatrix id B *ᵥ (y ∘ B)) i = _
      rw [ident, one_mulVec]
      rfl
    have rest : ∑ j, (overQ N) i (B j) * y (B j) =
        ∑ k ∈ Finset.univ.erase f, (overQ N) i k * y k := by
      rw [show Finset.univ.erase f = Finset.univ.filter (· ≠ f) by ext; simp,
        Finset.sum_filter]
      apply Fintype.sum_of_injective B inj
      · intro k hk
        by_cases h : k = f
        · simp [h]
        have hyk : y k = 0 := Classical.byContradiction fun e ↦ hk ((sy e).resolve_left h)
        simp [hyk]
      · intro j
        simp [show B j ≠ f from fun e ↦ hf ⟨j,e⟩]
    have total : ∑ k, (overQ N) i k * y k = 0 := congrFun zero i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f), ← rest, onB] at total
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans total)
  have line (y) (hy : y ∈ kernel M) (sy : support y ⊆ insert f (Set.range B)) :
      y = y f • x := by
    funext j
    change y j = y f * x j
    by_cases e : j = f
    · simp [e,hxf]
    by_cases jB : j ∈ Set.range B
    · obtain ⟨i,rfl⟩ := jB
      rw [formula _ hy sy, formula _ hx.1 hs, hxf, mul_one, mul_comm]
    have y0 : y j = 0 := Classical.byContradiction fun h ↦ jB ((sy h).resolve_left e)
    have x0 : x j = 0 := Classical.byContradiction fun h ↦ jB ((hs h).resolve_left e)
    rw [y0,x0,mul_zero]
  have vals (j) : ∃ a : ℤ, (a : ℚ) = x j ∧ a ∈ Set.range SignType.cast := by
    by_cases e : j = f
    · exact ⟨1,by simp [e,hxf],1,rfl⟩
    by_cases jB : j ∈ Set.range B
    · obtain ⟨i,rfl⟩ := jB
      refine ⟨-N i f, by rw [formula _ hx.1 hs, hxf, mul_one, Int.cast_neg], ?_⟩
      rw [Polyhedra.sign_iff_abs_le, abs_neg]
      exact (Polyhedra.sign_iff_abs_le _).mp (tu.apply _ _)
    exact ⟨0,by rw [Int.cast_zero]; symm; exact Classical.byContradiction fun h ↦ jB ((hs h).resolve_left e),0,rfl⟩
  choose z hz ternary using vals
  have cast : (fun i ↦ (z i : ℚ)) = x := funext hz
  have supp : support z = support x := by ext i; simp [mem_support, ← hz]
  have one : z f = 1 := by exact_mod_cast (hz f).trans hxf
  refine ⟨z, ?_, one, supp.symm ▸ hs, ternary, ?_, ?_⟩
  · refine ⟨fun h ↦ one_ne_zero (one.symm.trans (congrFun h f)), (show (fun i ↦ (z i : ℚ)) ∈ kernel M by rw [cast]; exact hx.1), ?_, ?_⟩
    · apply Nat.eq_one_of_dvd_one
      simpa [one] using (Finset.gcd_dvd (s := Finset.univ) (f := fun i ↦ (z i).natAbs)
        (Finset.mem_univ f))
    · intro y yn hy sub
      rw [supp] at sub ⊢
      obtain ⟨a,rfl⟩ := hx.2.2 y hy sub
      have an : a ≠ 0 := by rintro rfl; simp at yn
      ext j
      simp [mem_support, an]
  · intro y hy yf sy
    exact (line y hy sy).trans (by rw [yf,one_smul,cast])
  · intro y cy sy
    have l := line _ cy.2.1 (by simpa [Function.support] using sy)
    have yval (j) : y j = y f * z j := by
      have e : (y j : ℚ) = (y f : ℚ) * x j := congrFun l j
      rw [← hz] at e
      exact_mod_cast e
    have d : (y f).natAbs ∣ Finset.univ.gcd (fun j ↦ (y j).natAbs) :=
      Finset.dvd_gcd fun j _ ↦ by rw [yval j,Int.natAbs_mul]; exact dvd_mul_right _ _
    rw [cy.2.2.1] at d
    have := Nat.eq_one_of_dvd_one d
    rcases (show y f = 1 ∨ y f = -1 by omega) with h|h
    · left; ext j; simpa [h] using yval j
    right; ext j; simpa [h] using yval j

private theorem propertiesOfTUMatrices_aux_extend (hrow : LinearIndependent ℚ (overQ M).row)
    (z) (hz : Circuit (kernel M) z) (f) (hf : f ∈ support z) :
    ∃ B, ColumnBasis M B ∧ support z ⊆ insert f (Set.range B) := by
  let x := fun j ↦ (z j : ℚ)
  have nf : x f ≠ 0 := Int.cast_ne_zero.mpr hf
  let y := (x f)⁻¹ • x
  have yf : y f = 1 := inv_mul_cancel₀ nf
  have sy : support y = support z := by
    ext i
    simp [y,mem_support,nf,show x i = (z i : ℚ) from rfl]
  have my : y ∈ kernel M := (kernel M).smul_mem _ hz.2.1
  have atom : Shared.PortSign.atom (kernel M) y := by
    refine ⟨my,fun h ↦ one_ne_zero (yf.symm.trans (congrFun h f)),?_⟩
    intro w hw sub
    refine ⟨w f,sub_eq_zero.mp ?_⟩
    by_contra ne
    have ss : support (w - w f • y) ⊆ support z := by
      rw [← sy]
      intro i hi
      by_contra e
      have w0 : w i = 0 := not_not.mp (fun n ↦ e (sub n))
      exact hi (by simp [w0,show y i = 0 from not_not.mp e])
    have eq := hz.2.2.2 _ ne ((kernel M).sub_mem hw ((kernel M).smul_mem _ my)) ss
    have nz : f ∈ support (w - w f • y) := eq.symm ▸ hf
    exact nz (by simp [yf])
  obtain ⟨B,hB,_,_,sub⟩ := extend (overQ M) hrow y atom f yf
  exact ⟨B,(propertiesOfTUMatrices_aux_basis B).mp hB,sy ▸ sub⟩

private theorem propertiesOfTUMatrices_aux_triangle (hM : TU M)
    (a b c : Fin n) (ht : GraphicHost.Triangle M {a,b,c}) :
    ∃ ε δ : ℤˣ, M.col c = (ε : ℤ) • M.col a + (δ : ℤ) • M.col b := by
  obtain ⟨card,dep,ind⟩ := ht
  have ab : a ≠ b := by
    rintro rfl
    simp only [Finset.insert_idem] at card
    exact (by have : ({a,c} : Finset _).card ≤ 2 := Finset.card_le_two; omega)
  have ac : a ≠ c := by
    rintro rfl
    rw [Finset.insert_eq_of_mem (by simp : a ∈ ({b,a} : Finset _))] at card
    have : ({b,a} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  have bc : b ≠ c := by
    rintro rfl
    rw [Finset.insert_eq_of_mem (by simp : b ∈ ({b} : Finset _))] at card
    have : ({a,b} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  let A := overQ M
  simp only [Finset.coe_insert, Finset.coe_singleton] at ind dep
  have hab : LinearIndepOn ℚ A.col {a,b} := ind _ (by simp only [Set.ssubset_def]; grind)
  have hca : LinearIndepOn ℚ A.col {c,a} := ind _ (by simp only [Set.ssubset_def]; grind)
  have hcb : LinearIndepOn ℚ A.col {c,b} := ind _ (by simp only [Set.ssubset_def]; grind)
  have nca : A.col c ∉ Submodule.span ℚ {A.col a} := by
    simpa using ((linearIndepOn_insert (show c ∉ ({a} : Set _) by simp [ac.symm])).mp hca).2
  have ncb : A.col c ∉ Submodule.span ℚ {A.col b} := by
    simpa using ((linearIndepOn_insert (show c ∉ ({b} : Set _) by simp [bc.symm])).mp hcb).2
  have mem : A.col c ∈ Submodule.span ℚ {A.col a,A.col b} := by
    by_contra hn
    apply dep
    rw [show ({a,b,c} : Set _) = insert c {a,b} by ext; simp; tauto,
      linearIndepOn_insert (by simp [ac.symm,bc.symm])]
    exact ⟨hab,by simpa using hn⟩
  obtain ⟨s,t,hst⟩ := Submodule.mem_span_pair.mp mem
  have sn : s ≠ 0 := by
    rintro rfl
    exact ncb (Submodule.mem_span_singleton.mpr ⟨t,by simpa using hst⟩)
  have tn : t ≠ 0 := by
    rintro rfl
    exact nca (Submodule.mem_span_singleton.mpr ⟨s,by simpa using hst⟩)
  let B : Fin 2 → Fin n := ![a,b]
  have li : LinearIndependent ℚ (A.submatrix id B).col := by
    have h := (linearIndepOn_pair_iff A.col ab.symm (hab.ne_zero (by simp : b ∈ ({a,b} : Set _)))).mp
      (by rw [Set.pair_comm]; exact hab)
    exact linearIndependent_fin2.mpr ⟨hab.ne_zero (by simp : b ∈ ({a,b} : Set _)),h⟩
  obtain ⟨I,hI⟩ := (BinaryMatroids.independent_iff_square _).mp li
  let L := M.submatrix I id
  have bas : basisAt (overQ L) B := hI
  obtain ⟨_,N,eq,tu⟩ := propertiesOfTUMatrices_aux_chart (show TU L from hM.submatrix _ _)
    B ((propertiesOfTUMatrices_aux_basis B).mp bas)
  have solve : (overQ L).submatrix id B *ᵥ ![s,t] = (overQ L).col c := by
    ext i
    simpa [mulVec,dotProduct,Fin.sum_univ_two,B,L,A,mul_comm, Matrix.col,overQ] using
      congrFun hst (I i)
  have val : (overQ N).col c = ![s,t] := by
    rw [eq,col_mul_eq_mulVec_col,← solve,mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr bas),one_mulVec]
  have v0 : (N 0 c : ℚ) = s := congrFun val 0
  have v1 : (N 1 c : ℚ) = t := congrFun val 1
  have unit (i : Fin 2) (h : (N i c : ℚ) ≠ 0) : IsUnit (N i c) := by
    have hle := (Polyhedra.sign_iff_abs_le _).mp (tu.apply i c)
    rw [Int.cast_ne_zero] at h
    rw [abs_le] at hle
    rw [Int.isUnit_iff]
    omega
  obtain ⟨ε,hε⟩ := unit 0 (v0.trans_ne sn)
  obtain ⟨δ,hδ⟩ := unit 1 (v1.trans_ne tn)
  refine ⟨ε,δ,?_⟩
  rw [← v0,← v1] at hst
  ext i
  rw [hε,hδ]
  have h : (N 0 c : ℚ) * M i a + (N 1 c : ℚ) * M i b = (M i c : ℚ) := congrFun hst i
  change M i c = N 0 c * M i a + N 1 c * M i b
  exact_mod_cast h.symm

end

/-- Lemma F.1 (Properties of TU matrices). With unit columns it suffices to check
full minors. A column basis of a full-row-rank TU matrix gives an integral TU chart
and ternary fundamental circuits, accounting for every circuit. Incidence columns
give a TU matrix. Reduction modulo two preserves nonsingularity and the column
matroid, separates nonparallel columns, and every triangle has a signed dependence. -/
theorem propertiesOfTUMatrices {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ) :
    (UnitColumns M → (∀ J : Fin p → Fin n,
      (M.submatrix id J).det ∈ Set.range SignType.cast) → TU M) ∧
    (TU M → LinearIndependent ℚ (overQ M).row →
      (∀ B, ColumnBasis M B →
        IsUnit (M.submatrix id B).det ∧
        (∃ N : Matrix (Fin p) (Fin n) ℤ,
          overQ N = ((overQ M).submatrix id B)⁻¹ * overQ M ∧ TU N) ∧
        ∀ f ∉ Set.range B, FundamentalCircuit M B f) ∧
      ∀ z, Circuit (kernel M) z → ∀ f ∈ Function.support z,
        ∃ B, ColumnBasis M B ∧ Function.support z ⊆ insert f (Set.range B)) ∧
    ((∀ j, IncidenceColumn (M.col j)) → TU M) ∧
    (TU M →
      let M₂ := M.map (Int.castRingHom (ZMod 2))
      (∀ k (I : Fin k → Fin p) (J : Fin k → Fin n),
        ((overQ M).submatrix I J).det ≠ 0 ↔ (M₂.submatrix I J).det ≠ 0) ∧
      (∀ S, LinearIndepOn ℚ (overQ M).col S ↔ LinearIndepOn (ZMod 2) M₂.col S) ∧
      (∀ a b, M.col a ≠ 0 → M.col b ≠ 0 →
        ¬ Parallel ((overQ M).col a) ((overQ M).col b) → M₂.col a ≠ M₂.col b) ∧
      ∀ a b c, GraphicHost.Triangle M {a, b, c} → ∃ ε δ : ℤˣ,
        M.col c = (ε : ℤ) • M.col a + (δ : ℤ) • M.col b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨I, hI⟩ h
    exact Shared.Saturation.isTotallyUnimodular_of_identity hI h
  · intro hM hrow
    constructor
    · intro B hB
      obtain ⟨hu,N,eq,tu⟩ := propertiesOfTUMatrices_aux_chart hM B hB
      exact ⟨hu, ⟨N,eq,tu⟩, propertiesOfTUMatrices_aux_fundamental B hB N eq tu⟩
    · exact propertiesOfTUMatrices_aux_extend hrow
  · intro cols
    unfold IncidenceColumn at cols
    choose u v huv using cols
    let G : Polyhedra.Digraph (p + 1) n := ⟨v, u⟩
    have eq : M = G.incidence.submatrix Fin.succ id := by
      ext i j
      exact huv j i
    rw [eq]
    exact (Polyhedra.incidence_tu G).submatrix _ _
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · intro k I J
      rw [← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero,
        ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det,
        ← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.linearIndependent_col_iff_isUnit]
      exact BinaryMatroids.tu_indep_iff (M.submatrix I J) (hM.submatrix I J)
    · intro S
      exact BinaryMatroids.tu_indep_iff (M.submatrix id (Subtype.val : S → Fin n))
        (hM.submatrix _ _)
    · refine ⟨?_, propertiesOfTUMatrices_aux_triangle hM⟩
      intro a b ha hb nonpar eq
      have nz (j) (h : M.col j ≠ 0) : (overQ M).col j ≠ 0 := by
        intro e
        apply h
        ext i
        exact Int.cast_eq_zero.mp (show (M i j : ℚ) = 0 from congrFun e i)
      have ab : a ≠ b := by
        rintro rfl
        exact nonpar ⟨nz _ ha,nz _ ha,1,by simp⟩
      have li : LinearIndepOn ℚ (overQ M).col {b,a} :=
        (linearIndepOn_pair_iff _ ab.symm (nz _ hb)).mpr
          fun t he ↦ nonpar ⟨nz _ ha,nz _ hb,t,he.symm⟩
      let S : Set (Fin n) := {b,a}
      have li' : LinearIndepOn (ZMod 2) (M.map (Int.castRingHom (ZMod 2))).col S :=
        (BinaryMatroids.tu_indep_iff (M.submatrix id (Subtype.val : S → Fin n))
          (hM.submatrix _ _)).mp li
      exact ab (li'.injOn (by simp [S] : a ∈ S) (by simp [S] : b ∈ S) eq)

end GroupOptimization.DeltaModularIP
end
