import GeneralDeltaIP.Paper2.FlagChoice

/-! # Triangular elimination over the full integral lattice -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

theorem int_of_row {L : Submodule ℚ (Fin n → ℚ)} {t : ℕ} (b : Basis (Fin t) ℤ (integralPoints L)) :
    Submodule.span ℤ (Set.range fun i ↦ (b i).val) = integralPoints L := by
  change Submodule.span ℤ (Set.range ((integralPoints L).subtype ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

theorem basis_of_int {L : Submodule ℚ (Fin n → ℚ)} {J : Type} [Fintype J]
    (v : J → Fin n → ℤ) (dim : Fintype.card J = finrank ℚ L)
    (sp : Submodule.span ℤ (Set.range v) = integralPoints L) :
    ∃ B : Basis J ℤ (integralPoints L), ∀ j, (B j).val = v j := by
  let w := fun j ↦ (⟨v j,sp.le (Submodule.subset_span ⟨j,rfl⟩)⟩ : integralPoints L)
  have h : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    apply (Submodule.map_le_map_iff_of_injective (integralPoints L).subtype_injective _ _).mp
    rw [Submodule.map_subtype_top,Submodule.map_span,← Set.range_comp]
    exact sp.ge
  have hc : Fintype.card J = finrank ℤ (integralPoints L) := by rw [finrank_integralPoints,dim]
  refine ⟨Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank h hc) h,fun j ↦ ?_⟩
  rw [Basis.mk_apply]

namespace Frame
variable {F : Frame X Y h k r} (b : F.Bound D)

theorem row_mem (j) : U b j ∈ integralPoints Y := by
  change intVec ℚ (U b j) ∈ Y
  rw [cast_U]
  exact in_space b j

theorem erase_step {i : Fin r} {y : Fin n → ℤ} (hy : y ∈ integralPoints Y)
    (prev : ∀ j, j < i → F.coord (intVec ℚ y) j = 0) :
    ∃ m : ℤ, ∀ j, j ≤ i → F.coord (intVec ℚ (y - m • U b i)) j = 0 := by
  let x := intVec ℚ y
  let v := chosen b i
  let m := ⌊F.coord x i / F.coord v i⌋
  let z := y - m • U b i
  have hz : z ∈ integralPoints Y :=
    (integralPoints Y).sub_mem hy ((integralPoints Y).smul_mem _ (row_mem b i))
  have he : intVec ℚ z = x - (m : ℚ) • v := by
    unfold v
    rw [← cast_U]
    ext j
    simp [intVec,x,z]
  have eq : F.coord (intVec ℚ z) = F.coord x - (m : ℚ) • F.coord v := by
    rw [he,F.coord_sub,F.coord_smul]
  have hl : F.Leads i v := (wins b i).1.2
  have aux (j : Fin r) (hj : j < i) : F.coord (intVec ℚ z) j = 0 := by
    rw [eq,Pi.sub_apply,prev j hj,Pi.smul_apply,hl.1 j hj,smul_zero,sub_zero]
  refine ⟨m,fun j hj ↦ (lt_or_eq_of_le hj).elim (aux j) fun hj' ↦ ?_⟩
  subst j
  have ihn : 0 ≤ F.coord (intVec ℚ z) i := by
    rw [eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact Int.sub_floor_div_mul_nonneg _ hl.2
  apply le_antisymm _ ihn
  by_contra! pos
  have ge : F.coord v i ≤ F.coord (intVec ℚ z) i :=
    minimal b i hz ⟨z,rfl⟩ ⟨aux,pos⟩
  have lt : F.coord x i < ((m : ℚ) + 1) * F.coord v i :=
    (div_lt_iff₀ hl.2).mp (Int.lt_floor_add_one _)
  rw [eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ge
  linarith

theorem generate {M : Submodule ℤ (Fin n → ℤ)}
    (inc : integralPoints X ≤ M) (rows : ∀ j, U b j ∈ M) :
    integralPoints Y ≤ M := by
  suffices h : ∀ t : ℕ, t ≤ r → ∀ y ∈ integralPoints Y,
      (∀ j : Fin r, j.val < r-t → F.coord (intVec ℚ y) j = 0) → y ∈ M from
    fun y hy ↦ h r le_rfl y hy (by simp)
  intro t
  induction t with
  | zero =>
    intro _ y hy prev
    apply inc
    exact (F.zero_iff (y := intVec ℚ y) hy).mp (funext fun i ↦ prev i i.isLt)
  | succ t ih =>
    intro ht y hy prev
    let i : Fin r := ⟨r-(t+1),by omega⟩
    obtain ⟨m,hm⟩ := erase_step b (i := i) hy (fun j hj ↦ prev j hj)
    have hz := (integralPoints Y).sub_mem hy ((integralPoints Y).smul_mem m (row_mem b i))
    have x := ih (by omega) _ hz (fun j hj ↦ hm j (show j.val ≤ r-(t+1) by omega))
    simpa using M.add_mem x (M.smul_mem m (rows i))

theorem extends_all : Extends X Y (U b) := by
  refine ⟨fun i j ↦ (norm b i j).1,fun h i j ↦ (norm b i j).2 h,?_⟩
  intro t a
  let v := Sum.elim (fun j ↦ (a j).val) (fun j ↦ U b j)
  have dim : Fintype.card (Fin t ⊕ Fin r) = finrank ℚ Y := by
    have eq := finrank_eq_card_basis a
    rw [finrank_integralPoints,F.A.dim,Fintype.card_fin] at eq
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← eq,F.dim,F.B.dim]
  have sp : Submodule.span ℤ (Set.range v) = integralPoints Y := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (generate b ?_ ?_)
    · rintro _ ⟨i|j,rfl⟩
      · exact F.sub (mem_integralPoints.mp (a i).property)
      · exact row_mem b j
    · rw [← int_of_row a]
      exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inl i,rfl⟩)
    · exact fun j ↦ Submodule.subset_span ⟨Sum.inr j,rfl⟩
  obtain ⟨B,hB⟩ := basis_of_int v dim sp
  exact ⟨B,fun i ↦ hB (.inl i),fun j ↦ hB (.inr j)⟩

end Frame
end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
