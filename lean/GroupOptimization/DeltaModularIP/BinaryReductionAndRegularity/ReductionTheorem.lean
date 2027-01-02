import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BoundedBranchWidth
import GroupOptimization.DeltaModularIP.Shared.Device.Steps

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

private theorem reductionTheorem_aux_internal (W : BinarySpace E) (h : InternalFour W) :
    InternallyFourConnected W :=
  ⟨⟨by rw [Nat.card_eq_fintype_card]; exact h.1, fun S ↦ by
    simpa only [Nat.card_coe_set_eq,conn_eq] using (h.2 S).1⟩,fun S ↦ by
    simpa only [Nat.card_coe_set_eq,conn_eq] using (h.2 S).2⟩

section CellBounds

open Binary Relations

variable {C M : Type} [Fintype C] [Fintype M]

private theorem reductionTheorem_aux_test {A : BinarySpace E} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} (cells : Pair.Cells A t f)
    {a : ℕ} (cost : ∀ c, regularDistance (project (A ⊓ LinearMap.ker f) (t ⁻¹' {c})) ≤ a) :
    Flag.InternalTest (A ⊓ LinearMap.ker f) (max (a+5) 6) :=
  Device.internal _ t _ _ cells.cutOrder_le cost (Device.cellTest _ _ _ cells)

omit [Fintype C] in
private theorem reductionTheorem_aux_project {A U : BinarySpace E} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} (cells : Pair.Cells A t f)
    (lo : A ⊓ LinearMap.ker f ≤ U) (hi : U ≤ A) (c : C) :
    regularDistance (project (A ⊓ LinearMap.ker f) (t ⁻¹' {c})) ≤ 2 + regularDistance U := by
  let S := t ⁻¹' {c}
  let J := A ⊓ LinearMap.ker f
  have hp : project U S ≤ project (Pair.onSet A S) S := by
    rintro _ ⟨x,hx,rfl⟩
    refine mem_project.mpr ⟨S.indicator x,Pair.mem_onSet.mpr
      ⟨cells.1 _ _ (hi hx),Set.support_indicator_subset⟩,?_⟩
    exact funext fun i ↦ Set.indicator_of_mem i.property x
  obtain ⟨W,hw,hf⟩ := cells.2.2 c
  have hs : Pair.Supported ((Pair.onSet A S).map f) W := by
    rintro _ ⟨x,hx,rfl⟩
    exact hf x (Pair.mem_onSet.mp hx).1 (Pair.mem_onSet.mp hx).2
  have rank : finrank (ZMod 2) ((Pair.onSet A S).map f) ≤ 2 := by
    refine (hs.finrank_even_le ?_).trans (by omega)
    rintro _ ⟨x,hx,rfl⟩
    exact cells.2.1 _ (Pair.mem_onSet.mp hx).1
  have he : finrank (ZMod 2) (sectionSpace J S) =
      finrank (ZMod 2) ↥(Pair.onSet A S ⊓ LinearMap.ker f) := by
    rw [finrank_sectionSpace_eq_finrank_inf_ker,Pair.onSet,inf_right_comm]
  have p := (Submodule.finrank_mono hp).trans (finrank_project_le (Pair.onSet A S) S)
  have q := finrank_map_add_finrank_inf_ker (Pair.onSet A S) f
  have r := Submodule.finrank_mono (sectionSpace_le_project J S)
  rw [he] at r
  apply (regularDistance_triangle (project J S) (project U S)).trans
  refine Nat.add_le_add ?_ (regularDistance_project_le _ _)
  rw [distance_of_le (project_mono lo S)]
  change finrank (ZMod 2) (project U S) - finrank (ZMod 2) (project J S) ≤ 2
  omega

omit [Fintype C] in
private theorem reductionTheorem_aux_frame (F : GraphicFrame E M C) {V : BinarySpace E}
    (rep : F.Represents V) (small : F.SmallCells) :
    ∃ (A : BinarySpace E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Pair.Cells A F.cell f ∧ Binary.dual V = A ⊓ LinearMap.ker f := by
  let L := Terminal.combination F.column
  let f := (LinearMap.fst _ _ _).comp L
  let g := (LinearMap.snd _ _ _).comp L
  have eval (x : Bits E) (φ : (Bits M × (∀ c, Bits (Fin (F.dim c)))) →ₗ[ZMod 2] ZMod 2) :
      φ (L x) = (fun e ↦ φ (F.column e)) ⬝ᵥ x := by
    simp [L,Terminal.combination,dotProduct,mul_comm]
  have ann (x : Bits E) : x ∈ Binary.dual V ↔ L x = 0 := by
    constructor
    · intro hx
      have all (φ : (Bits M × (∀ c, Bits (Fin (F.dim c)))) →ₗ[ZMod 2] ZMod 2) : φ (L x) = 0 := by
        rw [eval]
        exact mem_dual.mp hx _ ((rep _).mpr ⟨φ,fun _ ↦ rfl⟩)
      apply Prod.ext
      · exact funext fun j ↦ all ((LinearMap.proj j).comp (LinearMap.fst _ _ _))
      · exact funext fun c ↦ funext fun j ↦
          all { toFun := fun p ↦ p.2 c j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    · intro zero
      apply mem_dual.mpr
      intro y hy
      obtain ⟨φ,hφ⟩ := (rep _).mp hy
      rw [funext hφ,← eval,zero,map_zero]
  have sum (x : Bits E) : L x = ∑ e, x e • F.column e := by
    simp only [L,Terminal.combination,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply]
  refine ⟨LinearMap.ker g,f,⟨?_,?_,?_⟩,?_⟩
  · intro S x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext c
    have coord (y : Bits E) : g y c = ∑ e, y e • (F.column e).2 c := by
      change (L y).2 c = _
      rw [sum,Prod.snd_sum,Finset.sum_apply]
      rfl
    rw [coord,Pi.zero_apply]
    by_cases hc : c ∈ S
    · rw [← show (∑ e, x e • (F.column e).2 c) = 0 from (coord x).symm.trans (congrFun hx c)]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : F.cell e = c
      · rw [Set.indicator_of_mem (show e ∈ F.cell ⁻¹' S by simpa [h])]
      simp [F.privatePart _ _ h]
    · apply Finset.sum_eq_zero
      intro e _
      by_cases h : F.cell e = c
      · simp [Set.indicator,h,hc]
      simp [F.privatePart _ _ h]
  · intro x _
    change ∑ v, (L x).1 v = 0
    rw [sum,Prod.fst_sum]
    simp only [Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun e _ ↦ by rw [← Finset.mul_sum,F.even,mul_zero])
  · intro c
    obtain ⟨T,card,rule⟩ := small c
    refine ⟨T,by rwa [Nat.card_coe_set_eq],fun x hx sub ↦ ?_⟩
    have eq : (∑ e ∈ (support x).toFinset, F.column e) = L x := by
      rw [sum]
      have ones (e) (he : e ∈ (support x).toFinset) : x e = 1 :=
        (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ (Set.mem_toFinset.mp he)
      exact (Finset.sum_congr rfl (fun e he ↦ by rw [ones e he,one_smul])).trans
        (Finset.sum_subset (Finset.subset_univ _) fun e _ off ↦ by
          have h : x e = 0 := not_not.mp fun ne ↦ off (Set.mem_toFinset.mpr ne)
          rw [h,zero_smul])
    have bound := rule _ (fun e he ↦ sub (Set.mem_toFinset.mp he))
      (by rw [eq]; exact LinearMap.mem_ker.mp hx)
    rw [eq] at bound
    exact bound
  · ext x
    rw [ann,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,Prod.ext_iff]
    exact and_comm

end CellBounds

section RowExtension

open Binary Relations

private theorem reductionTheorem_aux_dual {I : Type} (M : Matrix I E (ZMod 2)) :
    Binary.dual (Submodule.span (ZMod 2) (Set.range M.row)) = LinearMap.ker M.mulVecLin := by
  ext z
  rw [mem_dual,LinearMap.mem_ker]
  constructor
  · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact congrFun h i
    | zero => simp
    | add x y _ _ ix iy => rw [add_dotProduct,ix,iy,zero_add]
    | smul c y _ iy => rw [smul_dotProduct,iy,smul_zero]

private theorem reductionTheorem_aux_pad {s : ℕ} (P : Matrix (Fin s) E (ZMod 2)) (U : BinarySpace E)
    (small : ∀ z, Elementary U z → (support (P *ᵥ z)).ncard ≤ 2) :
    ∃ f : Bits E →ₗ[ZMod 2] Bits (Fin s ⊕ Fin 4),
      Pair.Mapping U f ∧ LinearMap.ker f = LinearMap.ker P.mulVecLin := by
  let F : Fin s → Bits E →ₗ[ZMod 2] ZMod 2 := fun i ↦ (LinearMap.proj i).comp P.mulVecLin
  let f := LinearMap.pi (Sum.elim F (fun i : Fin 4 ↦ if i = 0 then ∑ j, F j else 0))
  have left (z : Bits E) (i : Fin s) : f z (.inl i) = (P *ᵥ z) i := rfl
  have right (z : Bits E) (i : Fin 4) :
      f z (.inr i) = if i = 0 then ∑ j, (P *ᵥ z) j else 0 := by
    by_cases h : i = 0 <;> simp [f,h,F]
  have even (z : Bits E) : ∑ i, f z i = 0 := by
    rw [Fintype.sum_sum_type]
    simp [left,right,CharTwo.add_self_eq_zero]
  refine ⟨f,⟨fun z _ ↦ even z,?_⟩,?_⟩
  · intro z hz
    apply Pair.support_le_two (even z)
    have sub : support (f z) ⊆ insert (.inr 0) (Sum.inl '' support (P *ᵥ z)) := by
      rintro (i|j) h
      · exact .inr ⟨i,h,rfl⟩
      · by_cases eq : j = 0
        · exact .inl (by rw [eq])
        · exact (h (by rw [right,ite_eq_right eq])).elim
    rw [Nat.card_coe_set_eq]
    apply (Set.ncard_le_ncard sub).trans
    apply (Set.ncard_insert_le _ _).trans
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    exact Nat.succ_le_succ (small z hz)
  · ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply]
    constructor
    · exact fun h ↦ funext fun i ↦ congrFun h (.inl i)
    · intro h
      funext i
      cases i <;> simp [left,right,h]

private theorem reductionTheorem_aux_added (U : BinarySpace E) {a : ℕ} (h : AddedRows U a) :
    Flag.InternalTest (Binary.dual U) (max (2+a+5) 6) := by
  obtain ⟨r,s,M,P,rfl,close,small⟩ := h
  let A := LinearMap.ker M.mulVecLin
  have cost : regularDistance A ≤ a := by
    unfold A
    rw [← reductionTheorem_aux_dual,regularDistance_dual]
    exact close
  obtain ⟨f,pair,ker⟩ := reductionTheorem_aux_pad P A small
  have ind : Clique.Independent A (fun _ ↦ ()) := by
    intro S x hx
    by_cases h : () ∈ S
    · simpa [Set.indicator,h] using hx
    · have eq : ((fun _ : E ↦ ()) ⁻¹' S).indicator x = 0 := by ext; simp [Set.indicator,h]
      rw [eq]; exact A.zero_mem
  obtain ⟨J,V,_,_,t,B,u,_,render,cells⟩ :=
    Terminal.extending (fun _ ↦ ()) A f (by simp) ind pair
  have eq : LinearMap.ker (Matrix.fromRows M P).mulVecLin = B ⊓ LinearMap.ker u := by
    have split : LinearMap.ker (Matrix.fromRows M P).mulVecLin = A ⊓ LinearMap.ker P.mulVecLin := by
      ext x
      unfold A
      rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.mem_ker]
      exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (.inl i),funext fun i ↦ congrFun h (.inr i)⟩,
        fun h ↦ by
          funext i
          cases i with
          | inl j => exact congrFun h.1 j
          | inr j => exact congrFun h.2 j⟩
    rw [split,← ker]
    ext x
    simpa only [Submodule.mem_inf,LinearMap.mem_ker,map_zero] using (render x 0).symm
  have lo : B ⊓ LinearMap.ker u ≤ A := fun x hx ↦
    ((render x 0).mp ⟨hx.1,by rw [map_zero]; exact LinearMap.mem_ker.mp hx.2⟩).1
  have hi : A ≤ B := fun x hx ↦ ((render x (f x)).mpr ⟨hx,rfl⟩).1
  rw [reductionTheorem_aux_dual,eq]
  apply reductionTheorem_aux_test (t := t) (A := B) (f := u) (a := 2+a) cells
  intro c
  exact (reductionTheorem_aux_project (t := t) (f := u) cells lo hi c).trans (Nat.add_le_add_left cost 2)

end RowExtension

/-- Theorem 6.10 (Reduction theorem). Under the layer bound any of four hypotheses
gives one uniform distance bound. The branch-width case also gives the explicit
bound 2ka. -/
theorem reductionTheorem (k a : ℕ) :
    ∃ B : ℕ, ∀ {E : Type} [Fintype E] (V : BinarySpace E), layers V ≤ k →
      (((∀ {X : Type} [Fintype X] (W : BinarySpace X), CoordinateMinor V W →
          InternallyFourConnected W → dreg W ≤ a) ∨
        branchWidth V ≤ a ∨ NearFrame V a ∨ AddedRows V a) → dreg V ≤ B) ∧
      (branchWidth V ≤ a → dreg V ≤ 2 * k * a) := by
  obtain ⟨b,internal⟩ := Flag.internalBound k a
  have width {X : Type} [Fintype X] (U : BinarySpace X) (h : layers U ≤ k) (w : branchWidth U ≤ a) :
      dreg U ≤ 2 * k * a :=
    (boundedBranchWidth U).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) w)
  suffices extra : ∃ c, ∀ {X : Type} [Fintype X] (U : BinarySpace X), layers U ≤ k →
      NearFrame U a ∨ AddedRows U a → dreg U ≤ c by
    obtain ⟨c,hc⟩ := extra
    refine ⟨max b (max (2*k*a) c),?_⟩
    intro X _ U h
    refine ⟨?_,width U h⟩
    rintro (connected|w|other)
    · apply le_trans _ (le_max_left _ _)
      apply internal U h
      intro Y _ W minor four
      exact connected W ((coordinateMinor_iff_hasMinor _ _).mpr minor.has)
        (reductionTheorem_aux_internal W four)
    · exact (width U h w).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hc U h other).trans ((le_max_right _ _).trans (le_max_right _ _))
  let d := max a (2 * (k + 2*a) * a)
  obtain ⟨p,hp⟩ := Flag.internalBound (k + 2*a) (max (2+d+5) 6)
  obtain ⟨q,hq⟩ := Flag.internalBound k (max (2+a+5) 6)
  refine ⟨max (a+p) q,?_⟩
  intro X _ U layersU alt
  rcases alt with ⟨W,M,C,_,_,F,rep,cells,edit,cost⟩ | added
  · have flags : layers W ≤ k + 2*a :=
      Device.Polarity.flags (U := U) (.inl rfl) edit layersU
    obtain ⟨A,f,data,eq⟩ := reductionTheorem_aux_frame F rep cells
    have low : dreg W ≤ p := by
      rw [dreg_eq,← Binary.regularDistance_dual,eq]
      apply hp
      · rw [← eq,Flag.dual_eq]
        exact flags
      apply reductionTheorem_aux_test data
      intro c
      rw [← eq,← Binary.dual_sectionSpace,Binary.regularDistance_dual]
      let S := F.cell ⁻¹' {c}
      have cut : Binary.cutOrder W S ≤ 2 := by
        rw [← Binary.cutOrder_dual,eq]
        exact data.cutOrder_le c
      apply (Binary.regularDistance_triangle (Binary.sectionSpace W S) (Binary.project W S)).trans
      rw [← Binary.cutOrder_eq_distance]
      refine Nat.add_le_add cut ?_
      rcases cost c with close|thin
      · exact close.trans (le_max_left _ _)
      · have sub := (Nat.le_add_right _ _).trans (Flag.concat W (F.cell ⁻¹' {c}))
        exact ((boundedBranchWidth _).trans (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (sub.trans flags)) thin)).trans (le_max_right _ _)
    exact ((Binary.regularDistance_triangle U W).trans (Nat.add_le_add edit low)).trans
      (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    rw [dreg_eq,← Binary.regularDistance_dual]
    exact hq _ (by rw [Flag.dual_eq]; exact layersU) (reductionTheorem_aux_added U added)

end GroupOptimization.DeltaModularIP
end
