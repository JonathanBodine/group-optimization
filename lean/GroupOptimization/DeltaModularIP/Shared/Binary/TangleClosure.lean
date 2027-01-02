import GroupOptimization.DeltaModularIP.Shared.Replication.Read
import GroupOptimization.TU.Basic

/-! # Direct sums as products and as spaces on the two shores of a cut -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module Replication

variable {K ι κ : Type} [Field K]
variable {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}

theorem mem_directSum {x : ι ⊕ κ → K} :
    x ∈ directSum U V ↔ x ∘ Sum.inl ∈ U ∧ x ∘ Sum.inr ∈ V := Iff.rfl

/-- Put the two components of a product side by side. -/
def joinWords (K ι κ : Type) [Field K] : ((ι → K) × (κ → K)) →ₗ[K] (ι ⊕ κ → K) where
  toFun p := Sum.elim p.1 p.2
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

theorem joinWords_injective : Function.Injective (joinWords K ι κ) := by
  intro x y h
  exact Prod.ext (funext fun i ↦ congrFun h (.inl i)) (funext fun i ↦ congrFun h (.inr i))

variable (U V)

theorem directSum_eq_map_prod :
    directSum U V = (U.prod V).map (joinWords K ι κ) := by
  ext x
  constructor
  · intro hx
    refine ⟨(x ∘ Sum.inl,x ∘ Sum.inr),mem_directSum.mp hx,?_⟩
    funext j
    cases j <;> rfl
  · rintro ⟨p,hp,rfl⟩
    exact hp

theorem finrank_directSum [Fintype ι] [Fintype κ] :
    finrank K (directSum U V) = finrank K U + finrank K V := by
  rw [directSum_eq_map_prod,← (Submodule.equivMapOfInjective _ joinWords_injective
    (U.prod V)).finrank_eq,(U.prodEquiv V).finrank_eq,Module.finrank_prod]

section Cut

variable {S : Set ι} {X : Submodule K (S → K)} {Y : Submodule K (↥(Sᶜ) → K)}

theorem mem_cutSum {x : ι → K} :
    x ∈ cutSum S X Y ↔ restrictCoords K S x ∈ X ∧ restrictCoords K Sᶜ x ∈ Y := Iff.rfl

variable (S X Y)

/-- Relabelling the cut by two disjoint sets of labels gives the direct sum. -/
theorem copies_cutSum [DecidablePred (· ∈ S)] :
    copies (cutSum S X Y) (Equiv.Set.sumCompl S) = directSum X Y := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    let e := Equiv.Set.sumCompl S
    have he : read K e (x ∘ e.symm) = x := funext fun j ↦ congrArg x (e.symm_apply_apply j)
    exact ⟨x ∘ e.symm,show read K e (x ∘ e.symm) ∈ directSum X Y by rwa [he],he⟩

theorem finrank_cutSum [Fintype ι] :
    finrank K (cutSum S X Y) = finrank K X + finrank K Y := by
  classical
  rw [← finrank_directSum X Y,← copies_cutSum]
  exact (Submodule.equivMapOfInjective _
    (read_injective (Equiv.Set.sumCompl S).surjective) _).finrank_eq

end Cut

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Regularity of direct sums and parallel extensions

The block diagonal TU theorem is from Paper II. The remaining step is
identifying the binary span of its rows.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Matrix Replication

variable {ι κ : Type} {r s : ℕ}

/-- Reindex the block rows so they can serve as a regularity witness. -/
theorem rowSpace_blockDiagonal (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    rowSpace ((fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id) =
      directSum (rowSpace A) (rowSpace B) := by
  let T := (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id
  let F := Int.castRingHom (ZMod 2)
  let l := (joinWords (ZMod 2) ι κ).comp (LinearMap.inl _ _ _)
  let q := (joinWords (ZMod 2) ι κ).comp (LinearMap.inr _ _ _)
  have hl (i : Fin r) :
      (T.map F).row (finSumFinEquiv (.inl i)) = l ((A.map F).row i) := by
    funext j
    cases j <;> simp [T,F,l,joinWords]
  have hq (i : Fin s) :
      (T.map F).row (finSumFinEquiv (.inr i)) = q ((B.map F).row i) := by
    funext j
    cases j <;> simp [T,F,q,joinWords]
  change rowSpace T = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (T.map F).row i ∈ _
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j =>
      rw [hl]
      exact mem_directSum.mpr ⟨Submodule.subset_span ⟨j,rfl⟩,(rowSpace B).zero_mem⟩
    | inr j =>
      rw [hq]
      exact mem_directSum.mpr ⟨(rowSpace A).zero_mem,Submodule.subset_span ⟨j,rfl⟩⟩
  · have hA : rowSpace A ≤ (rowSpace T).comap l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,hl i⟩
    have hB : rowSpace B ≤ (rowSpace T).comap q := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨_,hq i⟩
    rw [directSum_eq_map_prod]
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : (x,y) = (x,0) + (0,y) := by simp
    rw [he,map_add]
    exact (rowSpace T).add_mem (hA hx) (hB hy)

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Regular.directSum (hU : Regular U) (hV : Regular V) :
    Regular (Binary.directSum U V) := by
  obtain ⟨r,A,hA,rfl⟩ := hU
  obtain ⟨s,B,hB,rfl⟩ := hV
  exact ⟨r+s,_,(Polyhedra.tu_block_diagonal hA hB).submatrix _ _,rowSpace_blockDiagonal A B⟩

theorem Regular.parallelExtension (h : Regular U) (i : ι) :
    Regular (Binary.parallelExtension U i) :=
  regular _ h

theorem Regular.cutSum {S : Set ι} {X : Submodule (ZMod 2) (S → ZMod 2)}
    {Y : Submodule (ZMod 2) (↥(Sᶜ) → ZMod 2)} (hX : Regular X) (hY : Regular Y) :
    Regular (Binary.cutSum S X Y) := by
  classical
  have h := hX.directSum hY
  rw [← copies_cutSum] at h
  have hinv : Function.RightInverse (Equiv.Set.sumCompl S).symm (Equiv.Set.sumCompl S) :=
    (Equiv.Set.sumCompl S).apply_symm_apply
  simpa only [copies_leftInverse _ hinv] using regular (Equiv.Set.sumCompl S).symm h

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Subadditivity of binary distance to regularity

This is the direct-sum comparison used in the descent.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Replication

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ]

/-- Change one factor at a time, leaving the other factor fixed. -/
theorem distance_directSum_le (U U' : Submodule K (ι → K)) (V V' : Submodule K (κ → K)) :
    distance (directSum U V) (directSum U' V') ≤ distance U U' + distance V V' := by
  rw [directSum_eq_map_prod,directSum_eq_map_prod]
  apply (distance_map_le _ _ _).trans
  simpa only [distance_prod_right,distance_prod_left] using
    distance_triangle (U.prod V) (U'.prod V) (U'.prod V')

theorem regularDistance_directSum_le (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    regularDistance (directSum U V) ≤ regularDistance U + regularDistance V := by
  obtain ⟨X,hX,hUX⟩ := exists_closest U
  obtain ⟨Y,hY,hVY⟩ := exists_closest V
  rw [← hUX,← hVY]
  exact ((hX.directSum hY).bound _).trans (distance_directSum_le _ _ _ _)

theorem regularDistance_cutSum_le (S : Set ι) (X : Submodule (ZMod 2) (S → ZMod 2))
    (Y : Submodule (ZMod 2) (↥(Sᶜ) → ZMod 2)) :
    regularDistance (cutSum S X Y) ≤ regularDistance X + regularDistance Y := by
  classical
  rw [← regularDistance_copies (Equiv.Set.sumCompl S).surjective,copies_cutSum]
  exact regularDistance_directSum_le X Y

@[simp] theorem regularDistance_parallelExtension (U : Submodule (ZMod 2) (ι → ZMod 2))
    (i : ι) : regularDistance (parallelExtension U i) = regularDistance U :=
  regularDistance_copies (π := Sum.elim id (fun _ : Unit ↦ i)) (fun j ↦ ⟨.inl j,rfl⟩) U

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Restricting the two summands independently -/


/-! # Submodularity from kernels of restriction

Pinning a union intersects the two pinned spaces. Pinning the
intersection retains their sum. Rank-nullity therefore makes projection
rank submodular, and adding this inequality on both shores gives the
cut inequality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

variable {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)) (X Y : Set ι)

theorem finrank_project_submodular :
    finrank K (project U (X ∪ Y)) + finrank K (project U (X ∩ Y)) ≤
      finrank K (project U X) + finrank K (project U Y) := by
  classical
  let Z := fun S : Set ι ↦ U ⊓ LinearMap.ker (restrictCoords K S)
  have rank (S : Set ι) : finrank K (project U S) + finrank K (Z S) = finrank K U :=
    finrank_map_add_finrank_inf_ker U (restrictCoords K S)
  have anti : Antitone Z := by
    intro S T h x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr (funext fun i ↦
      congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h i.property⟩)⟩
  have join : Z X ⊔ Z Y ≤ Z (X ∩ Y) :=
    sup_le (anti Set.inter_subset_left) (anti Set.inter_subset_right)
  have meet : Z X ⊓ Z Y ≤ Z (X ∪ Y) := by
    intro x hx
    refine ⟨hx.1.1,LinearMap.mem_ker.mpr ?_⟩
    funext i
    rcases i.property with hi | hi
    · exact congrFun (LinearMap.mem_ker.mp hx.1.2) ⟨i,hi⟩
    exact congrFun (LinearMap.mem_ker.mp hx.2.2) ⟨i,hi⟩
  have := Submodule.finrank_mono join
  have := Submodule.finrank_mono meet
  have := Submodule.finrank_sup_add_finrank_inf_eq (Z X) (Z Y)
  have := rank X
  have := rank Y
  have := rank (X ∪ Y)
  have := rank (X ∩ Y)
  omega

theorem cutOrder_submodular :
    cutOrder U (X ∪ Y) + cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y := by
  have := finrank_project_submodular U X Y
  have opp := finrank_project_submodular U Xᶜ Yᶜ
  rw [← Set.compl_inter, ← Set.compl_union] at opp
  have := cutOrder_add_finrank U X
  have := cutOrder_add_finrank U Y
  have := cutOrder_add_finrank U (X ∪ Y)
  have := cutOrder_add_finrank U (X ∩ Y)
  omega

theorem cutOrder_posimodular :
    cutOrder U (X \ Y) + cutOrder U (Y \ X) ≤ cutOrder U X + cutOrder U Y := by
  have h := cutOrder_submodular U X Yᶜ
  rw [← cutOrder_compl U (X ∪ Yᶜ), Set.compl_union, compl_compl, cutOrder_compl U Y,
    Set.inter_comm Xᶜ Y, add_comm] at h
  exact h

theorem cutOrder_union_le : cutOrder U (X ∪ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_right ..).trans (cutOrder_submodular U X Y)

theorem cutOrder_inter_le : cutOrder U (X ∩ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_left ..).trans (cutOrder_submodular U X Y)

theorem cutOrder_diff_le : cutOrder U (X \ Y) ≤ cutOrder U X + cutOrder U Y :=
  (Nat.le_add_right ..).trans (cutOrder_posimodular U X Y)

@[simp] theorem cutOrder_empty : cutOrder U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using cutOrder_le_card U ∅)

@[simp] theorem cutOrder_univ : cutOrder U Set.univ = 0 := by
  simpa using cutOrder_compl U ∅

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Testing a cut by independent linear forms -/

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

/-- The forms vanish on the section and can be set independently on
the projection, as witnessed by one word per coordinate vector. -/
theorem card_le_cutOrder_of_forms {K E I : Type} [Field K] [Fintype E] [Fintype I]
    [DecidableEq I] (U : Submodule K (E → K)) (S : Set E)
    (z : I → (S → K) →ₗ[K] K)
    (h₀ : ∀ x ∈ sectionSpace U S, ∀ i, z i x = 0)
    (h₁ : ∀ i, ∃ x ∈ U, ∀ j, z j (restrictCoords K S x) = if i = j then 1 else 0) :
    Nat.card I ≤ cutOrder U S := by
  let f := LinearMap.pi z
  have hs : (project U S).map f = ⊤ := by
    choose x hx he using h₁
    apply top_unique
    intro b _
    refine ⟨_,mem_project.mpr ⟨_,U.sum_mem
      (fun i (_ : i ∈ Finset.univ) ↦ U.smul_mem (b i) (hx i)),rfl⟩,?_⟩
    funext j
    change z j (restrictCoords K S (∑ i, b i • x i)) = b j
    simp [map_sum,map_smul,he]
  have hk : sectionSpace U S ≤ project U S ⊓ LinearMap.ker f := by
    refine le_inf (sectionSpace_le_project _ _) (fun x hx ↦ LinearMap.mem_ker.mpr ?_)
    exact funext (h₀ x hx)
  have h := finrank_map_add_finrank_inf_ker (project U S) f
  rw [hs,finrank_top,finrank_pi] at h
  have := Submodule.finrank_mono hk
  have := cutOrder_add_finrank_sectionSpace U S
  rw [Nat.card_eq_fintype_card]
  omega

end GroupOptimization.DeltaModularIP.Shared.Binary
