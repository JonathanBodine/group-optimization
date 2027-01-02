import GroupOptimization.DeltaModularIP.GraphicHostReduction.FirstConfigurationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Coordinates

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)

def absorption_aux_index (D : Coordinates H X ν) :
    Fin (privateSize H X ν .Y + ν) → Fin H.d :=
  Fin.append (fun i ↦ D.pos (.inl ⟨.Y,i⟩)) (fun j ↦ D.pos (.inr j))

def absorption_aux_project :=
  (read ℚ (absorption_aux_index D)).comp (overQ D.Q)⁻¹.mulVecLin

theorem absorption_aux_apply (u : Fin H.d → ℚ) :
    (absorption_aux_project D u) ∘ finSumFinEquiv = D.onSide .Y u := by
  ext (i|i) <;> simp [absorption_aux_project,absorption_aux_index,read,onSide,part,common]

private theorem absorption_aux_inj (dim : finrank ℚ (shared H X) = ν) :
    Set.InjOn (absorption_aux_project D) (spanOf (overQ H.C) Xᶜ : Set (Fin H.d → ℚ)) := by
  intro u hu v hv eq
  have e := congrArg (· ∘ finSumFinEquiv) eq
  rw [absorption_aux_apply,absorption_aux_apply] at e
  apply privateBasesAndResiduals_aux_eq D
  · rintro (_|_)
    · rw [privateBasesAndResiduals_aux_other D dim (Z := .Y) (by intro h; cases h) hu,
        privateBasesAndResiduals_aux_other D dim (Z := .Y) (by intro h; cases h) hv]
    exact funext fun i ↦ congrFun e (.inl i)
  exact funext fun i ↦ congrFun e (.inr i)

theorem absorption_aux_anchors (hy : SpansAnchors H Xᶜ) (ξ : zeroSum m) :
    H.ω ξ ∈ spanOf (overQ H.C) Xᶜ := by
  by_cases hm : Nonempty (Fin m)
  · let k := Classical.choice hm
    have inside (i) : H.ω (difference i k) ∈ spanOf (overQ H.C) Xᶜ := by
      rcases lt_trichotomy i k with h|h|h
      · exact (coordinatesAtASeparation_aux_anchor H Xᶜ _ _ h).mpr (hy _ _ h)
      · rw [h,show difference k k = 0 from Subtype.ext (sub_self _),map_zero]
        exact Submodule.zero_mem _
      · rw [coordinatesAtASeparation_aux_rev]
        exact Submodule.neg_mem _ ((coordinatesAtASeparation_aux_anchor H Xᶜ _ _ h).mpr (hy _ _ h))
    have e : ξ = ∑ i, ξ.val i • difference i k := by
      apply Subtype.ext
      change ξ.val = (zeroSum m).subtype (∑ i, ξ.val i • difference i k)
      rw [map_sum]
      simp_rw [map_smul]
      have zero : ∑ i, ξ.val i = 0 := ξ.property
      ext j
      simp [difference,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib,
        Pi.single_apply,zero]
    rw [e,map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (inside i)
  have eq : ξ = 0 := Subtype.ext (funext fun i ↦ (hm ⟨i⟩).elim)
  rw [eq,map_zero]
  exact Submodule.zero_mem _

def absorption_aux_pool (D : Coordinates H X ν) (η : ℤˣ) :=
  Xᶜ.image (overQ H.C).col ∪ D.T η

def absorption_aux_entries (D : Coordinates H X ν) (η : ℤˣ) :=
  (List.ofFn fun i ↦ (overQ H.C).col (Xᶜ.orderEmbOfFin rfl i)) ++ D.separatorColumns η

theorem absorption_aux_mem (η : ℤˣ) (u) :
    u ∈ absorption_aux_entries D η ↔ u ∈ absorption_aux_pool D η := by
  simp only [absorption_aux_entries,absorption_aux_pool,List.mem_append,List.mem_ofFn,
    T,Finset.mem_union,Finset.mem_image,List.mem_toFinset]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,Finset.orderEmbOfFin_mem _ _ i,rfl⟩
  rintro ⟨j,hj,rfl⟩
  have hit : j ∈ Set.range (Xᶜ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hj
  obtain ⟨i,rfl⟩ := hit
  exact ⟨i,rfl⟩

def absorption_aux_raw (D : Coordinates H X ν) (η : ℤˣ) :=
  Matrix.of fun i j ↦ absorption_aux_project D ((absorption_aux_entries D η).get j) i

def absorption_aux_C (D : Coordinates H X ν) (η : ℤˣ) :=
  (absorption_aux_raw D η).map Rat.num

private theorem absorption_aux_rawTU (η : ℤˣ) (sep : D.Separator η) :
    (absorption_aux_raw D η).IsTotallyUnimodular ∧ UnitColumns (absorption_aux_raw D η) := by
  let L := absorption_aux_entries D η
  let f : Fin L.length → ↥(absorption_aux_pool D η) :=
    fun j ↦ ⟨_,(absorption_aux_mem D η _).mp (List.get_mem L j)⟩
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨i,h⟩ := List.mem_iff_get.mp ((absorption_aux_mem D η _).mpr u.property)
    exact ⟨i,Subtype.ext h⟩
  have eq : absorption_aux_raw D η = (D.plus .Y η).submatrix finSumFinEquiv.symm f := by
    ext i j
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective i
    erw [submatrix_apply,Equiv.symm_apply_apply]
    exact congrFun (absorption_aux_apply D (L.get j)) k
  rw [eq]
  obtain ⟨tu,g,hg⟩ := sep.2.1 .Y
  refine ⟨tu.submatrix _ _,?_⟩
  choose k hk using fun i ↦ onto (g (finSumFinEquiv.symm i))
  refine ⟨k,?_⟩
  ext i j
  erw [submatrix_apply,submatrix_apply,hk]
  change ((D.plus .Y η).submatrix id g) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  rw [hg]
  simp [Matrix.one_apply]

theorem absorption_aux_cast (η : ℤˣ) (sep : D.Separator η) :
    overQ (absorption_aux_C D η) = absorption_aux_raw D η := by
  ext i j
  change ((absorption_aux_raw D η i j).num : ℚ) = _
  obtain ⟨s,h⟩ := (absorption_aux_rawTU D η sep).1.apply i j
  rw [← h]
  cases s <;> norm_num

private theorem absorption_aux_unit (η : ℤˣ) (sep : D.Separator η) : UnitColumns (absorption_aux_C D η) := by
  obtain ⟨g,hg⟩ := (absorption_aux_rawTU D η sep).2
  refine ⟨g,?_⟩
  ext i j
  change (((absorption_aux_raw D η).submatrix id g) i j).num = _
  rw [hg]
  simp [Matrix.one_apply]
  split <;> simp

end

section

open Coordinates

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν)

theorem absorption_aux_nz {c} : (overQ H.C).col c ≠ 0 := by
  intro h
  exact H.nonzero c (funext fun i ↦ Int.cast_eq_zero.mp
    (show (H.C i c : ℚ) = 0 from congrFun h i))

private theorem absorption_aux_nonzero {u} (hu : u ∈ absorption_aux_pool D η) : u ≠ 0 := by
  rcases Finset.mem_union.mp hu with old|fresh
  · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp old
    exact absorption_aux_nz
  have basic : ∀ i, D.w i ≠ 0 := by
    intro i e
    have h := privateBasesAndResiduals_aux_w D i
    rw [e,mulVec_zero] at h
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using (congrFun h (D.pos (.inr i))).symm)
  simp only [T,separatorColumns,List.mem_toFinset] at fresh
  by_cases h : ν = 2
  · subst ν
    simp only [ite_true,List.mem_append,List.mem_ofFn,List.mem_singleton] at fresh
    rcases fresh with ⟨i,rfl⟩|h
    · exact basic i
    have e : u = commonResidualSign_aux_pair D η := by
      simpa [commonResidualSign_aux_pair,Fin.sum_univ_two] using h
    rw [e]
    intro zero
    have he := (commonResidualSign_aux_diag D η).1
    rw [zero] at he
    simp [common] at he
  rw [ite_eq_right h,List.mem_ofFn] at fresh
  obtain ⟨i,rfl⟩ := fresh
  exact basic i

include sep dim in
theorem absorption_aux_project_nonzero {u} (hu : u ∈ absorption_aux_pool D η) :
    absorption_aux_project D u ≠ 0 := by
  have hy : u ∈ spanOf (overQ H.C) Xᶜ := by
    rcases Finset.mem_union.mp hu with h|h
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      exact Submodule.subset_span ⟨_,hc,rfl⟩
    exact (sep.1 _ h).2
  exact fun h ↦ absorption_aux_nonzero D η hu (absorption_aux_inj D dim hy
    (Submodule.zero_mem _) (h.trans (map_zero _).symm))

def absorption_aux_matrix (D : Coordinates H X ν) (η : ℤˣ) :=
  firstConfiguration_aux_rep (absorption_aux_C D η)

include sep dim in
theorem absorption_aux_rep {u} (hu : u ∈ absorption_aux_pool D η) :
    ∃ c, commonResidualSign_aux_pm (absorption_aux_project D u)
      ((overQ (absorption_aux_matrix D η)).col c) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((absorption_aux_mem D η u).mpr hu)
  have he : (overQ (absorption_aux_C D η)).col i =
      absorption_aux_project D ((absorption_aux_entries D η).get i) := by
    rw [absorption_aux_cast D η sep]
    rfl
  have nz : (absorption_aux_C D η).col i ≠ 0 := by
    intro e
    apply absorption_aux_project_nonzero D η sep dim hu
    rw [← he]
    ext k
    exact Int.cast_eq_zero.mpr (congrFun e k)
  obtain ⟨c,hc⟩ := firstConfiguration_aux_surj _ (absorption_aux_unit D η sep) i nz
  refine ⟨c,?_⟩
  rw [← he]
  rcases hc with h|h
  · exact Or.inl (funext fun k ↦ congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h k))
  exact Or.inr (funext fun k ↦
    (congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h k)).trans (Int.cast_neg _))

include sep dim in
private theorem absorption_aux_anchor (hy : SpansAnchors H Xᶜ) (i j : Fin m) (lt : i < j) :
    ∃ c, commonResidualSign_aux_pm (absorption_aux_project D (H.ω (difference i j)))
      ((overQ (absorption_aux_matrix D η)).col c) := by
  let a := H.anchor i j lt
  let v := (overQ H.C).col a
  have pm : v ∈ absorption_aux_pool D η ∨ -v ∈ absorption_aux_pool D η := by
    by_cases h : a ∈ X
    · have h' : v ∈ shared H X := ⟨Submodule.subset_span ⟨_,h,rfl⟩,hy _ _ _⟩
      exact (sep.2.2 _ h').imp (Finset.mem_union_right _) (Finset.mem_union_right _)
    exact Or.inl (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr h)))
  have e : H.ω (difference i j) = v ∨ H.ω (difference i j) = -v := H.anchored _ _ _
  rcases pm with h|h <;> obtain ⟨c,eq⟩ := absorption_aux_rep D η sep dim h <;>
    refine ⟨c,?_⟩ <;> rcases e with e|e <;>
    simp only [commonResidualSign_aux_pm,e,map_neg,neg_eq_iff_eq_neg,neg_neg] at eq ⊢ <;> tauto

def absorption_aux_host (D : Coordinates H X ν) (η : ℤˣ) (sep : D.Separator η)
    (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ) : Host m where
  d := privateSize H X ν .Y + ν
  ω := (absorption_aux_project D).comp H.ω
  injective := fun x y e ↦ H.injective (absorption_aux_inj D dim
    (absorption_aux_anchors hy x) (absorption_aux_anchors hy y) e)
  h := (firstConfiguration_aux_keep (absorption_aux_C D η)).card
  C := absorption_aux_matrix D η
  nonzero := fun c ↦ (firstConfiguration_aux_kept _ c).1
  simple := firstConfiguration_aux_simple _ ((coordinatesAtASeparation_aux_castTU _).mpr
    ((absorption_aux_cast D η sep).symm ▸ (absorption_aux_rawTU D η sep).1))
  units := firstConfiguration_aux_unital _ (absorption_aux_unit D η sep)
  tu := ((coordinatesAtASeparation_aux_castTU _).mpr
    ((absorption_aux_cast D η sep).symm ▸ (absorption_aux_rawTU D η sep).1)).submatrix _ _
  anchor := fun i j lt ↦ (absorption_aux_anchor D η sep dim hy i j lt).choose
  anchored := fun i j lt ↦ (absorption_aux_anchor D η sep dim hy i j lt).choose_spec

end

section

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

theorem absorption_aux_unique {m : ℕ} (A : Host m) {v : Fin A.d → ℚ} {c c' : Fin A.h}
    (hc : Parallel ((overQ A.C).col c) v) (hc' : Parallel ((overQ A.C).col c') v) : c = c' := by
  obtain ⟨nz,_,a,ha⟩ := hc
  obtain ⟨nz',_,b,hb⟩ := hc'
  have ne : b ≠ 0 := fun h ↦ nz' (hb.trans (by rw [h,zero_smul]))
  exact by_contra fun h ↦ A.simple h ⟨nz,nz',a/b,by rw [ha,hb,smul_smul,div_mul_cancel₀ _ ne]⟩

theorem absorption_aux_bounds (least : LeastSeparation H ν X) :
    let A := absorption_aux_host D η sep dim hy
    A.d = H.d - rankOf (overQ H.C) X + ν ∧ A.d < H.d ∧ A.h ≤ H.h + 2 := by
  intro A
  have r := least.2.1.2.1
  have d := coordinatesAtASeparation_aux_sum dim
  change rankOf (overQ H.C) X - ν + (privateSize H X ν .Y) + ν = H.d at d
  have size : A.d = privateSize H X ν .Y + ν := rfl
  refine ⟨by omega,by omega,?_⟩
  have pos : 1 ≤ X.card := by
    have h : rankOf (overQ H.C) X ≤ X.card := by
      refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
      rw [Set.ncard_coe_finset]
    omega
  have h : A.h ≤ (absorption_aux_entries D η).length :=
    Finset.card_le_univ (firstConfiguration_aux_keep (absorption_aux_C D η)) |>.trans_eq
      (Fintype.card_fin _)
  have num : (D.separatorColumns η).length ≤ 3 := by
    have := least.1
    unfold Coordinates.separatorColumns
    split <;> simp <;> omega
  have comp := Finset.card_add_card_compl X
  rw [Fintype.card_fin] at comp
  simp only [absorption_aux_entries,List.length_append,List.length_ofFn] at h
  omega

end

section

variable {m n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν)

def absorption_aux_onX (X : Finset (Fin H.h)) (F : Site n H) :=
  (F.T ∩ Xᶜ).card < (F.T ∩ X).card

private theorem absorption_aux_present {X : Finset (Fin H.h)} (F : Site n H) (Z : Side)
    (hZ : match Z with
      | .X => absorption_aux_onX X F
      | .Y => ¬absorption_aux_onX X F)
    {c} (hc : c ∈ F.T) :
    c ∈ Z.labels X ∨ (overQ H.C).col c ∈ shared H X := by
  let S := Z.labels X
  have vote : (F.T ∩ Sᶜ).card ≤ (F.T ∩ S).card := by
    cases Z with
    | X => exact le_of_lt hZ
    | Y =>
      change (F.T ∩ Xᶜᶜ).card ≤ (F.T ∩ Xᶜ).card
      rw [compl_compl]
      exact le_of_not_gt hZ
  have count : (F.T ∩ S).card + (F.T ∩ Sᶜ).card = F.T.card := by
    rw [show F.T ∩ Sᶜ = F.T \ S by ext; simp]
    exact Finset.card_inter_add_card_sdiff F.T S
  by_cases h : c ∈ S
  · exact Or.inl h
  right
  have minority : c ∈ F.T ∩ Sᶜ := Finset.mem_inter.mpr ⟨hc,Finset.mem_compl.mpr h⟩
  have pos := Finset.card_pos.mpr (show (F.T ∩ Sᶜ).Nonempty from ⟨c,minority⟩)
  have tri := F.assigned.resolve_left (by omega)
  have unique : (F.T ∩ Sᶜ).card ≤ 1 := by have := tri.1; omega
  have rest : F.T.erase c ⊆ S := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    by_contra outside
    exact ne (Finset.card_le_one.mp unique i (Finset.mem_inter.mpr ⟨mem,Finset.mem_compl.mpr outside⟩)
      c minority)
  obtain ⟨i,j,_,eq⟩ := Finset.card_eq_two.mp (show (F.T.erase c).card = 2 by
    rw [Finset.card_erase_of_mem hc,tri.1])
  have triple : F.T = {i,j,c} := by
    rw [← Finset.insert_erase hc,eq]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [eq] at rest
  rw [triple] at tri
  obtain ⟨a,b,dep⟩ := ((propertiesOfTUMatrices H.C).2.2.2 H.tu).2.2.2 _ _ _ tri
  have e : (overQ H.C).col c = ((a : ℤ) : ℚ) • (overQ H.C).col i +
      ((b : ℤ) : ℚ) • (overQ H.C).col j := by
    ext r
    have t := congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun dep r)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul] at t
    exact t
  have left : (overQ H.C).col c ∈ spanOf (overQ H.C) S := by
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rest (by simp),rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rest (by simp),rfl⟩))
  have right : (overQ H.C).col c ∈ spanOf (overQ H.C) Sᶜ :=
    Submodule.subset_span ⟨c,Finset.mem_compl.mpr h,rfl⟩
  cases Z with
  | X => exact ⟨left,right⟩
  | Y =>
    change (overQ H.C).col c ∈ spanOf (overQ H.C) Xᶜᶜ at right
    rw [compl_compl] at right
    exact ⟨right,left⟩

private theorem absorption_aux_inSpan {X : Finset (Fin H.h)} (F : Site n H) (Z : Side)
    (hZ : match Z with
      | .X => absorption_aux_onX X F
      | .Y => ¬absorption_aux_onX X F)
    {c} (hc : c ∈ F.T) : (overQ H.C).col c ∈ spanOf (overQ H.C) (Z.labels X) := by
  rcases absorption_aux_present F Z hZ hc with h|h
  · exact Submodule.subset_span ⟨_,h,rfl⟩
  cases Z
  · exact h.1
  · exact h.2

theorem absorption_aux_image {b : Block} (K : Configuration b)
    (X : Finset (Fin K.H.h)) (j : Fin K.s) (Z : Side)
    (hZ : match Z with
      | .X => absorption_aux_onX X (K.site j)
      | .Y => ¬absorption_aux_onX X (K.site j))
    (x : (K.site j).F → ℚ) :
    overQ (K.site j).P *ᵥ x ∈ spanOf (overQ K.H.C) (Z.labels X) := by
  rw [coordinatesAtASeparation_aux_expand]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  rcases absorption_aux_columns K j c with h|⟨a,ha,h|h⟩
  · have : (overQ (K.site j).P).col c = 0 := by
      ext i
      exact Int.cast_eq_zero.mpr (congrFun h i)
    rw [this]
    exact Submodule.zero_mem _
  · have : (overQ (K.site j).P).col c = (overQ K.H.C).col a :=
      funext fun i ↦ congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h i)
    rw [this]
    exact absorption_aux_inSpan _ Z hZ ha
  · have : (overQ (K.site j).P).col c = -(overQ K.H.C).col a :=
      funext fun i ↦ (congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h i)).trans (Int.cast_neg _)
    rw [this]
    exact Submodule.neg_mem _ (absorption_aux_inSpan _ Z hZ ha)

end

section

variable {m : ℕ}

theorem absorption_aux_simple (A : Host m) (S : Set (Fin A.h)) (h : S.ncard ≤ 2) :
    LinearIndepOn ℚ (overQ A.C).col S := by
  generalize t : S.ncard = k at h
  interval_cases k
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).mp t]
    exact linearIndepOn_empty _ _
  · obtain ⟨a,rfl⟩ := Set.ncard_eq_one.mp t
    exact (linearIndepOn_singleton_iff ℚ).mpr absorption_aux_nz
  obtain ⟨a,c,ne,rfl⟩ := Set.ncard_eq_two.mp t
  exact (linearIndepOn_pair_iff _ ne absorption_aux_nz).mpr fun t ht ↦
    A.simple ne.symm ⟨absorption_aux_nz,absorption_aux_nz,t,ht.symm⟩

theorem absorption_aux_signed {d : ℕ} {u v : Fin d → ℚ} (h : commonResidualSign_aux_pm u v) :
    ∃ s : ℚˣ, u = (s : ℚ) • v := by
  rcases h with h|h
  · exact ⟨1,by simpa⟩
  exact ⟨-1,by simpa⟩

def absorption_aux_targets {I : Type} [Fintype I] (A : Host m) (v : I → Fin A.d → ℚ) :=
  Finset.univ.filter fun c ↦ ∃ i, commonResidualSign_aux_pm (v i) ((overQ A.C).col c)

private theorem absorption_aux_assign {I : Type} [Fintype I] (A : Host m) (v : I → Fin A.d → ℚ)
    (shape : Fintype.card I ≤ 1 ∨ Fintype.card I = 3 ∧ ¬ LinearIndependent ℚ v)
    (diff : Pairwise fun i j ↦ ¬commonResidualSign_aux_pm (v i) (v j))
    (hit : ∀ i, ∃ c, commonResidualSign_aux_pm (v i) ((overQ A.C).col c)) :
    (absorption_aux_targets A v).card ≤ 1 ∨ GraphicHost.Triangle A.C (absorption_aux_targets A v) := by
  let T := absorption_aux_targets A v
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    apply diff ne
    have h := hf i
    rw [e] at h
    rcases h with h|h <;> rcases hf j with t|t <;> simp [commonResidualSign_aux_pm,h,t]
  have on (i) : f i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hf i⟩
  have eq : T = Finset.univ.image f := by
    ext c
    constructor
    · intro hc
      obtain ⟨i,h⟩ := (Finset.mem_filter.mp hc).2
      have aux {a} (ha : commonResidualSign_aux_pm (v i) ((overQ A.C).col a)) :
          Parallel ((overQ A.C).col a) (v i) := by
        obtain ⟨s,hs⟩ := absorption_aux_signed ha
        rw [hs]
        exact ⟨absorption_aux_nz,smul_ne_zero s.ne_zero absorption_aux_nz,
          (s : ℚ)⁻¹,(inv_smul_smul₀ s.ne_zero _).symm⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,absorption_aux_unique A (aux (hf i)) (aux h)⟩
    · rintro hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact on i
  have card : T.card = Fintype.card I := by rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ]
  rcases shape with h|⟨h,dep⟩
  · exact Or.inl (card.trans_le h)
  refine Or.inr ⟨card.trans h,?_,?_⟩
  · intro li
    apply dep
    let g : I → ↥(T : Set (Fin A.h)) := fun i ↦ ⟨f i,on i⟩
    have vli : LinearIndependent ℚ ((overQ A.C).col ∘ f) :=
      LinearIndependent.comp li g (fun _ _ e ↦ inj (congrArg Subtype.val e))
    choose s hs using fun i ↦ absorption_aux_signed (hf i)
    rw [show v = (fun i ↦ (s i : ℚ) • ((overQ A.C).col ∘ f) i) from funext hs]
    exact vli.units_smul s
  · intro S sub
    apply absorption_aux_simple
    have hlt := Set.ncard_lt_ncard sub
    rw [Set.ncard_coe_finset,card,h] at hlt
    exact Nat.le_of_lt_succ hlt

variable {n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

private theorem absorption_aux_yhit (F : Site n H) (fy : ¬absorption_aux_onX X F)
    (i : F.T) : ∃ c, commonResidualSign_aux_pm
      (absorption_aux_project D ((overQ H.C).col i.val))
      ((overQ (absorption_aux_host D η sep dim hy).C).col c) := by
  rcases absorption_aux_present F .Y fy i.property with h|h
  · exact absorption_aux_rep D η sep dim
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
  rcases sep.2.2 _ h with h|h
  · exact absorption_aux_rep D η sep dim (Finset.mem_union_right _ h)
  obtain ⟨c,hc⟩ := absorption_aux_rep D η sep dim (Finset.mem_union_right _ h)
  refine ⟨c,?_⟩
  rw [map_neg] at hc
  rcases hc with hc|hc
  · exact Or.inr (neg_eq_iff_eq_neg.mp hc)
  exact Or.inl (neg_injective hc)

def absorption_aux_yvectors (D : Coordinates H X ν) (F : Site n H) (i : F.T) :=
  absorption_aux_project D ((overQ H.C).col i.val)

private theorem absorption_aux_yassign (F : Site n H) (fy : ¬absorption_aux_onX X F) :
    let A := absorption_aux_host D η sep dim hy
    let T := absorption_aux_targets A (absorption_aux_yvectors D F)
    T.card ≤ 1 ∨ GraphicHost.Triangle A.C T := by
  refine absorption_aux_assign _ _ ?_ ?_ (absorption_aux_yhit D η sep dim hy F fy)
  · rw [Fintype.card_coe]
    exact F.assigned.imp_right fun t ↦ ⟨t.1,fun li ↦
      t.2.1 (LinearIndependent.of_comp (absorption_aux_project D) li)⟩
  intro i j ne pm
  have mem (k : F.T) : (overQ H.C).col k.val ∈ spanOf (overQ H.C) Xᶜ :=
    absorption_aux_inSpan F .Y fy k.property
  apply H.simple (fun e ↦ ne (Subtype.ext e))
  refine ⟨absorption_aux_nz,absorption_aux_nz,?_⟩
  obtain ⟨s,hs⟩ := absorption_aux_signed pm
  exact ⟨s,absorption_aux_inj D dim (mem i) (Submodule.smul_mem _ _ (mem j))
    (hs.trans (map_smul (absorption_aux_project D) _ _).symm)⟩

end

section

variable {m n n' ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

def absorption_aux_restrict {I : Type} (P : Matrix (Fin H.d) I ℤ) :=
  (D.Q⁻¹ * P).submatrix (absorption_aux_index D) id

theorem absorption_aux_restrictQ {I : Type} [Fintype I] (P : Matrix (Fin H.d) I ℤ)
    (x : I → ℚ) : overQ (absorption_aux_restrict D P) *ᵥ x =
      absorption_aux_project D (overQ P *ᵥ x) := by
  have h : (overQ D.Q)⁻¹ * overQ P = overQ (D.Q⁻¹ * P) := by
    rw [privateBasesAndResiduals_aux_inv D.Q D.det]
    exact Matrix.map_mul.symm
  ext i
  change (overQ (D.Q⁻¹ * P) *ᵥ x) (absorption_aux_index D i) =
    ((overQ D.Q)⁻¹ *ᵥ (overQ P *ᵥ x)) (absorption_aux_index D i)
  rw [← h,mulVec_mulVec]

private theorem absorption_aux_mulQ {I J : Type} [Fintype J] (P : Matrix I J ℤ)
    (x : J → ℤ) : (fun i ↦ ((P *ᵥ x) i : ℚ)) = overQ P *ᵥ (fun i ↦ (x i : ℚ)) := by
  ext
  simp [overQ,mulVec,dotProduct]

theorem absorption_aux_export {A : Host m} {I : Type} [Fintype I] (v : I → Fin A.d → ℚ)
    (hit : ∀ i, ∃ c, commonResidualSign_aux_pm (v i) ((overQ A.C).col c))
    (x : Fin A.d → ℤ)
    (h : (fun i ↦ (x i : ℚ)) = 0 ∨ ∃ j, commonResidualSign_aux_pm (fun i ↦ (x i : ℚ)) (v j)) :
    x = 0 ∨ ∃ c ∈ absorption_aux_targets A v, x = A.C.col c ∨ x = -A.C.col c := by
  rcases h with h|⟨j,h⟩
  · exact Or.inl (funext fun i ↦ Int.cast_eq_zero.mp (congrFun h i))
  obtain ⟨c,hc⟩ := hit j
  refine Or.inr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hc⟩,?_⟩
  have eq : commonResidualSign_aux_pm (fun i ↦ (x i : ℚ)) ((overQ A.C).col c) := by
    rcases h with h|h <;> rcases hc with hc|hc <;> simp [commonResidualSign_aux_pm,h,hc]
  rcases eq with e|e
  · exact Or.inl (funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun e i))
  exact Or.inr (funext fun i ↦ Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (Int.cast_neg _).symm))

def absorption_aux_ysite (old : Fin n ↪ Fin n') (F : Site n H)
    (fy : ¬absorption_aux_onX X F) : Site n' (absorption_aux_host D η sep dim hy) :=
  let e := Finset.equivMap old F.F
  { F := F.F.map old
    nonempty := F.nonempty.map
    r := F.r
    M := F.M.submatrix id e.symm
    B := F.B.trans e.toEmbedding
    tu := F.tu.submatrix _ _
    identity := by
      ext i k
      change F.M i (e.symm (e (F.B k))) = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (congrFun F.identity i) k
    P := (absorption_aux_restrict D F.P).submatrix id e.symm
    zeroOn := by
      intro i
      change (D.Q⁻¹ * F.P).col (e.symm (e (F.B i))) ∘ absorption_aux_index D = 0
      rw [Equiv.symm_apply_apply,col_mul_eq_mulVec_col,F.zeroOn,mulVec_zero]
      rfl
    T := absorption_aux_targets _ (absorption_aux_yvectors D F)
    assigned := absorption_aux_yassign D η sep dim hy F fy
    exports := by
      intro z hz
      erw [← firstConfiguration_aux_reindex (absorption_aux_restrict D F.P) e.symm z]
      apply absorption_aux_export _ (absorption_aux_yhit D η sep dim hy F fy)
      erw [absorption_aux_mulQ,absorption_aux_restrictQ,← absorption_aux_mulQ]
      rcases F.exports _ (firstConfiguration_aux_transport F.M e.symm hz) with h|⟨c,hc,h⟩
      · left
        rw [h]
        simp
        exact map_zero _
      right
      refine ⟨⟨c,hc⟩,?_⟩
      rcases h with h|h
      · rw [h]
        exact Or.inl rfl
      rw [h]
      right
      change _ = -absorption_aux_project D ((overQ H.C).col c)
      rw [← map_neg]
      congr 1 }

end

section

open Coordinates

variable {m ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
  (η : ℤˣ) (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν) (hy : SpansAnchors H Xᶜ)

private theorem absorption_aux_triple (D : Coordinates H X 2) :
    D.T η = {D.w 0,D.w 1,commonResidualSign_aux_pair D η} := by
  ext
  simp [T,separatorColumns,Fin.sum_univ_two,List.ofFn_succ,commonResidualSign_aux_pair]

private theorem absorption_aux_short (bound : ν ≤ 2) :
    (D.T η).card ≤ 1 ∨ (D.T η).card = 3 := by
  interval_cases ν
  · left
    simp [T,separatorColumns]
  · left
    simp [T,separatorColumns,List.ofFn_succ]
  right
  rw [absorption_aux_triple]
  have a : D.w 0 ≠ D.w 1 := by
    intro e
    have t := congrArg (fun u ↦ D.common u 0) e
    simp [commonResidualSign_aux_coord] at t
  have b : D.w 0 ≠ commonResidualSign_aux_pair D η := by
    intro e
    have t := congrArg (fun u ↦ D.common u 1) e
    have hn := η.ne_zero
    simp [commonResidualSign_aux_coord,(commonResidualSign_aux_diag D η).2] at t
    exact hn (Int.cast_eq_zero.mp t.symm)
  have c : D.w 1 ≠ commonResidualSign_aux_pair D η := by
    intro e
    have t := congrArg (fun u ↦ D.common u 0) e
    simp [commonResidualSign_aux_coord,(commonResidualSign_aux_diag D η).1] at t
  simp [a,b,c]

private theorem absorption_aux_noneg (bound : ν ≤ 2) {u v} (hu : u ∈ D.T η) (hv : v ∈ D.T η) :
    u ≠ -v := by
  interval_cases ν
  · simp [T,separatorColumns] at hu
  · simp [T,separatorColumns,List.ofFn_succ] at hu hv
    have nz := absorption_aux_nonzero D η (Finset.mem_union_right _ (show u ∈ D.T η by
      simp [T,separatorColumns,List.ofFn_succ,hu]))
    rw [← hu] at hv
    rw [hv]
    intro e
    apply nz
    ext i
    have t : u i = -u i := congrFun e i
    change u i = 0
    linarith
  rw [absorption_aux_triple] at hu hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  intro e
  have t := congrArg (D.common · 0) e
  have s := congrArg (D.common · 1) e
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    norm_num [commonResidualSign_aux_neg,commonResidualSign_aux_coord,
      (commonResidualSign_aux_diag D η).1] at t
  norm_num [commonResidualSign_aux_neg,commonResidualSign_aux_coord] at s

def absorption_aux_starvec (u : D.T η) := absorption_aux_project D u.val

theorem absorption_aux_starhit (i : D.T η) :
    ∃ c, commonResidualSign_aux_pm (absorption_aux_starvec D η i)
      ((overQ (absorption_aux_host D η sep dim hy).C).col c) :=
  absorption_aux_rep D η sep dim (Finset.mem_union_right _ i.property)

theorem absorption_aux_starassign (bound : ν ≤ 2) :
    let A := absorption_aux_host D η sep dim hy
    let T := absorption_aux_targets A (absorption_aux_starvec D η)
    T.card ≤ 1 ∨ GraphicHost.Triangle A.C T := by
  refine absorption_aux_assign _ _ ?_ ?_ (absorption_aux_starhit D η sep dim hy)
  · rw [Fintype.card_coe]
    refine (absorption_aux_short D η bound).imp_right fun h ↦ ⟨h,?_⟩
    intro li
    have li' : LinearIndependent ℚ (Subtype.val : D.T η → Fin H.d → ℚ) :=
      LinearIndependent.of_comp (absorption_aux_project D) li
    have le : Submodule.span ℚ (Set.range (Subtype.val : D.T η → Fin H.d → ℚ)) ≤ shared H X :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ sep.1 _ i.property)
    have c := Submodule.finrank_mono le
    rw [finrank_span_eq_card li',Fintype.card_coe,h,dim] at c
    omega
  intro i j ne pm
  have inj := absorption_aux_inj D dim
  have hi := (sep.1 _ i.property).2
  have hj := (sep.1 _ j.property).2
  rcases pm with h|h
  · exact ne (Subtype.ext (inj hi hj h))
  exact absorption_aux_noneg D η bound i.property j.property
    (inj hi (Submodule.neg_mem _ hj) (h.trans (map_neg (absorption_aux_project D) _).symm))

end

section

variable {R E J U : Type} [Fintype E] [Fintype J]

theorem absorption_aux_submul {K : Type} [CommRing K] (N : Matrix U E K)
    (f : J ↪ E) (x : E → K) (off : ∀ a, a ∉ Set.range f → x a = 0) :
    N *ᵥ x = N.submatrix id f *ᵥ (x ∘ f) := by
  ext i
  symm
  apply Fintype.sum_of_injective f f.injective
  · intro j hj
    exact mul_eq_zero_of_right _ (off j hj)
  · intro j
    rfl

theorem absorption_aux_component (M : Matrix R E ℤ) (f : J ↪ E) {z : E → ℤ}
    (hz : Circuit (kernel M) z) (ne : z ∘ f ≠ 0)
    (h : (fun i ↦ (z (f i) : ℚ)) ∈ kernel (M.submatrix id f)) :
    Circuit (kernel (M.submatrix id f)) (z ∘ f) ∧ ∀ a, a ∉ Set.range f → z a = 0 := by
  have lift (w : J → ℚ) (nw : w ≠ 0) (kw : w ∈ kernel (M.submatrix id f))
      (sw : Function.support w ⊆ Function.support (z ∘ f)) :
      Function.support w = Function.support (z ∘ f) ∧ ∀ a, a ∉ Set.range f → z a = 0 := by
    let y := Function.extend f w 0
    have back : y ∘ f = w := funext fun i ↦ f.injective.extend_apply w 0 i
    have zero (a) (ha : a ∉ Set.range f) : y a = 0 := Function.extend_apply' _ _ _ ha
    have ky : y ∈ kernel M := by
      change overQ M *ᵥ y = 0
      rw [absorption_aux_submul _ f _ zero,back]
      exact kw
    have ny : y ≠ 0 := fun e ↦ nw (back.symm.trans (by rw [e]; rfl))
    have sy : Function.support y ⊆ Function.support z := by
      intro a ha
      by_cases r : a ∈ Set.range f
      · obtain ⟨j,rfl⟩ := r
        exact sw (show j ∈ Function.support w from back ▸ (show j ∈ Function.support (y ∘ f) from ha))
      exact False.elim (ha (zero a r))
    have eq := hz.2.2.2 _ ny ky sy
    constructor
    · refine Set.Subset.antisymm sw fun j hj ↦ ?_
      rw [← back]
      exact show f j ∈ Function.support y from eq.symm ▸ (show f j ∈ Function.support z from hj)
    · intro a ha
      by_contra nz
      exact (show a ∈ Function.support y from eq.symm ▸ (show a ∈ Function.support z from nz)) (zero a ha)
  have off := (lift _ (fun e ↦ ne (funext fun i ↦ Int.cast_eq_zero.mp (congrFun e i))) h
    (fun i hi h0 ↦ hi (Int.cast_eq_zero.mpr h0))).2
  refine ⟨⟨ne,h,?_,fun w nw kw sw ↦ (lift w nw kw sw).1⟩,off⟩
  apply Nat.eq_one_of_dvd_one
  rw [← hz.2.2.1]
  refine Finset.dvd_gcd fun a _ ↦ ?_
  by_cases ha : a ∈ Set.range f
  · obtain ⟨j,rfl⟩ := ha
    exact Finset.gcd_dvd (s := Finset.univ) (f := fun j ↦ (z (f j)).natAbs) (Finset.mem_univ j)
  simp [off a ha]

end

section

open Shared.PortMinor
open private Shared.PortMinor.masked Shared.PortMinor.masked_tu from GroupOptimization.DeltaModularIP.Shared.PortMinor.PortExport

variable {m n : ℕ} {H : Host m} {I : Type} [Fintype I] [DecidableEq I] (F : I → Site n H)

abbrev absorption_aux_rows := Σ i, Fin (F i).r

abbrev absorption_aux_cols := Σ i, ↥(F i).F

def absorption_aux_parts : Shared.PortMinor.Parts (fun i ↦ ↥(F i).F)
    (fun i ↦ (F i).r) 0 := fun i ↦ ⟨(F i).M,0,0,0,0⟩

def absorption_aux_diag : Matrix (absorption_aux_rows F) (absorption_aux_cols F) ℤ :=
  (privateMat (absorption_aux_parts F) Empty).submatrix id Sum.inl

def absorption_aux_joint : Matrix (Fin H.d) (absorption_aux_cols F) ℤ :=
  Matrix.of fun i j ↦ (F j.1).P i j.2

private def absorption_aux_base : absorption_aux_rows F → absorption_aux_cols F :=
  fun r ↦ ⟨r.1,(F r.1).B r.2⟩

omit [DecidableEq I] in
private theorem absorption_aux_diagTU : TU (absorption_aux_diag F) := by
  let P := absorption_aux_parts F
  have eq : privateMat P Empty = Shared.PortMinor.masked P Empty Finset.univ := by
    ext i j
    simp [Shared.PortMinor.masked]
  unfold absorption_aux_diag
  rw [eq]
  exact (Shared.PortMinor.masked_tu P Empty (fun i ↦ (F i).tu) _).submatrix _ _

omit [Fintype I] in
private theorem absorption_aux_baseId :
    (absorption_aux_diag F).submatrix id (absorption_aux_base F) = 1 ∧
    (absorption_aux_joint F).submatrix id (absorption_aux_base F) = 0 := by
  constructor
  · ext ⟨i,r⟩ ⟨j,s⟩
    by_cases h : i = j
    · subst j
      have eq : (F i).M r ((F i).B s) = if r = s then 1 else 0 :=
        (congrFun (congrFun (F i).identity r) s).trans Matrix.one_apply
      simp [absorption_aux_diag,absorption_aux_base,privateMat,absorption_aux_parts,eq,Matrix.one_apply]
    simp [absorption_aux_diag,absorption_aux_base,privateMat,h]
  ext i ⟨j,s⟩
  exact congrFun ((F j).zeroOn s) i

def absorption_aux_inc (i : I) : (F i).F ↪ absorption_aux_cols F :=
  ⟨fun j ↦ ⟨i,j⟩,fun _ _ e ↦ (Sigma.mk.inj e).2 |> eq_of_heq⟩

omit [Fintype I] [DecidableEq I] in
private theorem absorption_aux_inc_apply (i : I) (j : (F i).F) :
    absorption_aux_inc F i j = ⟨i,j⟩ := rfl

theorem absorption_aux_kernel (x : absorption_aux_cols F → ℚ) :
    x ∈ kernel (absorption_aux_diag F) ↔ ∀ i, x ∘ absorption_aux_inc F i ∈ kernel (F i).M := by
  have e (i : I) (r : Fin (F i).r) : (overQ (absorption_aux_diag F) *ᵥ x) ⟨i,r⟩ =
      (overQ (F i).M *ᵥ (x ∘ absorption_aux_inc F i)) r := by
    simp only [mulVec,dotProduct,Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp [absorption_aux_diag,privateMat,absorption_aux_parts,absorption_aux_inc_apply,overQ]
    · intro j _ ne
      simp [absorption_aux_diag,privateMat,overQ,Ne.symm ne]
    simp
  constructor
  · exact fun h i ↦ funext fun r ↦ (e i r).symm.trans (congrFun (show
      overQ (absorption_aux_diag F) *ᵥ x = 0 from h) _)
  exact fun h ↦ show overQ (absorption_aux_diag F) *ᵥ x = 0 from funext fun ⟨i,r⟩ ↦
    (e i r).trans (congrFun (show overQ (F i).M *ᵥ (x ∘ absorption_aux_inc F i) = 0 from h i) r)

omit [Fintype I] in
private theorem absorption_aux_local (i : I) :
    kernel ((absorption_aux_diag F).submatrix id (absorption_aux_inc F i)) = kernel (F i).M := by
  ext y
  have e (r : Fin (F i).r) :
      (overQ ((absorption_aux_diag F).submatrix id (absorption_aux_inc F i)) *ᵥ y) ⟨i,r⟩ =
      (overQ (F i).M *ᵥ y) r := by
    simp [absorption_aux_diag,privateMat,absorption_aux_parts,absorption_aux_inc_apply,overQ,mulVec,dotProduct]
  change overQ ((absorption_aux_diag F).submatrix id (absorption_aux_inc F i)) *ᵥ y = 0 ↔ overQ (F i).M *ᵥ y = 0
  constructor
  · exact fun h ↦ funext fun r ↦ (e r).symm.trans (congrFun h _)
  intro h
  ext ⟨j,r⟩
  by_cases hji : j = i
  · subst j
    exact (e r).trans (congrFun h _)
  simp [absorption_aux_diag,privateMat,absorption_aux_inc_apply,hji,overQ,mulVec,dotProduct]

private theorem absorption_aux_diagCircuit {z : absorption_aux_cols F → ℤ}
    (hz : Circuit (kernel (absorption_aux_diag F)) z) :
    absorption_aux_joint F *ᵥ z = 0 ∨
      ∃ i, ∃ c ∈ (F i).T, firstConfiguration_aux_pm (absorption_aux_joint F *ᵥ z) (H.C.col c) := by
  obtain ⟨⟨i,j⟩,ne⟩ := Function.ne_iff.mp hz.1
  have h := (absorption_aux_kernel F _).mp hz.2.1 i
  rw [← absorption_aux_local F i] at h
  obtain ⟨circ,off⟩ := absorption_aux_component _ (absorption_aux_inc F i) hz
    (fun e ↦ ne (congrFun e j)) h
  rw [absorption_aux_local] at circ
  rw [absorption_aux_submul _ _ _ off]
  rcases (F i).exports _ circ with h|⟨c,hc,eq⟩
  · exact Or.inl h
  exact Or.inr ⟨i,c,hc,eq⟩

end

section

open Shared.Schur

private theorem absorption_aux_minor {t : ℕ} {J : Type}
    (C : Matrix (Fin t) J ℚ) (tu : C.IsTotallyUnimodular)
    (V : Matrix (Fin t) (Fin t) ℚ)
    (h : ∀ i, V.col i = 0 ∨ ∃ c, commonResidualSign_aux_pm (V.col i) (C.col c)) :
    V.det ∈ Set.range SignType.cast := by
  by_cases zero : ∃ i, V.col i = 0
  · obtain ⟨i,e⟩ := zero
    exact ⟨0,(det_eq_zero_of_column_eq_zero i (fun j ↦ congrFun e j)).symm⟩
  push Not at zero
  have signed (i) : ∃ c, ∃ s : ℚ, |s| = 1 ∧ V.col i = s • C.col c := by
    obtain ⟨c,e|e⟩ := (h i).resolve_left (zero i)
    · exact ⟨c,1,abs_one,by simpa⟩
    exact ⟨c,-1,by simp,by simpa⟩
  choose f s hs he using signed
  have eq : V = Matrix.of fun i j ↦ s j * (C.submatrix id f) i j :=
    Matrix.ext fun i j ↦ congrFun (he j) i
  rw [eq,det_mul_row,privateBasesAndResiduals_aux_sign,abs_mul,Finset.abs_prod]
  simp only [hs,Finset.prod_const_one,one_mul]
  rcases privateBasesAndResiduals_aux_sign.mp ((isTotallyUnimodular_iff _).mp tu _ id f) with e|e
  · exact Or.inl (mul_eq_zero_of_right _ e)
  exact Or.inr e

private theorem absorption_aux_stack {p n t d : ℕ} {J : Type}
    (M : Matrix (Fin p) (Fin n) ℤ) (P : Matrix (Fin d) (Fin n) ℤ)
    (L : Matrix (Fin t) (Fin d) ℚ) (C : Matrix (Fin t) J ℚ)
    (tu : TU M) (ctu : C.IsTotallyUnimodular) (unit : UnitColumns C)
    (b : Fin p → Fin n) (bm : M.submatrix id b = 1) (bp : P.submatrix id b = 0)
    (allow : ∀ z, Circuit (kernel M) z → L *ᵥ (fun i ↦ ((P *ᵥ z) i : ℚ)) = 0 ∨
      ∃ c, commonResidualSign_aux_pm (L *ᵥ (fun i ↦ ((P *ᵥ z) i : ℚ))) (C.col c)) :
    (fromBlocks (overQ M) 0 (L * overQ P) C).IsTotallyUnimodular := by
  let A := overQ M
  let B := L * overQ P
  have ha : unitFull A := fun I hi ↦ (privateBasesAndResiduals_aux_sign.mp
      ((isTotallyUnimodular_iff _).mp ((coordinatesAtASeparation_aux_castTU _).mp tu) _ id I)).resolve_left hi
  have beq (I : Fin p → Fin n) : B.submatrix id I = L * (overQ P).submatrix id I := by
    ext i j
    rfl
  have hz : B.submatrix id b = 0 := by
    rw [beq,show (overQ P).submatrix id b = overQ (P.submatrix id b) from rfl,bp]
    simp [overQ]
  have unit' : UnitColumns (fromBlocks A 0 B C) := by
    obtain ⟨g,hg⟩ := unit
    have e : A.submatrix id b = 1 := by
      change overQ (M.submatrix id b) = _
      rw [bm,overQ,Matrix.map_one _ (map_zero _) (map_one _)]
    refine ⟨Sum.map b g,?_⟩
    ext (i|i) (j|j)
    · change (A.submatrix id b) i j = _
      rw [e]
      simp [Matrix.one_apply]
    · simp
    · change (B.submatrix id b) i j = _
      rw [hz]
      simp
    change (C.submatrix id g) i j = _
    rw [hg]
    simp [Matrix.one_apply]
  apply coordinatesAtASeparation_aux_full unit'
  apply coordinatesAtASeparation_aux_block A B C ha
  intro I hi f
  have e : residual A B I = L * residual A (overQ P) I := by
    unfold Shared.Schur.residual
    rw [beq,Matrix.mul_sub]
    simp only [B, Matrix.mul_assoc]
  apply absorption_aux_minor C ctu
  intro j
  change (fromCols (residual A B I) C).col (f j) = 0 ∨
    ∃ c, commonResidualSign_aux_pm ((fromCols (residual A B I) C).col (f j)) (C.col c)
  cases f j with
  | inr c => exact Or.inr ⟨c,Or.inl rfl⟩
  | inl a =>
    change (residual A B I).col a = 0 ∨ ∃ c, commonResidualSign_aux_pm ((residual A B I).col a) (C.col c)
    rw [e,col_mul_eq_mulVec_col]
    rcases firstConfiguration_aux_residual M P tu (firstConfiguration_aux_rows ⟨b,bm⟩) I hi a with h|⟨z,hz,h⟩
    · left
      unfold A
      rw [h,mulVec_zero]
    unfold A
    rw [h]
    exact allow z hz

end

section

variable {R E T J : Type} [Fintype R] [DecidableEq R] [Fintype E]
  [Fintype T] [DecidableEq T] {d : ℕ}

omit [Fintype R] [DecidableEq R] [Fintype E] in
theorem absorption_aux_move {U V : Type} [Fintype V] (M : Matrix R E ℤ)
    (r : U ≃ R) (e : V ≃ E) : kernel (M.submatrix r e) = kernel (M.submatrix id e) := by
  ext x
  change overQ (M.submatrix r e) *ᵥ x = 0 ↔ overQ (M.submatrix id e) *ᵥ x = 0
  constructor
  · intro h
    ext i
    obtain ⟨j,rfl⟩ := r.surjective i
    exact congrFun h j
  exact fun h ↦ funext fun i ↦ congrFun h (r i)

private theorem absorption_aux_assemble
    (M : Matrix R E ℤ) (P : Matrix (Fin d) E ℤ) (L : Matrix T (Fin d) ℚ) (C : Matrix T J ℚ)
    (tu : TU M) (ctu : C.IsTotallyUnimodular) (unit : UnitColumns C)
    (b : R → E) (bm : M.submatrix id b = 1) (bp : P.submatrix id b = 0)
    (allow : ∀ z, Circuit (kernel M) z →
      let x := L *ᵥ (fun i ↦ ((P *ᵥ z) i : ℚ))
      x = 0 ∨ ∃ c, x = C.col c ∨ x = -C.col c) :
    (fromBlocks (overQ M) 0 (L * overQ P) C).IsTotallyUnimodular := by
  let r := (Fintype.equivFin R).symm
  let e := (Fintype.equivFin E).symm
  let t := (Fintype.equivFin T).symm
  let g := e.symm ∘ b ∘ r
  have hg : (M.submatrix r e).submatrix id g = 1 := by
    ext i j
    change M (r i) (e (e.symm (b (r j)))) = _
    rw [Equiv.apply_symm_apply]
    change (M.submatrix id b) (r i) (r j) = _
    rw [bm]
    simp [Matrix.one_apply]
  have hz : (P.submatrix id e).submatrix id g = 0 := by
    ext i j
    change P i (e (e.symm (b (r j)))) = _
    rw [Equiv.apply_symm_apply]
    exact congrFun (congrFun bp i) (r j)
  have u : UnitColumns (C.submatrix t id) := by
    obtain ⟨a,ha⟩ := unit
    refine ⟨a ∘ t,?_⟩
    ext i j
    change (C.submatrix id a) (t i) (t j) = _
    rw [ha]
    simp [Matrix.one_apply]
  have a (z) (h : Circuit (kernel (M.submatrix r e)) z) :
      let x := L.submatrix t id *ᵥ (fun i ↦ (((P.submatrix id e) *ᵥ z) i : ℚ))
      x = 0 ∨ ∃ c, commonResidualSign_aux_pm x ((C.submatrix t id).col c) := by
    rw [absorption_aux_move M r e] at h
    have f := allow _ (firstConfiguration_aux_transport M e h)
    rw [firstConfiguration_aux_reindex] at f
    intro x
    rcases f with h|⟨c,h|h⟩
    · exact Or.inl (funext fun i ↦ congrFun h (t i))
    · exact Or.inr ⟨c,Or.inl (funext fun i ↦ congrFun h (t i))⟩
    exact Or.inr ⟨c,Or.inr (funext fun i ↦ congrFun h (t i))⟩
  have h := absorption_aux_stack (M.submatrix r e) (P.submatrix id e) (L.submatrix t id)
    (C.submatrix t id) (tu.submatrix _ _) (ctu.submatrix _ _) u g hg hz a
  have eq : fromBlocks (overQ M) 0 (L * overQ P) C =
      (fromBlocks (overQ (M.submatrix r e)) 0 (L.submatrix t id * overQ (P.submatrix id e))
        (C.submatrix t id)).submatrix (Sum.map r.symm t.symm) (Sum.map e.symm id) := by
    ext (i|i) (j|j) <;> simp [overQ,Matrix.mul_apply]
  rw [eq]
  exact h.submatrix _ _

end

section

open Coordinates

variable {m n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} {I : Type} [Fintype I] [DecidableEq I]
  (D : Coordinates H X ν) (η : ℤˣ) (F : I → Site n H)

private def absorption_aux_left :=
  Sum.elim (fun i ↦ D.pos (.inl ⟨.X,i⟩)) (fun i ↦ D.pos (.inr i))

private def absorption_aux_L := ((overQ D.Q)⁻¹).submatrix (absorption_aux_left D) id

private theorem absorption_aux_sigma (sep : D.Separator η)
    (onX : ∀ i, absorption_aux_onX X (F i)) :
    (fromBlocks (overQ (absorption_aux_diag F)) 0
      (absorption_aux_L D * overQ (absorption_aux_joint F)) (D.plus .X η)).IsTotallyUnimodular := by
  apply absorption_aux_assemble _ _ _ _ (absorption_aux_diagTU F)
    (sep.2.1 .X).1 (sep.2.1 .X).2 (absorption_aux_base F)
    (absorption_aux_baseId F).1 (absorption_aux_baseId F).2
  intro z hz x
  rcases absorption_aux_diagCircuit F hz with h|⟨i,c,hc,he⟩
  · left
    unfold x
    rw [h]
    simp only [Pi.zero_apply,Int.cast_zero]
    exact mulVec_zero _
  let u := (overQ H.C).col c
  let U := (Side.X.labels X).image (overQ H.C).col ∪ D.T η
  have mem : u ∈ U ∨ -u ∈ U := by
    rcases absorption_aux_present (F i) .X (onX i) hc with h|h
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    exact (sep.2.2 c h).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  have rep (v : U) : absorption_aux_L D *ᵥ v.val = (D.plus .X η).col v := by
    ext (j|j) <;> rfl
  have eq : x = absorption_aux_L D *ᵥ u ∨ x = -(absorption_aux_L D *ᵥ u) := by
    unfold x
    rcases he with e|e
    · rw [e]
      exact Or.inl rfl
    right
    rw [e,← mulVec_neg]
    congr 1
  right
  rcases mem with h|h
  · exact ⟨⟨u,h⟩,by rw [← rep]; exact eq⟩
  refine ⟨⟨-u,h⟩,?_⟩
  rw [← rep]
  change x = _ *ᵥ (-u) ∨ x = -(_ *ᵥ (-u))
  rw [mulVec_neg,neg_neg]
  exact eq.symm

abbrev absorption_aux_R (_D : Coordinates H X ν) (F : I → Site n H) := absorption_aux_rows F ⊕ Fin (privateSize H X ν .X)

abbrev absorption_aux_E (X : Finset (Fin H.h)) (F : I → Site n H) := absorption_aux_cols F ⊕ ↥X

def absorption_aux_W (X : Finset (Fin H.h)) (F : I → Site n H) :=
  fromCols (absorption_aux_joint F) (H.C.submatrix id (Subtype.val : X → Fin H.h))

/-- The combined private equations retain each site's private rows. The extra
rows read the X-private coordinates of the joint export, including the new columns. -/
def absorption_aux_M : Matrix (absorption_aux_R D F) (absorption_aux_E X F) ℤ :=
  fromRows (fromCols (absorption_aux_diag F) 0)
    ((D.Q⁻¹ * absorption_aux_W X F).submatrix (fun i ↦ D.pos (.inl ⟨.X,i⟩)) id)

/-- Only the shared coordinates of that export pass to the new host. -/
def absorption_aux_N : Matrix (Fin ν) (absorption_aux_E X F) ℤ :=
  (D.Q⁻¹ * absorption_aux_W X F).submatrix (fun j ↦ D.pos (.inr j)) id

def absorption_aux_T : Matrix (Fin ν) (D.T η) ℤ :=
  Matrix.of fun i c ↦ (D.common c.val i).num

theorem absorption_aux_Tcast (sep : D.Separator η) (i : Fin ν) (u : D.T η) :
    ((absorption_aux_T D η i u : ℤ) : ℚ) = D.common u.val i := by
  obtain ⟨s,hs⟩ := (sep.2.1 .X).1.apply (.inr i) ⟨u.val,Finset.mem_union_right _ u.property⟩
  change (s.cast : ℚ) = D.common u.val i at hs
  change ((D.common u.val i).num : ℚ) = _
  rw [← hs]
  cases s <;> norm_num

theorem absorption_aux_Qmul {E : Type} (W : Matrix (Fin H.d) E ℤ) :
    overQ (D.Q⁻¹ * W) = (overQ D.Q)⁻¹ * overQ W := by
  rw [privateBasesAndResiduals_aux_inv D.Q D.det]
  exact Matrix.map_mul

end

section

open Coordinates

variable {m n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} {I : Type} [Fintype I] [DecidableEq I]
  (D : Coordinates H X ν) (η : ℤˣ) (F : I → Site n H)

private theorem absorption_aux_integral {R E : Type} (M : Matrix R E ℤ)
    (h : (overQ M).IsTotallyUnimodular) : TU M := by
  intro k f g hf hg
  obtain ⟨s,hs⟩ := h k f g hf hg
  change _ = (overQ (M.submatrix f g)).det at hs
  rw [propertiesOfTUMatrices_aux_det] at hs
  refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
  rw [← hs]
  cases s <;> simp

theorem absorption_aux_stackTU (sep : D.Separator η) (dim : finrank ℚ (shared H X) = ν)
    (onX : ∀ i, absorption_aux_onX X (F i)) :
    TU (fromBlocks (absorption_aux_M D F) 0 (absorption_aux_N D F) (absorption_aux_T D η)) := by
  let U := (Side.X.labels X).image (overQ H.C).col ∪ D.T η
  let x : ↥X → ↥U := fun c ↦ ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ c.property)⟩
  let t : ↥(D.T η) → ↥U := fun w ↦ ⟨_,Finset.mem_union_right _ w.property⟩
  let r := Equiv.sumAssoc (absorption_aux_rows F) (Fin (privateSize H X ν .X)) (Fin ν)
  let e := Sum.elim (Sum.map (id : absorption_aux_cols F → _) x) (Sum.inr ∘ t)
  apply absorption_aux_integral
  have eq : overQ (fromBlocks (absorption_aux_M D F) 0 (absorption_aux_N D F) (absorption_aux_T D η)) =
      (fromBlocks (overQ (absorption_aux_diag F)) 0
        (absorption_aux_L D * overQ (absorption_aux_joint F)) (D.plus .X η)).submatrix r e := by
    have left (i : _) (j : absorption_aux_cols F) :
        overQ (D.Q⁻¹ * absorption_aux_W X F) (absorption_aux_left D i) (.inl j) =
        (absorption_aux_L D * overQ (absorption_aux_joint F)) i j := by
      rw [absorption_aux_Qmul]
      rfl
    have right (i : _) (j : ↥X) :
        overQ (D.Q⁻¹ * absorption_aux_W X F) (absorption_aux_left D i) (.inr j) =
        D.plus .X η i (x j) := by
      rw [absorption_aux_Qmul]
      cases i <;> rfl
    ext ((i|i)|i) ((j|j)|j)
    · rfl
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact left (.inl i) j
    · exact right (.inl i) j
    · exact (Int.cast_zero (R := ℚ)).trans (congrFun (privateBasesAndResiduals_aux_zero D dim
        (sep.1 _ j.property) .X) i).symm
    · exact left (.inr i) j
    · exact right (.inr i) j
    exact absorption_aux_Tcast D η sep i j
  rw [eq]
  exact (absorption_aux_sigma D η F sep onX).submatrix _ _

def absorption_aux_B : absorption_aux_R D F → absorption_aux_E X F :=
  Sum.map (absorption_aux_base F) fun i ↦ ⟨D.I .X i,D.inside .X i⟩

omit [Fintype I] in
theorem absorption_aux_identity :
    (absorption_aux_M D F).submatrix id (absorption_aux_B D F) = 1 ∧
    (absorption_aux_N D F).submatrix id (absorption_aux_B D F) = 0 := by
  have old (i : absorption_aux_rows F) :
      (D.Q⁻¹ * absorption_aux_W X F).col (.inl (absorption_aux_base F i)) = 0 := by
    rw [col_mul_eq_mulVec_col]
    have e : (absorption_aux_W X F).col (.inl (absorption_aux_base F i)) = 0 :=
      funext fun j ↦ congrFun (congrFun (absorption_aux_baseId F).2 j) i
    rw [e,mulVec_zero]
  have new (i : Fin (privateSize H X ν .X)) :
      (D.Q⁻¹ * absorption_aux_W X F).col (absorption_aux_B D F (.inr i)) =
        Pi.single (D.pos (.inl ⟨.X,i⟩)) 1 := by
    rw [col_mul_eq_mulVec_col]
    change D.Q⁻¹ *ᵥ H.C.col (D.I .X i) = _
    rw [← D.privateCols,← col_mul_eq_mulVec_col,nonsing_inv_mul _ D.det,
      ← mulVec_single_one,one_mulVec]
  constructor
  · ext (i|i) (j|j)
    · change ((absorption_aux_diag F).submatrix id (absorption_aux_base F)) i j = _
      rw [(absorption_aux_baseId F).1]
      simp [Matrix.one_apply]
    · simp [absorption_aux_M,absorption_aux_B]
    · exact (congrFun (old j) (D.pos (.inl ⟨.X,i⟩))).trans (by simp)
    exact (congrFun (new j) (D.pos (.inl ⟨.X,i⟩))).trans (by
      simp [Pi.single_apply,Matrix.one_apply])
  ext i (j|j)
  · exact congrFun (old j) (D.pos (.inr i))
  exact (congrFun (new j) (D.pos (.inr i))).trans (by simp)

end

section

variable {p q n : ℕ} {J : Type}

theorem absorption_aux_clear (M : Matrix (Fin p) (Fin n) ℤ) (N : Matrix (Fin q) (Fin n) ℤ)
    (T : Matrix (Fin q) J ℤ) (tu : TU (fromBlocks M 0 N T)) (unit : UnitColumns M)
    (z) (hz : Circuit (kernel M) z) :
    N *ᵥ z = 0 ∨ ∃ R : Matrix (Fin q) (Fin n) ℤ, TU (fromCols R T) ∧
      ∃ f, firstConfiguration_aux_pm (N *ᵥ z) (R.col f) := by
  by_cases h : N *ᵥ z = 0
  · exact Or.inl h
  right
  have tm : TU M := tu.submatrix Sum.inl Sum.inl
  have prop := (propertiesOfTUMatrices M).2.1 tm (firstConfiguration_aux_rows unit)
  obtain ⟨f,hf⟩ := Function.ne_iff.mp hz.1
  obtain ⟨B,hB,sub⟩ := prop.2 z hz f hf
  have hu := (prop.1 B hB).1
  let A := M.submatrix id B
  let L := N.submatrix id B * A⁻¹
  let R := N - L * M
  have rt : TU (fromCols R T) := by
    have t : TU (fromBlocks A (fromCols M (0 : Matrix (Fin p) J ℤ))
        (N.submatrix id B) (fromCols N T)) := by
      let c : Fin p ⊕ (Fin n ⊕ J) → Fin n ⊕ J := Sum.elim (Sum.inl ∘ B) id
      have e : fromBlocks A (fromCols M (0 : Matrix (Fin p) J ℤ)) (N.submatrix id B)
          (fromCols N T) = (fromBlocks M 0 N T).submatrix id c := by
        ext (i|i) (j|j|j) <;> rfl
      rw [e]
      exact tu.submatrix _ _
    have w := Polyhedra.tu_schur _ _ _ _ t hu
    have eq : fromCols R T = fromCols N T - L * fromCols M 0 := by
      rw [mul_fromCols,Matrix.mul_zero]
      ext i (j|j)
      · rfl
      simp
    rw [eq]
    exact w
  have van : R.submatrix id B = 0 := by
    rw [show R = N - L * M from rfl,submatrix_sub]
    change N.submatrix id B - (L * M).submatrix id B = _
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    change N.submatrix id B - N.submatrix id B * A⁻¹ * A = _
    rw [Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.mul_one,sub_self]
  have ker : M *ᵥ z = 0 := by
    ext i
    apply Int.cast_injective (α := ℚ)
    exact (congrFun (absorption_aux_mulQ M z) i).trans
      ((congrFun (show overQ M *ᵥ (fun j ↦ (z j : ℚ)) = 0 from hz.2.1) i).trans Int.cast_zero.symm)
  have eq : N *ᵥ z = z f • R.col f := by
    have a : R *ᵥ z = N *ᵥ z := by
      rw [show R = N - L * M from rfl,sub_mulVec,← mulVec_mulVec,ker,mulVec_zero,sub_zero]
    rw [← a]
    ext i
    change ∑ j, R i j * z j = z f * R i f
    rw [Finset.sum_eq_single f]
    · exact mul_comm _ _
    · intro j _ ne
      by_cases e : z j = 0
      · simp [e]
      obtain ⟨k,rfl⟩ := (sub e).resolve_left ne
      exact mul_eq_zero_of_left (congrFun (congrFun van i) k) _
    simp
  have miss : f ∉ Set.range B := by
    rintro ⟨i,rfl⟩
    have e : R.col (B i) = 0 := funext fun j ↦ congrFun (congrFun van j) i
    exact h (by rw [eq,e,smul_zero])
  obtain ⟨w,_,wf,_,_,_,uniq⟩ := (prop.1 B hB).2.2 f miss
  refine ⟨R,rt,f,?_⟩
  rcases uniq z hz sub with e|e
  · exact Or.inl (by rw [eq,e,wf,one_smul])
  exact Or.inr (by rw [eq,e,Pi.neg_apply,wf,neg_one_smul])

end

section

open Coordinates

variable {m n ν : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X ν)
    (η : ℤˣ)

theorem absorption_aux_column (bound : ν ≤ 2) (R : Matrix (Fin ν) (Fin n) ℤ)
    (tu : TU (fromCols R (absorption_aux_T D η))) (f : Fin n) :
    R.col f = 0 ∨ ∃ c, firstConfiguration_aux_pm (R.col f) ((absorption_aux_T D η).col c) := by
  have lim (i) : |R i f| ≤ 1 := (Polyhedra.sign_iff_abs_le _).mp (tu.apply i (.inl f))
  interval_cases ν
  · exact Or.inl (funext fun i ↦ Fin.elim0 i)
  · let a : D.T η := ⟨D.w 0,coordinatesAtASeparation_aux_wmem D η 0⟩
    have e : absorption_aux_T D η 0 a = 1 := by
      simp [absorption_aux_T,a,common,privateBasesAndResiduals_aux_w]
    have l := abs_le.mp (lim 0)
    rcases (show R 0 f = 0 ∨ R 0 f = 1 ∨ R 0 f = -1 by omega) with h|h|h
    · exact Or.inl (by ext i; fin_cases i; exact h)
    · exact Or.inr ⟨a,Or.inl (by ext i; fin_cases i; exact h.trans e.symm)⟩
    exact Or.inr ⟨a,Or.inr (by ext i; fin_cases i; exact h.trans (congrArg Neg.neg e.symm))⟩
  let a : D.T η := ⟨D.w 0,coordinatesAtASeparation_aux_wmem D η 0⟩
  let b : D.T η := ⟨D.w 1,coordinatesAtASeparation_aux_wmem D η 1⟩
  let c : D.T η := ⟨commonResidualSign_aux_pair D η,by rw [absorption_aux_triple]; simp⟩
  let T := absorption_aux_T D η
  have ea : T 0 a = 1 ∧ T 1 a = 0 := by
    simp [T,absorption_aux_T,a,commonResidualSign_aux_coord]
  have eb : T 0 b = 0 ∧ T 1 b = 1 := by
    simp [T,absorption_aux_T,b,commonResidualSign_aux_coord]
  have ec : T 0 c = 1 ∧ T 1 c = (η : ℤ) := by
    simp [T,absorption_aux_T,c,(commonResidualSign_aux_diag D η).1,(commonResidualSign_aux_diag D η).2]
  have test := (Polyhedra.sign_iff_abs_le _).mp ((isTotallyUnimodular_iff _).mp tu 2 id
    (![Sum.inl f, Sum.inr c] : Fin 2 → Fin n ⊕ ↥(D.T η)))
  rw [det_fin_two] at test
  change |R 0 f * T 1 c - T 0 c * R 1 f| ≤ 1 at test
  rw [ec.1,ec.2,one_mul,abs_le] at test
  have h := abs_le.mp (lim 0)
  have k := abs_le.mp (lim 1)
  have vals : (R 0 f = 0 ∧ R 1 f = 0) ∨
      (R 0 f = 1 ∧ R 1 f = 0) ∨ (R 0 f = -1 ∧ R 1 f = 0) ∨
      (R 0 f = 0 ∧ R 1 f = 1) ∨ (R 0 f = 0 ∧ R 1 f = -1) ∨
      (R 0 f = 1 ∧ R 1 f = (η : ℤ)) ∨ (R 0 f = -1 ∧ R 1 f = -(η : ℤ)) := by
    rcases Int.isUnit_iff.mp η.isUnit with e|e <;> rw [e] at test ⊢ <;> omega
  have join (u v : Fin 2 → ℤ) (x : u 0 = v 0) (y : u 1 = v 1) : u = v := by
    ext i
    fin_cases i
    · exact x
    exact y
  have plus (j) (s : R 0 f = T 0 j) (t : R 1 f = T 1 j) :
      ∃ j, firstConfiguration_aux_pm (R.col f) (T.col j) := ⟨j,Or.inl (join _ _ s t)⟩
  have minus (j) (s : R 0 f = -T 0 j) (t : R 1 f = -T 1 j) :
      ∃ j, firstConfiguration_aux_pm (R.col f) (T.col j) := ⟨j,Or.inr (join _ _ s t)⟩
  rcases vals with l|l
  · exact Or.inl (join _ _ l.1 l.2)
  right
  rcases l with l|l|l|l|l|l
  · exact plus a (l.1.trans ea.1.symm) (l.2.trans ea.2.symm)
  · apply minus a <;> simp [l.1,l.2,ea.1,ea.2]
  · exact plus b (l.1.trans eb.1.symm) (l.2.trans eb.2.symm)
  · apply minus b <;> simp [l.1,l.2,eb.1,eb.2]
  · exact plus c (l.1.trans ec.1.symm) (l.2.trans ec.2.symm)
  · apply minus c <;> simp [l.1,l.2,ec.1,ec.2]

end
end GroupOptimization.DeltaModularIP
end
