import GroupOptimization.GroupConstrainedIP.Programs.MatrixBounds
import GroupOptimization.GroupConstrainedIP.Programs.RowPrograms

import GroupOptimization.GroupConstrainedIP.Lemmas.DependentColumnsAndRecognition
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity
import GroupOptimization.GroupConstrainedIP.BoundedRankError
import GroupOptimization.GroupConstrainedIP.ConstraintsBoundedOnCircuitDirections

/-!
# Theorem 1.5. Integer programming with a regular row matroid
-/

noncomputable section

namespace GroupOptimization

namespace IP

open Polyhedra Matrix

variable {p n : ℕ}

/-- In Theorem 1.5 the deleted rows have rank at most k. Only the complement needs a regular
representation. -/
def RegularAfter (A : Mat ℤ p n) (k : ℕ) : Prop :=
  ∃ O : Finset (Fin p), ((overQ A).submatrix (Subtype.val : O → Fin p) id).rank ≤ k ∧
    Regular.RegularRows ((overQ A).submatrix (Subtype.val : ↥(Oᶜ) → Fin p) id)

end IP

namespace GroupConstrainedIP

open GroupSFM.Machine Polyhedra IP
open Matrix GroupSFM Certificates
open scoped Classical

variable {p n Δ k : ℕ}

/-! ### A basis of the regular submatrix -/

private theorem regularRows_aux_transfer {ι κ J L : Type}
    {A : Matrix ι J ℚ} {B : Matrix ι L ℚ}
    (h : ∀ X, LinearIndepOn ℚ A.row X ↔ LinearIndepOn ℚ B.row X)
    {f : κ → ι} (hf : Function.Injective f) (Y : Set κ) :
    LinearIndepOn ℚ (A.submatrix f id).row Y ↔ LinearIndepOn ℚ (B.submatrix f id).row Y := by
  change LinearIndepOn ℚ (A.row ∘ f) Y ↔ LinearIndepOn ℚ (B.row ∘ f) Y
  exact ⟨fun a ↦ ((h _).mp (LinearIndepOn.image_of_comp f A.row a)).comp_of_image hf.injOn,
    fun b ↦ ((h _).mpr (LinearIndepOn.image_of_comp f B.row b)).comp_of_image hf.injOn⟩

private structure regularRows_aux_Frame (Δ k : ℕ) where
  I : StrictIP.Data
  full : (overQ I.A).rank = I.n
  minors : RankMinors I.A Δ
  S : Finset (Fin I.p)
  success : SuccessfulCandidate (overQ I.A) k S

section
variable (F : regularRows_aux_Frame Δ k)
private def regularRows_aux_C := F.I.A.submatrix (F.S.orderEmbOfFin rfl) id

private theorem regularRows_aux_Cspec :
    (overQ (regularRows_aux_C F)).rank = F.I.n ∧ Regular.RegularRows (overQ (regularRows_aux_C F)) := by
  let e := (F.S.orderIsoOfFin rfl).toEquiv
  have eq : overQ (regularRows_aux_C F) =
      (selectedRows (overQ F.I.A) F.S).submatrix e (Equiv.refl _) := rfl
  refine ⟨?_,?_⟩
  · rw [eq, rank_submatrix]
    exact F.success.1
  obtain ⟨r,U,ht,he⟩ := F.success.2.1
  exact ⟨r,U.submatrix e id, ht.submatrix _ _, regularRows_aux_transfer he e.injective⟩

private def regularRows_aux_local := Greedy.order (overQ (regularRows_aux_C F)) ∅ (regularRows_aux_Cspec F).1
private def regularRows_aux_r := F.S.orderEmbOfFin rfl ∘ regularRows_aux_local F
private def regularRows_aux_B := F.I.A.submatrix (regularRows_aux_r F) id

private theorem regularRows_aux_det : (regularRows_aux_B F).det ≠ 0 := by
  have hi : LinearIndependent ℚ (overQ (regularRows_aux_B F)).row :=
    (Greedy.order_spec (overQ (regularRows_aux_C F)) ∅ (regularRows_aux_Cspec F).1).2
  have h := ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  rwa [← Lattice.Inverse.detCast, Ne, Int.cast_eq_zero] at h

private def regularRows_aux_D := Lattice.Inverse.ofDet (regularRows_aux_det F)
private def regularRows_aux_M := Regular.normalize (overQ F.I.A) (regularRows_aux_r F)
private def regularRows_aux_T : Mat ℤ F.I.p F.I.n :=
  fun i ↦ if i ∈ F.S then signMatrix (Regular.unitPart (regularRows_aux_M F)) i else 0
/-- The integral error matrix is the paper's E multiplied by the absolute basis determinant. -/
private def regularRows_aux_E := F.I.A * (regularRows_aux_D F).num - ((regularRows_aux_D F).den : ℤ) • regularRows_aux_T F

private theorem regularRows_aux_unit (q : ℚ) :
    ((if (if |q| = 1 then q else 0) < 0 then (-1 : ℤ)
      else if (if |q| = 1 then q else 0) = 0 then 0 else 1 : ℤ) : ℚ) =
    if |q| = 1 then q else 0 := by
  by_cases h : |q| = 1
  · rcases abs_eq (show (0 : ℚ) ≤ 1 by norm_num) |>.mp h with rfl|rfl <;> norm_num
  simp [h]

private theorem regularRows_aux_Tsub :
    (regularRows_aux_T F).submatrix (F.S.orderEmbOfFin rfl) id =
      signMatrix (Regular.unitPart (Regular.normalize (overQ (regularRows_aux_C F)) (regularRows_aux_local F))) := by
  ext i j
  rw [submatrix_apply, regularRows_aux_T, ite_eq_left (F.S.orderEmbOfFin_mem rfl i)]
  rfl

private theorem regularRows_aux_extendTU {S : Finset (Fin p)} {T : Mat ℤ p n}
    (hz : ∀ i ∉ S, T i = 0)
    (ht : TotallyUnimodular (T.submatrix (S.orderEmbOfFin rfl) id)) :
    TotallyUnimodular T := by
  intro d f g _ _
  by_cases h : ∀ j, f j ∈ S
  · choose a ha using fun j ↦ (show f j ∈ Set.range (S.orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]; exact h j)
    have eq : f = S.orderEmbOfFin rfl ∘ a := (funext ha).symm
    rw [eq]
    exact (isTotallyUnimodular_iff_fintype _).mp ht _ a g
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [det_eq_zero_of_row_eq_zero i (by intro j; rw [submatrix_apply,hz _ hi]; rfl)]
  exact ⟨0,rfl⟩

private theorem regularRows_aux_blocks :
    TotallyUnimodular (regularRows_aux_T F) ∧
    ∃ (a : Fin F.I.p → ℕ) (b : Fin F.I.n → ℕ),
      (∀ i j, (regularRows_aux_T F i j : ℚ) = if a i = b j then regularRows_aux_M F i j else 0) ∧
      ∀ j, regularRows_aux_M F (regularRows_aux_r F j) = (1 : Mat ℚ F.I.n F.I.n) j ∧ a (regularRows_aux_r F j) = b j := by
  let C := regularRows_aux_C F
  let r := regularRows_aux_local F
  let M := Regular.normalize (overQ C) r
  have hd : ((overQ C).submatrix r id).det ≠ 0 := (regularRows_aux_D F).rational_ne
  obtain ⟨ht,u,t,hs⟩ := (scalingTest.1 (overQ C) r hd).mp (regularRows_aux_Cspec F).2
  obtain ⟨hmatch,hunit,htu⟩ := blockStructure C r (regularRows_aux_Cspec F).2 (regularRows_aux_det F) u t hs ht
  refine ⟨regularRows_aux_extendTU (S := F.S) (fun i hi ↦ by rw [regularRows_aux_T,ite_eq_right hi]) (by
    rw [regularRows_aux_Tsub]; exact htu),?_⟩
  let U := fun i ↦ if h : i ∈ F.S then u ((F.S.orderIsoOfFin rfl).symm ⟨i,h⟩) else 0
  have he (i) : U (F.S.orderEmbOfFin rfl i) = u i := by
    let e := F.S.orderIsoOfFin rfl
    change U (e i).val = _
    rw [show U (e i).val = u (e.symm (e i)) from dite_eq_left (e i).property, e.symm_apply_apply]
  refine ⟨fun i ↦ Encodable.encode (U i),fun j ↦ Encodable.encode (t j),?_,?_⟩
  · intro i j
    simp only [Encodable.encode_inj]
    by_cases hi : i ∈ F.S
    · obtain ⟨l,rfl⟩ := (show i ∈ Set.range (F.S.orderEmbOfFin rfl) by
        rw [Finset.range_orderEmbOfFin]; exact hi)
      rw [he]
      change (((regularRows_aux_T F).submatrix (F.S.orderEmbOfFin rfl) id l j : ℤ) : ℚ) =
        if u l = t j then M l j else 0
      rw [regularRows_aux_Tsub, hmatch]
      by_cases h : u l = t j
      · rw [ite_eq_left h, ite_eq_left h]
        have hh := hs.2.2 l j
        rw [h,div_self (hs.2.1 j).ne',one_mul] at hh
        exact hh.symm
      simp [h]
    simp [regularRows_aux_T,hi,U,(hs.2.1 j).ne]
  · have hid : (regularRows_aux_M F).submatrix (regularRows_aux_r F) id = 1 := by
      rw [regularRows_aux_M,Regular.normalize,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
      exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (regularRows_aux_D F).rational_ne)
    intro j
    exact ⟨congrFun hid j,congrArg Encodable.encode ((he (r j)).trans (hunit j).1)⟩

private theorem regularRows_aux_identity :
    (regularRows_aux_T F).submatrix (regularRows_aux_r F) id = 1 := by
  obtain ⟨a,b,h,he⟩ := (regularRows_aux_blocks F).2
  ext i j
  apply Int.cast_injective (α := ℚ)
  rw [submatrix_apply,id_eq,h,(he i).1]
  by_cases h : i = j
  · subst j; simp [(he i).2]
  simp [h]

private theorem regularRows_aux_Tfull : (overQ (regularRows_aux_T F)).rank = F.I.n := by
  have e : (overQ (regularRows_aux_T F)).submatrix (regularRows_aux_r F) id = 1 := by
    change overQ ((regularRows_aux_T F).submatrix (regularRows_aux_r F) id) = _
    rw [regularRows_aux_identity]
    ext; simp [overQ,Matrix.one_apply]
  have h := (overQ (regularRows_aux_T F)).rank_submatrix_le (regularRows_aux_r F) id
  rw [e,rank_one,Fintype.card_fin] at h
  exact le_antisymm (by simpa using (overQ (regularRows_aux_T F)).rank_le_card_width) h

private theorem regularRows_aux_castE :
    overQ (regularRows_aux_E F) = ((regularRows_aux_D F).den : ℚ) • (regularRows_aux_M F - overQ (regularRows_aux_T F)) := by
  have h : overQ (regularRows_aux_E F) =
      overQ F.I.A * overQ (regularRows_aux_D F).num - ((regularRows_aux_D F).den : ℚ) • overQ (regularRows_aux_T F) := by
    rw [← castMM]
    ext; simp [regularRows_aux_E,overQ]
  rw [h,Lattice.Inverse.num_cast,Matrix.mul_smul,smul_sub]
  rfl

private theorem regularRows_aux_rank_split {X : Mat ℚ p n} (S : Finset (Fin p)) :
    X.rank ≤ (X.submatrix (S.orderEmbOfFin rfl) id).rank + (selectedRows X Sᶜ).rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ S
  · obtain ⟨j,rfl⟩ := (show i ∈ Set.range (S.orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]; exact hi)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,rfl⟩)
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i,Finset.mem_compl.mpr hi⟩,rfl⟩)

private theorem regularRows_aux_rank : (overQ (regularRows_aux_E F)).rank ≤ Δ - 1 + k := by
  have hcount : (Regular.integerMagnitudes (regularRows_aux_C F)).card ≤ Δ := by
    have h : Regular.integerMagnitudes (regularRows_aux_C F) ⊆ Finset.Icc 1 Δ := by
      intro d hd
      obtain ⟨h0,h⟩ := Finset.mem_erase.mp hd
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0,
        F.minors _ F.full.symm (F.S.orderEmbOfFin rfl ∘ f) id⟩
    simpa using Finset.card_le_card h
  rw [regularRows_aux_castE,rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (regularRows_aux_D F).pos.ne'))]
  refine (regularRows_aux_rank_split F.S).trans (Nat.add_le_add ?_ ?_)
  · have h := (boundedRankError (regularRows_aux_C F) (regularRows_aux_Cspec F).2 (regularRows_aux_local F) (regularRows_aux_det F)).2
    refine le_trans (le_of_eq ?_) (h.trans (Nat.sub_le_sub_right hcount 1))
    apply congrArg Matrix.rank
    ext i j
    change regularRows_aux_M F (F.S.orderEmbOfFin rfl i) j -
      ((regularRows_aux_T F (F.S.orderEmbOfFin rfl i) j : ℤ) : ℚ) = _
    rw [regularRows_aux_T,ite_eq_left (F.S.orderEmbOfFin_mem rfl i)]
    exact congrArg (regularRows_aux_M F (F.S.orderEmbOfFin rfl i) j - ·)
      (regularRows_aux_unit (regularRows_aux_M F (F.S.orderEmbOfFin rfl i) j))
  · have he : selectedRows (regularRows_aux_M F - overQ (regularRows_aux_T F)) F.Sᶜ =
        selectedRows (overQ F.I.A) F.Sᶜ * (overQ (regularRows_aux_B F))⁻¹ := by
      ext i j
      change regularRows_aux_M F i.val j - (regularRows_aux_T F i.val j : ℚ) = regularRows_aux_M F i.val j
      simp [regularRows_aux_T,Finset.mem_compl.mp i.property]
    rw [he]
    exact (rank_mul_le_left ..).trans F.success.2.2

private theorem regularRows_aux_entry (i j) : |regularRows_aux_E F i j| ≤ (Δ : ℤ) := by
  have h : |(F.I.A * (regularRows_aux_D F).num) i j| ≤ (Δ : ℤ) := by
    change |Affine.numerator F.I.A (regularRows_aux_r F) i j| ≤ _
    rw [Affine.entry_minor,abs_mul,Int.abs_sign_of_ne_zero (show (F.I.A.submatrix (regularRows_aux_r F) id).det ≠ 0 from regularRows_aux_det F),one_mul,
      ← Int.natCast_natAbs]
    exact_mod_cast F.minors _ F.full.symm _ id
  by_cases h0 : regularRows_aux_T F i j = 0
  · simpa [regularRows_aux_E,h0] using h
  obtain ⟨a,b,hab,_⟩ := (regularRows_aux_blocks F).2
  have he := hab i j
  rw [ite_eq_left (show a i = b j from by
    by_contra hn
    simp [hn,h0] at he)] at he
  have hh := congrFun (congrFun (regularRows_aux_castE F) i) j
  change (regularRows_aux_E F i j : ℚ) = _ * (regularRows_aux_M F i j - (regularRows_aux_T F i j : ℚ)) at hh
  rw [he,sub_self,mul_zero,Int.cast_eq_zero] at hh
  simp [hh]

private theorem regularRows_aux_bound (v : Vec ℤ F.I.n) (hv : CircuitDirection (regularRows_aux_T F) v) (i) :
    |(regularRows_aux_E F *ᵥ v) i| ≤ ((Δ * (Δ + 1) : ℕ) : ℤ) := by
  let R := (regularRows_aux_M F).map (Rat.castHom ℝ)
  have hm : regularRows_aux_M F * overQ (regularRows_aux_B F) = overQ F.I.A := by
    change overQ F.I.A * (overQ (regularRows_aux_B F))⁻¹ * _ = _
    rw [Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (regularRows_aux_D F).rational_ne),
      Matrix.mul_one]
  have eq : LinearMap.range R.mulVecLin = Circuits.columns F.I.A := by
    have h1 : R * Circuits.realMat (regularRows_aux_B F) = Circuits.realMat F.I.A := by
      have h := congrArg (Matrix.map · (Rat.castHom ℝ)) hm
      rw [Matrix.map_mul] at h
      exact h
    have h2 : R = Circuits.realMat F.I.A * (((overQ (regularRows_aux_B F))⁻¹).map (Rat.castHom ℝ)) := by
      change (overQ F.I.A * (overQ (regularRows_aux_B F))⁻¹).map (Rat.castHom ℝ) = _
      rw [Matrix.map_mul]
      congr 1
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [mulVecLin_apply,h2,← mulVec_mulVec]
      exact ⟨_,rfl⟩
    · rintro _ ⟨x,rfl⟩
      rw [mulVecLin_apply,← h1,← mulVec_mulVec]
      exact ⟨_,rfl⟩
  have hμ : Circuits.μ (LinearMap.range R.mulVecLin) ≤ Δ := by
    rw [eq,(fullOfRank F.full).mu_eq]
    exact (Nat.div_le_self _ _).trans (Finset.sup_le fun j _ ↦ F.minors _ F.full.symm j id)
  obtain ⟨ht,a,b,h,hr⟩ := regularRows_aux_blocks F
  have he := (circuitsOnEachBlock _ _ a b ht h (fun j ↦ ⟨_,hr j⟩) v hv).2 i
  have hd : (regularRows_aux_D F).den ≤ Δ := F.minors _ F.full.symm (regularRows_aux_r F) id
  have hg : |((regularRows_aux_E F *ᵥ v) i : ℚ)| ≤ (Δ : ℚ) * ((Δ : ℚ) + 1) := by
    change |intVec ℚ (regularRows_aux_E F *ᵥ v) i| ≤ _
    rw [cast_mulVec, show (regularRows_aux_E F).map (Int.castRingHom ℚ) = _ from regularRows_aux_castE F,
      smul_mulVec,Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hd)
      (he.trans (add_le_add_left (by exact_mod_cast hμ) _)) (abs_nonneg _) (by positivity)
  exact_mod_cast hg

end


section
variable {Ω : Type 1} {g : Ω → ℕ} {x y z : Ω → Value}

private theorem regularRows_aux_groupBound
    (P : (G : Type) → [AddCommGroup G] → [Fintype G] → ℕ → ℕ → ℕ → Prop)
    (h : ∀ G [AddCommGroup G] [Fintype G], ∃ d e C, P G d e C) :
    ∃ b : ℕ → ℕ, ∀ m (H : AddCommGroup (Fin m)), ∃ d e C,
      d ≤ b m ∧ e ≤ b m ∧ C ≤ b m ∧ @P (Fin m) H _ d e C := by
  suffices ∀ m : ℕ, ∃ a : ℕ, ∀ H : AddCommGroup (Fin m), ∃ d e C,
      d ≤ a ∧ e ≤ a ∧ C ≤ a ∧ @P (Fin m) H _ d e C by
    choose b hb using this
    exact ⟨b,hb⟩
  intro m
  let : Finite (AddCommGroup (Fin m)) := Finite.of_injective
    (fun H : AddCommGroup (Fin m) ↦ H.toAdd.add)
    (fun _ _ he ↦ AddCommGroup.ext he)
  choose d e C hp using fun H : AddCommGroup (Fin m) ↦ @h (Fin m) H _
  obtain ⟨a,ha⟩ := Finite.exists_le (fun H ↦ d H + e H + C H)
  exact ⟨a,fun H ↦ ⟨_,_,_,by have := ha H; omega,by have := ha H; omega,
    by have := ha H; omega,hp H⟩⟩

private theorem regularRows_aux_iso {n} (L : Labelling.{0} n) :
    ∃ H : AddCommGroup (Fin L.m), Nonempty (@AddEquiv L.G (Fin L.m) _ H.toAdd) := by
  exact ⟨L.e.addCommGroup,⟨@AddEquiv.symm _ _ L.e.add L.add.toAdd L.e.addEquiv⟩⟩

private theorem regularRows_aux_invoke {q : ICode} {s : Ω → ℕ} {accept : Ω → Value → Prop}
    {n : Ω → ℕ} (L : ∀ u, Labelling.{0} (n u))
    (hs : Time (fun u ↦ (x u).words) s)
    (hm : ∀ a, ∃ b, ∀ u, g u = a → (L u).m ≤ b)
    (run : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ d e C,
      ∀ u, ((L u).G ≃+ G) → Runs q d e (s u) (x u) (accept u) C) :
    ∃ y, RowProgram.uniform g x y ∧ ∀ u, accept u (y u) := by
  obtain ⟨b,hb⟩ := regularRows_aux_groupBound
    (fun G _ _ d e C ↦ ∀ u, ((L u).G ≃+ G) → Runs q d e (s u) (x u) (accept u) C) run
  choose H hH using fun u ↦ regularRows_aux_iso (L u)
  choose d e C hd he hC h using fun u ↦ hb _ (H u)
  choose t y ht _ tt tw hy using fun u ↦ h u u (hH u).some
  refine ⟨y,RowProgram.call (q := q) (d := d) (e := e) (C := C) hs ?_
    (fun u ↦ ⟨_,ht u,tt u,tw u⟩),hy⟩
  intro a
  obtain ⟨l,hl⟩ := hm a
  refine ⟨(Finset.range (l+1)).sup b, fun u hu ↦ ?_⟩
  have hh : b (L u).m ≤ (Finset.range (l+1)).sup b :=
    Finset.le_sup (f := b) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hl u hu)))
  exact ⟨(hd u).trans hh,(he u).trans hh,(hC u).trans hh⟩

private theorem regularRows_aux_pull {Ω' : Type 1} (f : Ω' → Ω) (h : RowProgram.uniform g x y) :
    RowProgram.uniform (g ∘ f) (x ∘ f) (y ∘ f) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun i ↦ h (f ∘ i)⟩

private theorem regularRows_aux_congr (h : RowProgram.uniform g x y) (he : ∀ u, y u = z u) :
    RowProgram.uniform g x z := funext he ▸ h

private theorem regularRows_aux_bind (h : RowProgram.uniform g x y)
    (k : SP (RowProgram.env y) z) : RowProgram.uniform g x z := RowProgram.comp h (RowProgram.sp _ k)

private theorem regularRows_aux_piece {ι : Type 1} {N : ι → ℕ} {P : ι → ℕ → Prop}
    {s : ι → ℕ} {R : ι → Prop}
    (h : Small (fun i : {i // R i} ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ s i.1))
    (k : Small (fun i : {i // ¬ R i} ↦ N i.1) (fun i ↦ P i.1) (fun i ↦ s i.1)) :
    Small N P s := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨max d e,fun i B t ↦ ?_⟩
  by_cases hi : R i
  · exact (hd ⟨i,hi⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  exact (he ⟨i,hi⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private theorem regularRows_aux_split {N : Ω → ℕ} {P : Ω → ℕ → Prop}
    {p q r : ICode} {C : Ω → Prop} [DecidablePred C]
    (test : Seed.Integral.Runs N P x p (fun i ↦ .bit (decide (C i))))
    (yes : Seed.Integral.Runs (fun i : {i // C i} ↦ N i.1) (fun i ↦ P i.1)
      (fun i ↦ x i.1) q (fun i ↦ y i.1))
    (no : Seed.Integral.Runs (fun i : {i // ¬C i} ↦ N i.1) (fun i ↦ P i.1)
      (fun i ↦ x i.1) r (fun i ↦ y i.1)) :
    Seed.Integral.Runs N P x (.branch p q r) y := by
  obtain ⟨s,hs,st,sw⟩ := test
  obtain ⟨b,hb,bt,bw⟩ := yes
  obtain ⟨c,hc,ct,cw⟩ := no
  let d := fun i ↦ if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩
  have db : (fun i : {i // C i} ↦ d i.1) = b := funext fun i ↦ by simp [d,i.2]
  have dc : (fun i : {i // ¬C i} ↦ d i.1) = c := funext fun i ↦ by simp [d,i.2]
  have dt : Time N (fun i ↦ (d i).time) := by
    apply regularRows_aux_piece (R := C)
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have dw : Small N P (fun i ↦ (d i).bits) := by
    apply regularRows_aux_piece (R := C)
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨fun i ↦ (s i).join (d i),?_,(st.add dt).add (.const 1),sw.max dw⟩
  intro i
  change IExec _ _ ((s i).join (d i)) _
  have hh : IExec p (x i) (s i) (.bit (decide (C i))) := hs i
  by_cases h : C i
  · rw [decide_eq_true h] at hh
    rw [show d i = _ from congrFun db ⟨i,h⟩]
    exact .branchT hh (hb ⟨i,h⟩)
  rw [decide_eq_false h] at hh
  rw [show d i = _ from congrFun dc ⟨i,h⟩]
  exact .branchF hh (hc ⟨i,h⟩)

private theorem regularRows_aux_branch {R : Ω → Prop} [DecidablePred R]
    (test : RowProgram.uniform g x (fun u ↦ .bit (decide (R u))))
    (yes : RowProgram.uniform (fun u : {u // R u} ↦ g u.1) (fun u ↦ x u.1) (fun u ↦ y u.1))
    (no : RowProgram.uniform (fun u : {u // ¬R u} ↦ g u.1) (fun u ↦ x u.1) (fun u ↦ y u.1)) :
    RowProgram.uniform g x y := by
  obtain ⟨p,test⟩ := test
  obtain ⟨q,yes⟩ := yes
  obtain ⟨r,no⟩ := no
  refine ⟨.branch p q r,?_⟩
  intro ι N P f a he hx
  let C := R ∘ f
  refine regularRows_aux_split (C := C) (test f a he hx) ?_ ?_
  · exact yes (N := fun i : {i // C i} ↦ N i.1) (P := fun i ↦ P i.1)
      (fun i ↦ ⟨f i.1,i.2⟩) a (fun i ↦ he i.1)
      ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
  exact no (N := fun i : {i // ¬C i} ↦ N i.1) (P := fun i ↦ P i.1)
    (fun i ↦ ⟨f i.1,i.2⟩) a (fun i ↦ he i.1)
    ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
end

/-! ### Replacing each request of Claim 12.B by its charged test -/

section
/-- Extracting the test argument from a request costs at most four times the
charge for the request. The projection does not increase register width. -/
private def regularRows_aux_cheaper (a b : Cost) := a.time ≤ 4 * b.time ∧ a.bits ≤ b.bits

private theorem regularRows_aux_join {a b c d : Cost} (ha : regularRows_aux_cheaper a b) (hc : regularRows_aux_cheaper c d) :
    regularRows_aux_cheaper (a.join c) (b.join d) := by
  simp only [regularRows_aux_cheaper,Cost.join] at *
  omega

private theorem regularRows_aux_many {n} {a b : Fin n → Cost} (ha : ∀ i, regularRows_aux_cheaper (a i) (b i)) :
    regularRows_aux_cheaper (.many a) (.many b) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (ha i).1)
  rw [← Finset.mul_sum] at h
  exact ⟨by simp only [Cost.many]; omega,Finset.sup_mono_fun (s := Finset.univ) fun i _ ↦ (ha i).2⟩

private def regularRows_aux_eval (p : ICode) (f : RunSpec) :=
  ∀ x post, f x post → ∃ t y a, post t y ∧ IExec p x a y ∧ regularRows_aux_cheaper a t

variable {p q r : ICode} {f g h : RunSpec}
private theorem regularRows_aux_evalPair (hp : regularRows_aux_eval p f) (hq : regularRows_aux_eval q g) :
    regularRows_aux_eval (.pair p q) (RunSpec.pair f g) := by
  intro x post H
  obtain ⟨a,y,b,H,hy,ha⟩ := hp x _ H
  obtain ⟨c,z,d,H,hz,hc⟩ := hq x _ H
  refine ⟨_,_,_,H,.pair hy hz,?_⟩
  have h := regularRows_aux_join ha hc
  simp only [regularRows_aux_cheaper,Cost.pair] at *
  omega

private theorem regularRows_aux_evalComp (hp : regularRows_aux_eval p f) (hq : regularRows_aux_eval q g) :
    regularRows_aux_eval (.comp p q) (RunSpec.comp f g) := by
  intro x post H
  obtain ⟨a,y,b,H,hy,ha⟩ := hp x _ H
  obtain ⟨c,z,d,H,hz,hc⟩ := hq y _ H
  exact ⟨_,_,_,H,.comp hy hz,regularRows_aux_join ha hc⟩

private theorem regularRows_aux_evalBranch (hp : regularRows_aux_eval p f) (hq : regularRows_aux_eval q g) (hr : regularRows_aux_eval r h) :
    regularRows_aux_eval (.branch p q r) (RunSpec.branch f g h) := by
  intro x post H
  obtain ⟨a,y,b,H,hy,ha⟩ := hp x _ H
  cases y with
  | bit v =>
    cases v
    · obtain ⟨_,_,_,H,hz,hc⟩ := hr x _ H
      exact ⟨_,_,_,H,.branchF hy hz,regularRows_aux_join ha hc⟩
    obtain ⟨_,_,_,H,hz,hc⟩ := hq x _ H
    exact ⟨_,_,_,H,.branchT hy hz,regularRows_aux_join ha hc⟩
  | _ => contradiction

private theorem regularRows_aux_evalTab (hp : regularRows_aux_eval p f) (hq : regularRows_aux_eval q g) :
    regularRows_aux_eval (.tab p q) (RunSpec.tab f g) := by
  intro x post H
  obtain ⟨a,y,b,H,hy,ha⟩ := hp x _ H
  cases y with
  | idx n =>
    have aux (m) (P : (Fin m → Cost) → (Fin m → Value) → Prop) (h : tabRuns g x m P) :
        ∃ (ts : Fin m → Cost) (ys : Fin m → Value) (as' : Fin m → Cost), P ts ys ∧ ∀ i : Fin m,
          IExec q (.pair x (.idx i.val)) (as' i) (ys i) ∧ regularRows_aux_cheaper (as' i) (ts i) := by
      induction m with
      | zero => exact ⟨_,_,Fin.elim0,h,fun i ↦ i.elim0⟩
      | succ m ih =>
        rw [tabRuns] at h
        obtain ⟨ts,ys,bs,h,hb⟩ := ih _ h
        obtain ⟨t,z,c,h,hz,hc⟩ := hq _ _ h
        refine ⟨_,_,Fin.snoc (α := fun _ ↦ Cost) bs c,h,?_⟩
        intro i
        cases i using Fin.lastCases with
        | last => simpa using And.intro hz hc
        | cast i => simpa using hb i
    obtain ⟨ts,ys,bs,H,h⟩ := aux n _ H
    exact ⟨_,_,_,H,.tab hy (fun i ↦ (h i).1),regularRows_aux_join ha (regularRows_aux_many fun i ↦ (h i).2)⟩
  | _ => contradiction

private theorem regularRows_aux_evalLoop (hp : regularRows_aux_eval p f) (hq : regularRows_aux_eval q g) (hr : regularRows_aux_eval r h) :
    regularRows_aux_eval (.loop p q r) (RunSpec.loop f g h) := by
  intro x post H
  obtain ⟨a,y,b,H,hy,ha⟩ := hp x _ H
  cases y with
  | idx n =>
    obtain ⟨c,z,d,H,hz,hc⟩ := hq x _ H
    have aux (m) (P : (Fin m → Cost) → Value → Prop) (u : loopRuns h x z m P) :
        ∃ (ts : Fin m → Cost) (v : ℕ → Value) (bs : Fin m → Cost), P ts (v m) ∧ v 0 = z ∧ ∀ i : Fin m,
          IExec r (.pair x (.pair (.idx i.val) (v i.val))) (bs i) (v (i.val+1)) ∧
            regularRows_aux_cheaper (bs i) (ts i) := by
      induction m with
      | zero => exact ⟨_,fun _ ↦ z,Fin.elim0,u,rfl,fun i ↦ i.elim0⟩
      | succ m ih =>
        rw [loopRuns] at u
        obtain ⟨ts,v,bs,u,h0,hb⟩ := ih _ u
        obtain ⟨t,w,e,u,hw,he⟩ := hr _ _ u
        refine ⟨_,Function.update v (m+1) w,Fin.snoc (α := fun _ ↦ Cost) bs e,
          by rw [Function.update_self]; exact u,by simp [h0],?_⟩
        intro i
        cases i using Fin.lastCases with
        | last => simpa using And.intro hw he
        | cast i =>
          have h₁ : i.val ≠ m+1 := by omega
          have h₂ : i.val ≠ m := by omega
          simpa [h₁,h₂] using hb i
    obtain ⟨ts,v,bs,H,h0,hb⟩ := aux n _ H
    rw [← h0] at hz
    exact ⟨_,_,_,H,.loop (y := v) hy hz (fun i ↦ (hb i).1),
      regularRows_aux_join ha (regularRows_aux_join hc (regularRows_aux_many fun i ↦ (hb i).2))⟩
  | _ => contradiction

private def regularRows_aux_compileQ (t : ICode) : Code → ICode
  | .prim i => .rational (.prim i)
  | .ask => .comp (.rational (.prim .snd)) t
  | .pair a b => .pair (regularRows_aux_compileQ t a) (regularRows_aux_compileQ t b)
  | .comp a b => .comp (regularRows_aux_compileQ t a) (regularRows_aux_compileQ t b)
  | .branch a b c => .branch (regularRows_aux_compileQ t a) (regularRows_aux_compileQ t b) (regularRows_aux_compileQ t c)
  | .tab a b => .tab (regularRows_aux_compileQ t a) (regularRows_aux_compileQ t b)
  | .loop a b c => .loop (regularRows_aux_compileQ t a) (regularRows_aux_compileQ t b) (regularRows_aux_compileQ t c)

private def regularRows_aux_compile (t : ICode) : ICode → ICode
  | .rational a => regularRows_aux_compileQ t a
  | .divide => .divide
  | .pair a b => .pair (regularRows_aux_compile t a) (regularRows_aux_compile t b)
  | .comp a b => .comp (regularRows_aux_compile t a) (regularRows_aux_compile t b)
  | .branch a b c => .branch (regularRows_aux_compile t a) (regularRows_aux_compile t b) (regularRows_aux_compile t c)
  | .tab a b => .tab (regularRows_aux_compile t a) (regularRows_aux_compile t b)
  | .loop a b c => .loop (regularRows_aux_compile t a) (regularRows_aux_compile t b) (regularRows_aux_compile t c)

private theorem regularRows_aux_inline {p n : ℕ} (rows : Fin p → Fractions n) (k : ℕ) (t q : ICode) :
    regularRows_aux_eval (regularRows_aux_compile t q) (IWithRequests (rowTrial rows k t) q) := by
  induction q with
  | divide =>
    rintro x post ⟨a,y,h,ha⟩
    exact ⟨_,_,_,ha,h,by unfold regularRows_aux_cheaper; omega⟩
  | pair _ _ a b => exact regularRows_aux_evalPair a b
  | comp _ _ a b => exact regularRows_aux_evalComp a b
  | branch _ _ _ a b c => exact regularRows_aux_evalBranch a b c
  | tab _ _ a b => exact regularRows_aux_evalTab a b
  | loop _ _ _ a b c => exact regularRows_aux_evalLoop a b c
  | rational v =>
    change regularRows_aux_eval (regularRows_aux_compileQ t v) (WithRequests _ v)
    induction v with
    | prim i =>
      rintro x post ⟨a,y,h,ha⟩
      exact ⟨_,_,_,ha,.rational h,by unfold regularRows_aux_cheaper; omega⟩
    | pair _ _ a b => exact regularRows_aux_evalPair a b
    | comp _ _ a b => exact regularRows_aux_evalComp a b
    | branch _ _ _ a b c => exact regularRows_aux_evalBranch a b c
    | tab _ _ a b => exact regularRows_aux_evalTab a b
    | loop _ _ _ a b c => exact regularRows_aux_evalLoop a b c
    | ask =>
      rintro x post ⟨⟨a,y,h⟩,hp⟩
      have H := hp a y h
      obtain ⟨R,S,ok,_,_,_,rfl,⟨_,b,rfl,hb,_,rfl⟩,_⟩ := h
      let z := Value.pair (rationalRows n rows) (.mask S)
      let w := Value.pair (.mask R) z
      have he : IExec (.rational (.prim .snd)) w (.step w z) z := .rational (.prim rfl)
      refine ⟨_,_,_,H,.comp he hb,?_⟩
      change regularRows_aux_cheaper ((Cost.step w z).join b) ((Cost.answer w y).join b)
      have ht : (Cost.step w z).time ≤ 4 * (Cost.answer w y).time := by
        simp only [Cost.step,Cost.answer]
        rw [show 4 = (2 : ℕ)^2 from rfl,← mul_pow]
        apply Nat.pow_le_pow_left
        simp only [w,Value.words]
        omega
      have hw : z.width ≤ w.width := le_max_right ..
      simp only [regularRows_aux_cheaper,Cost.join,Cost.step,Cost.answer] at *
      omega
end

/-! ### Bounded trials in basis coordinates -/

private structure regularRows_aux_Instance (Δ k : ℕ) where
  F : regularRows_aux_Frame Δ k
  H : Labelling.{0} F.I.n
  label : QuotientLabelling F.I.L (regularRows_aux_B F) H
  a : LinearReply F.I.n
  valid : a.Correct (region F.I.A F.I.b) F.I.c.val F.I.L.γ
  v : Fractions F.I.n
  vertex : WorkingVertex F.I Δ (a.workingCost F.I.c.val) v

private def regularRows_aux_work (c : Fractions n) : LinearReply n → Fractions n
  | .optimal _ => c
  | _ => whole 0

private theorem regularRows_aux_work_val (c : Fractions n) (a : LinearReply n) :
    (regularRows_aux_work c a).val = a.workingCost c.val := by
  cases a <;> ext <;> simp [regularRows_aux_work,LinearReply.workingCost,whole,Fractions.val]

section
variable (J : regularRows_aux_Instance Δ k)
private def regularRows_aux_w := regularRows_aux_work J.F.I.c J.a
private def regularRows_aux_price : Fractions J.F.I.n where
  num := clearVec (regularRows_aux_w J) ᵥ* (regularRows_aux_D J.F).num
  den := fun _ ↦ factor (regularRows_aux_w J) * (regularRows_aux_D J.F).den
  pos := fun _ ↦ Nat.mul_pos (positive _) (regularRows_aux_D J.F).pos

private theorem regularRows_aux_cost (x : Vec ℤ J.F.I.n) :
    evaluate (regularRows_aux_price J).val (regularRows_aux_B J.F *ᵥ x) = evaluate (regularRows_aux_w J).val x := by
  let D := regularRows_aux_D J.F
  have hp := (posQ (regularRows_aux_w J)).ne'
  have hd : (D.den : ℚ) ≠ 0 := by exact_mod_cast D.pos.ne'
  have eq : (regularRows_aux_price J).val = (D.den : ℚ)⁻¹ • ((regularRows_aux_w J).val ᵥ* overQ D.num) := by
    funext j
    change ((clearVec (regularRows_aux_w J) ᵥ* D.num) j : ℚ) / ((factor (regularRows_aux_w J) * D.den : ℕ) : ℚ) = _
    have he : ((clearVec (regularRows_aux_w J) ᵥ* D.num) j : ℚ) =
        (intVec ℚ (clearVec (regularRows_aux_w J)) ᵥ* overQ D.num) j :=
      (Int.castRingHom ℚ).map_vecMul D.num _ j
    rw [he, cleared, smul_vecMul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
      ← div_div, mul_div_cancel_left₀ _ hp, div_eq_inv_mul]
    rfl
  rw [eq, evaluate_eq_dot, evaluate_eq_dot]
  change _ ⬝ᵥ intVec ℚ (regularRows_aux_B J.F *ᵥ x) = _ ⬝ᵥ intVec ℚ x
  rw [smul_dotProduct, ← dotProduct_mulVec, ← castVec, mulVec_mulVec,
    D.num_eq, Lattice.numerator_mul, ← D.den_eq, smul_mulVec, one_mulVec]
  have cast : intVec ℚ ((D.den : ℤ) • x) = (D.den : ℚ) • intVec ℚ x := by
    ext; simp [intVec]
  rw [cast, dotProduct_smul, inv_smul_smul₀ hd]

private def regularRows_aux_R := (J.F.I.n + J.F.I.L.m - 1) * Δ
private def regularRows_aux_center : Vec ℤ J.F.I.n := fun j ↦
  (regularRows_aux_B J.F *ᵥ clearVec J.v) j / (factor J.v : ℤ)
private def regularRows_aux_win : Window J.F.I.n :=
  ⟨fun j ↦ regularRows_aux_center J j - regularRows_aux_R J,fun j ↦ regularRows_aux_center J j + regularRows_aux_R J⟩

private theorem regularRows_aux_short : (regularRows_aux_win J).Short (2 * regularRows_aux_R J) := by
  intro j
  simp [regularRows_aux_win]; omega

private theorem regularRows_aux_near (x : Vec ℤ J.F.I.n)
    (h : ∀ i, |(overQ J.F.I.A *ᵥ (intVec ℚ x - J.v.val)) i| ≤ (regularRows_aux_R J : ℚ)) :
    (regularRows_aux_win J).Contains (regularRows_aux_B J.F *ᵥ x) := by
  intro j
  let y := (overQ (regularRows_aux_B J.F) *ᵥ J.v.val) j
  have he : regularRows_aux_center J j = ⌊y⌋ := by
    have h₀ : y = ((regularRows_aux_B J.F *ᵥ clearVec J.v) j : ℚ) / (factor J.v : ℚ) := by
      change y = intVec ℚ (regularRows_aux_B J.F *ᵥ clearVec J.v) j / _
      rw [castVec,cleared,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _
        (posQ J.v).ne']
    rw [h₀,Int.floor_div_natCast]
    rfl
  have hx : |(overQ (regularRows_aux_B J.F) *ᵥ (intVec ℚ x - J.v.val)) j| ≤ (regularRows_aux_R J : ℚ) :=
    h (regularRows_aux_r J.F j)
  rw [mulVec_sub,← castVec,Pi.sub_apply,abs_le] at hx
  change -(regularRows_aux_R J : ℚ) ≤ ((regularRows_aux_B J.F *ᵥ x) j : ℚ) - y ∧
    ((regularRows_aux_B J.F *ᵥ x) j : ℚ) - y ≤ _ at hx
  change regularRows_aux_center J j - _ ≤ _ ∧ _ ≤ regularRows_aux_center J j + _
  rw [he]
  constructor
  · rw [sub_le_iff_le_add,← Int.cast_le (R := ℚ),Int.cast_add,Int.cast_natCast]
    linarith [Int.floor_le y]
  rw [← sub_le_iff_le_add,Int.le_floor,Int.cast_sub,Int.cast_natCast]
  linarith

private def regularRows_aux_indices :=
  Greedy.order (overQ (regularRows_aux_E J.F)) ∅ rfl
private def regularRows_aux_basis := (regularRows_aux_E J.F).submatrix (regularRows_aux_indices J) id
private def regularRows_aux_list := (regularRows_aux_win J).table (2 * regularRows_aux_R J)
  (Window.effect (regularRows_aux_basis J) J.H.γ) (regularRows_aux_w J).val

private theorem regularRows_aux_implies (x y : Vec ℤ J.F.I.n)
    (h : regularRows_aux_basis J *ᵥ x = regularRows_aux_basis J *ᵥ y) :
    regularRows_aux_E J.F *ᵥ x = regularRows_aux_E J.F *ᵥ y := by
  let M := overQ (regularRows_aux_E J.F)
  let V := overQ (regularRows_aux_basis J)
  have hl : LinearIndependent ℚ V.row := (Greedy.order_spec M ∅ rfl).2
  have he : Submodule.span ℚ (Set.range V.row) = Submodule.span ℚ (Set.range M.row) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
    · rintro _ ⟨j,rfl⟩; exact ⟨regularRows_aux_indices J j,rfl⟩
    rw [finrank_span_eq_card hl,← rank_eq_finrank_span_row,Fintype.card_fin]
  have hz : V *ᵥ intVec ℚ (x-y) = 0 := by
    unfold V
    rw [← castVec,mulVec_sub,h,sub_self]
    ext; simp [intVec]
  have hu : M *ᵥ intVec ℚ (x-y) = 0 := by
    ext i
    apply Deleted.span_zero (Z := Set.range V.row) _ (he.symm ▸
      (Submodule.subset_span (R := ℚ) (Set.mem_range_self (f := M.row) i)))
    rintro _ ⟨j,rfl⟩
    exact congrFun hz j
  unfold M at hu
  rw [← castVec,mulVec_sub] at hu
  exact sub_eq_zero.mp (funext fun i ↦ Int.cast_eq_zero (α := ℚ) |>.mp (congrFun hu i))

/-- Bound every TU row on the box. For identity rows these bounds impose
exactly the coordinate intervals. -/
private def regularRows_aux_radius (i : Fin J.F.I.p) : ℤ :=
  (∑ j, |regularRows_aux_T J.F i j|) * (regularRows_aux_R J : ℤ)
private def regularRows_aux_lo : Vec ℤ J.F.I.p :=
  fun i ↦ (regularRows_aux_T J.F *ᵥ regularRows_aux_center J) i - regularRows_aux_radius J i
private def regularRows_aux_hi : Vec ℤ J.F.I.p :=
  fun i ↦ (regularRows_aux_T J.F *ᵥ regularRows_aux_center J) i + regularRows_aux_radius J i
private def regularRows_aux_rhs (u : Vec ℤ J.F.I.n) : Vec ℤ J.F.I.p :=
  let d : ℤ := (regularRows_aux_D J.F).den
  fun i ↦ (d * J.F.I.b i - (regularRows_aux_E J.F *ᵥ u) i) / d

private def regularRows_aux_trial (u : Vec ℤ J.F.I.n) : RowIntervalProblem :=
  ⟨J.F.I.p,J.F.I.n,J.H,regularRows_aux_T J.F,some ∘ regularRows_aux_lo J,
    fun i ↦ some (min (regularRows_aux_hi J i) (regularRows_aux_rhs J u i)),regularRows_aux_price J⟩
private def regularRows_aux_extra (u : Vec ℤ J.F.I.n) : AdditionalRows J.F.I.n :=
  ⟨_,regularRows_aux_basis J,some ∘ (regularRows_aux_basis J *ᵥ u),some ∘ (regularRows_aux_basis J *ᵥ u)⟩

private def regularRows_aux_good (u z : Vec ℤ J.F.I.n) :=
  Within (regularRows_aux_trial J u).lower (regularRows_aux_trial J u).upper (regularRows_aux_T J.F *ᵥ z) ∧
    (regularRows_aux_extra J u).Allows z ∧ evaluate J.H.γ z = J.H.r

private theorem regularRows_aux_exact (x u : Vec ℤ J.F.I.n)
    (he : regularRows_aux_E J.F *ᵥ (regularRows_aux_B J.F *ᵥ x) = regularRows_aux_E J.F *ᵥ u) :
    regularRows_aux_T J.F *ᵥ (regularRows_aux_B J.F *ᵥ x) ≤ regularRows_aux_rhs J u ↔ J.F.I.A *ᵥ x ≤ J.F.I.b := by
  let d : ℤ := (regularRows_aux_D J.F).den
  have hd : 0 < d := by unfold d; exact_mod_cast (regularRows_aux_D J.F).pos
  have e : regularRows_aux_E J.F *ᵥ u = d • (J.F.I.A *ᵥ x) - d • (regularRows_aux_T J.F *ᵥ (regularRows_aux_B J.F *ᵥ x)) := by
    rw [← he,regularRows_aux_E,sub_mulVec,smul_mulVec,← mulVec_mulVec,mulVec_mulVec x (regularRows_aux_D J.F).num,
      (regularRows_aux_D J.F).num_eq,Lattice.numerator_mul,← (regularRows_aux_D J.F).den_eq,smul_mulVec,one_mulVec,mulVec_smul]
  apply forall_congr'
  intro i
  change _ ≤ (d * J.F.I.b i - (regularRows_aux_E J.F *ᵥ u) i) / d ↔ _
  rw [e,Int.le_ediv_iff_mul_le hd,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_comm _ d]
  exact (show _ ↔ d * (J.F.I.A *ᵥ x) i ≤ d * J.F.I.b i by omega).trans
    (mul_le_mul_iff_right₀ hd)

private theorem regularRows_aux_lift (u z) (h : regularRows_aux_good J u z) :
    ∃ x, regularRows_aux_B J.F *ᵥ x = z ∧ J.F.I.problem.Feasible x := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  obtain ⟨x,rfl,hx⟩ := (J.label.2.2.2 z).mp h₃
  have he : regularRows_aux_basis J *ᵥ (regularRows_aux_B J.F *ᵥ x) = regularRows_aux_basis J *ᵥ u :=
    funext fun i ↦ le_antisymm (h₂.2 i _ rfl) (h₂.1 i _ rfl)
  refine ⟨x,rfl,(regularRows_aux_exact J x u (regularRows_aux_implies J _ _ he)).mp ?_,fun _ h ↦ Bool.noConfusion h,
    by simp [StrictIP.Data.problem,Inequalities.plain,Within],hx⟩
  exact fun i ↦ (h₁.2 i _ rfl).trans (min_le_right ..)

private theorem regularRows_aux_cover (x) (hx : J.F.I.problem.Feasible x)
    (h : (regularRows_aux_win J).Contains (regularRows_aux_B J.F *ᵥ x)) :
    ∃ u ∈ regularRows_aux_list J, regularRows_aux_good J u (regularRows_aux_B J.F *ᵥ x) := by
  let z := regularRows_aux_B J.F *ᵥ x
  obtain ⟨u,hu,hkey,_⟩ := (Window.table_correct (Window.effect (regularRows_aux_basis J) J.H.γ)
    (regularRows_aux_w J).val (regularRows_aux_short J)).2.2 z h
  have he := regularRows_aux_implies J _ _ ((Window.effect_eq ..).mp hkey).1.symm
  have hi := (regularRows_aux_exact J x u he).mpr hx.1
  have hh (i) : regularRows_aux_lo J i ≤ (regularRows_aux_T J.F *ᵥ z) i ∧ (regularRows_aux_T J.F *ᵥ z) i ≤ regularRows_aux_hi J i := by
    have hb : |(regularRows_aux_T J.F *ᵥ (z - regularRows_aux_center J)) i| ≤ regularRows_aux_radius J i := by
      unfold regularRows_aux_radius
      rw [Finset.sum_mul]
      change |∑ j, regularRows_aux_T J.F i j * (z - regularRows_aux_center J) j| ≤ _
      refine (Finset.abs_sum_le_sum_abs (fun j ↦ regularRows_aux_T J.F i j * (z - regularRows_aux_center J) j) Finset.univ).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hj : regularRows_aux_center J j - regularRows_aux_R J ≤ z j ∧ z j ≤ regularRows_aux_center J j + regularRows_aux_R J := h j
      rw [Pi.sub_apply,abs_le]; omega
    rw [mulVec_sub,Pi.sub_apply,abs_le] at hb
    unfold regularRows_aux_lo regularRows_aux_hi
    omega
  refine ⟨u,hu,⟨?_,?_⟩,⟨?_,?_⟩,(J.label.2.2.2 _).mpr ⟨x,rfl,hx.2.2.2⟩⟩
  · exact fun i b hb ↦ (Option.some.inj hb : regularRows_aux_lo J i = b) ▸ (hh i).1
  · intro i b hb
    rw [← Option.some.inj hb]
    exact le_min (hh i).2 (hi i)
  · intro i b hb
    rw [← Option.some.inj hb]
    exact (congrFun he (regularRows_aux_indices J i)).symm.le
  · intro i b hb
    rw [← Option.some.inj hb]
    exact (congrFun he (regularRows_aux_indices J i)).le

private theorem regularRows_aux_noRay (u : Vec ℤ J.F.I.n) {x d : Vec ℤ J.F.I.n}
    (h : (regularRows_aux_trial J u).Correct (regularRows_aux_extra J u) (.unbounded x d)) : False := by
  have hd : regularRows_aux_T J.F *ᵥ d = 0 :=
    funext fun i ↦ le_antisymm (h.2.1.1.2 i _ rfl) (h.2.1.1.1 i _ rfl)
  have he : (regularRows_aux_T J.F).submatrix (regularRows_aux_r J.F) id *ᵥ d = 0 := funext fun j ↦ congrFun hd (regularRows_aux_r J.F j)
  rw [regularRows_aux_identity,one_mulVec] at he
  have hn : evaluate (regularRows_aux_price J).val d < 0 := h.2.2
  simp [he,evaluate] at hn

end

private theorem regularRows_aux_ray {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℚ n}
    {x : Vec ℝ n} {d : Vec ℤ n}
    (hx : region A b x)
    (h : LinearReply.Improving (region A b) (LP.toReal c) (intVec ℝ d)) :
    A *ᵥ d ≤ 0 ∧ evaluate c d < 0 := by
  constructor
  · intro i
    let m := (intVec ℝ b) i - (Circuits.realMat A *ᵥ x) i
    have hm : 0 ≤ m := sub_nonneg.mpr (hx i)
    have hi := h.2 x hx (m+1) (by linarith)
    unfold region at hi
    have he : Circuits.realMat A *ᵥ intVec ℝ d = intVec ℝ (A *ᵥ d) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A d j).symm
    rw [mulVec_add,mulVec_smul,he] at hi
    specialize hi i
    change (Circuits.realMat A *ᵥ x) i + (m+1) * ((A *ᵥ d) i : ℝ) ≤ (intVec ℝ b) i at hi
    change (A *ᵥ d) i ≤ 0
    by_contra! hn
    have hd : (1 : ℝ) ≤ (A *ᵥ d) i := by exact_mod_cast (show 1 ≤ (A *ᵥ d) i by omega)
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ m+1 by linarith)
    unfold m at *
    linarith
  · have hi : LP.toReal c ⬝ᵥ LP.toReal (intVec ℚ d) < 0 := by
      rw [LP.cast_int]
      exact h.1
    rw [LP.cast_dot,← Rat.cast_zero,Rat.cast_lt] at hi
    rw [evaluate_eq_dot]
    exact hi

private def regularRows_aux_complete (a : LinearReply n) (x : Option (Vec ℤ n)) : Answer n :=
  match x,a with
  | none,_ => .infeasible
  | some y,.unbounded _ _ d => .unbounded y d
  | some y,_ => .optimal y

private theorem regularRows_aux_complete_ok (I : StrictIP.Data) (a : LinearReply I.n)
    (h : a.Correct (region I.A I.b) I.c.val I.L.γ) (ans : Option (Vec ℤ I.n))
    (hb : RowProgram.best I.problem.Feasible (regularRows_aux_work I.c a) ans) :
    I.problem.Correct (regularRows_aux_complete a ans) := by
  cases ans with
  | none => exact fun x hx ↦ by obtain ⟨_,h,_⟩ := hb.2 x hx; contradiction
  | some x =>
    have hx := hb.1 _ rfl
    cases a with
    | infeasible => exact (h _ ((agrees I x).mp hx).1).elim
    | optimal v =>
      refine ⟨hx,fun y hy ↦ ?_⟩
      obtain ⟨_,e,hc⟩ := hb.2 y hy
      cases e
      exact hc
    | unbounded v w d =>
      obtain ⟨hv,_,_,hd,hg⟩ := h
      obtain ⟨hr,hn⟩ := regularRows_aux_ray hv hd
      exact ⟨hx,⟨hr,fun _ h ↦ Bool.noConfusion h,by
        simp [StrictIP.Data.problem,Inequalities.plain,Recedes],hg⟩,hn⟩

section
variable (J : regularRows_aux_Instance Δ k)

private def regularRows_aux_result (a : Option (Vec ℤ J.F.I.n)) :=
  regularRows_aux_complete J.a (a.map (regularRows_aux_D J.F).solve)

private theorem regularRows_aux_best_ok
    (ans : Fin (regularRows_aux_list J).length → Option (Vec ℤ J.F.I.n))
    (ha : ∀ i, RowProgram.best (regularRows_aux_good J ((regularRows_aux_list J).get i)) (regularRows_aux_price J) (ans i)) :
    J.F.I.problem.Correct (regularRows_aux_result J (RowProgram.min (regularRows_aux_price J) ans)) := by
  have hmin := RowProgram.min_spec (regularRows_aux_price J) ans
  refine regularRows_aux_complete_ok _ _ J.valid _ ⟨?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨i,hi⟩ := hmin.1 _ hz
    obtain ⟨w,rfl,hw⟩ := regularRows_aux_lift J _ _ ((ha i).1 _ hi)
    rwa [Lattice.Inverse.solve_mul]
  · intro y hy
    obtain ⟨x,hx,ho,h⟩ := J.vertex.2.2 ⟨y,hy⟩
    obtain ⟨u,hu,hu'⟩ := regularRows_aux_cover J x hx (regularRows_aux_near J x h)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
    obtain ⟨z,hz,hc⟩ := (ha i).2 _ hu'
    obtain ⟨z',hz',hc'⟩ := hmin.2 _ ⟨i,hz⟩
    obtain ⟨l,hl⟩ := hmin.1 _ hz'
    obtain ⟨w,rfl,_⟩ := regularRows_aux_lift J _ _ ((ha l).1 _ hl)
    refine ⟨w,by rw [hz',Option.map_some,Lattice.Inverse.solve_mul],?_⟩
    have ht := hc'.trans hc
    rw [regularRows_aux_cost,regularRows_aux_cost] at ht
    refine ht.trans ?_
    rw [regularRows_aux_w,regularRows_aux_work_val]
    exact ho y hy

private def regularRows_aux_query (u : Vec ℤ J.F.I.n) :=
  (regularRows_aux_extra J u).input (regularRows_aux_trial J u).input

private theorem regularRows_aux_trial_ok (u : Vec ℤ J.F.I.n) (a : Answer J.F.I.n)
    (ha : (regularRows_aux_trial J u).Correct (regularRows_aux_extra J u) a) :
    ∃ z : Option (Vec ℤ J.F.I.n),
      a = (z.map Answer.optimal).getD .infeasible ∧ RowProgram.best (regularRows_aux_good J u) (regularRows_aux_price J) z := by
  cases a with
  | infeasible =>
    exact ⟨none,rfl,fun _ h ↦ by contradiction, fun y hy ↦ (ha y hy).elim⟩
  | optimal z =>
    exact ⟨some z,rfl,fun _ h ↦ Option.some.inj h ▸ ha.1,fun y hy ↦ ⟨z,rfl,ha.2 _ hy⟩⟩
  | unbounded z d => exact (regularRows_aux_noRay J u ha).elim
end

/-! ### Computing the data of the bounded trials -/

private def regularRows_aux_frameInput (F : regularRows_aux_Frame Δ k) := Value.pair F.I.input (.mask F.S)
private def regularRows_aux_input (J : regularRows_aux_Instance Δ k) :=
  Value.pair (regularRows_aux_frameInput J.F) (.pair J.H.input (.pair J.a.encode (.fractions J.v)))

section
variable {Ω : Type 1} {E : Env Ω} {F : Ω → regularRows_aux_Frame Δ k} {J : Ω → regularRows_aux_Instance Δ k}

private theorem regularRows_aux_basisCode (h : SP E (fun i ↦ regularRows_aux_frameInput (F i))) :
    SP E (fun i ↦ .mat (overQ (regularRows_aux_B (F i)))) := by
  have a : SP E (fun i ↦ .mat (overQ (F i).I.A)) := h.fst.snd.fst
  have c : SP E (fun i ↦ .mat (overQ (regularRows_aux_C (F i)))) :=
    a.pickRows (h.snd.orderedIndices (fun _ ↦ rfl))
  exact c.pickRows (c.greedyOrder c.len.empty (fun i ↦ (regularRows_aux_Cspec (F i)).1))

private theorem regularRows_aux_Tcode (h : SP E (fun i ↦ regularRows_aux_frameInput (F i))) :
    SP E (fun i ↦ .integerMatrix (regularRows_aux_T (F i))) := by
  have a : SP E (fun i ↦ .mat (overQ (F i).I.A)) := h.fst.snd.fst
  have inv := (regularRows_aux_basisCode h).invertQ (fun i ↦ (regularRows_aux_D (F i)).rational_ne)
  refine a.len.vec fun _ l hi ↦ ?_
  have row := (a.pull l).line hi
  have flag := (h.snd.pull l).mem hi
  refine row.len.vector fun D r hj ↦ ?_
  have q := (row.pull r).dot ((inv.pull (r.trans l)).matrixColumn hj)
  have z := Run.zeroQ D
  refine ((flag.pull r).iteQ ((q.absQ.eqQ (Run.oneQ D)).iteQ q z) z).congr fun i ↦ ?_
  apply congrArg Value.rat
  let t := F i.1.1
  change (if i.1.2 ∈ t.S then
    (if |regularRows_aux_M t i.1.2 i.2| = 1 then regularRows_aux_M t i.1.2 i.2 else 0) else 0) =
    (regularRows_aux_T t i.1.2 i.2 : ℚ)
  unfold regularRows_aux_T
  split
  · exact (regularRows_aux_unit _).symm
  simp

private theorem regularRows_aux_Ecode (h : SP E (fun i ↦ regularRows_aux_frameInput (F i))) :
    SP E (fun i ↦ .integerMatrix (regularRows_aux_E (F i))) := by
  have a : SP E (fun i ↦ .mat (overQ (F i).I.A)) := h.fst.snd.fst
  have D := (regularRows_aux_basisCode h).integerInverse fun i ↦ regularRows_aux_D (F i)
  have T : SP E (fun i ↦ .mat (overQ (regularRows_aux_T (F i)))) := regularRows_aux_Tcode h
  have m : SP E (fun i ↦ .mat (overQ (F i).I.A * overQ (regularRows_aux_D (F i)).num)) := by
    refine a.len.vec fun _ l hi ↦ (D.snd.len.pull l).vector fun _ r hj ↦ ?_
    exact (((a.pull l).line hi).pull r).dot ((D.snd.pull (r.trans l)).matrixColumn hj)
  have b : SP E (fun i ↦ .mat (overQ ((F i).I.A * (regularRows_aux_D (F i)).num))) :=
    m.congr fun i ↦ congrArg Value.mat (castMM _ _).symm
  refine a.len.vec fun _ l hi ↦ ?_
  have v := (b.pull l).line hi
  have w := (T.pull l).line hi
  refine v.len.vector fun _ r hj ↦ ?_
  exact (((v.pull r).entry hj).subQ ((D.fst.pull (r.trans l)).mulQ
    ((w.pull r).entry hj))).congr fun _ ↦ by simp [regularRows_aux_E,overQ]

private theorem regularRows_aux_workCode {n : Ω → ℕ} {a : ∀ i, LinearReply (n i)}
    {c : ∀ i, Fractions (n i)} (hc : SP E (fun i ↦ .fractions (c i)))
    (ha : SP E (fun i ↦ (a i).encode)) :
    SP E (fun i ↦ .fractions (regularRows_aux_work (c i) (a i))) := by
  let tag : ∀ {n}, LinearReply n → ℕ := fun {_} a ↦
    match a with | .infeasible => 0 | .optimal _ => 1 | .unbounded .. => 2
  have idx : SP E (fun i ↦ .idx (tag (a i))) := by
    let payload := fun i ↦ match (a i).encode with | .pair _ z => z | _ => Value.bit false
    have hh : SP E (fun i ↦ .pair (.idx (tag (a i))) (payload i)) :=
      ha.congr fun i ↦ by unfold payload; cases a i <;> rfl
    exact hh.fst
  have z : SP E (fun i ↦ .fractions (whole (0 : Vec ℤ (n i)))) :=
    hc.fst.len.zeroHeights.both (hc.fst.len.vector fun D _ _ ↦
      (Run.oneQ D).congr fun _ ↦ by simp [whole])
  exact ((idx.eq (Run.one E)).ite hc z).congr fun i ↦ by cases a i <;> rfl

private theorem regularRows_aux_priceCode (h : SP E (fun i ↦ regularRows_aux_input (J i))) :
    SP E (fun i ↦ .fractions (regularRows_aux_price (J i))) := by
  have hc : SP E (fun i ↦ .fractions (regularRows_aux_w (J i))) :=
    regularRows_aux_workCode h.fst.fst.snd.snd.snd h.snd.snd.fst
  have hd := (regularRows_aux_basisCode h.fst).integerInverse fun i ↦ regularRows_aux_D (J i).F
  have num : SP E (fun i ↦ .integerVector (regularRows_aux_price (J i)).num) := by
    refine hd.snd.len.vector fun D l hj ↦ ?_
    exact (((clearProgram hc).pull l).dot ((hd.snd.pull l).matrixColumn hj)).congr fun j ↦
      congrArg Value.rat ((Int.castRingHom ℚ).map_vecMul (regularRows_aux_D (J j.1).F).num
        (clearVec (regularRows_aux_w (J j.1))) j.2).symm
  have den := (factors hc).mulQ hd.fst
  exact num.both (num.len.vector fun _ l _ ↦ (den.pull l).congr fun _ ↦ by simp [regularRows_aux_price])
end

section
variable {Ω : Type 1} {E : Env Ω} {J : Ω → regularRows_aux_Instance Δ k}
    {u : ∀ i, Vec ℤ (J i).F.I.n}
private theorem regularRows_aux_radiusCode (h : SP E (fun i ↦ regularRows_aux_input (J i))) :
    SP E (fun i ↦ .idx (regularRows_aux_R (J i))) :=
  ((h.snd.snd.snd.fst.len.add h.fst.fst.fst.fst.len).sub (Run.one E)).mul (Run.const E Δ)

private theorem regularRows_aux_centerCode (h : SP E (fun i ↦ regularRows_aux_input (J i))) (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ .heights (regularRows_aux_center (J i))) := by
  have hv := h.snd.snd.snd
  have den : SP E (fun i ↦ .heights fun _ : Fin (J i).F.I.n ↦ (factor (J i).v : ℤ)) :=
    hv.fst.len.vector fun _ l _ ↦ ((factors hv).pull l).congr fun _ ↦ by simp
  have num := Run.matrixVecZ (A := fun i ↦ regularRows_aux_B (J i).F) (regularRows_aux_basisCode h.fst) (clearProgram hv)
  exact (num.divArrayPass den hs (fun i _ ↦ by exact_mod_cast positive _)).share hs
    fun _ l hx ↦ hx.fst.integer (l.silent hs)

private theorem regularRows_aux_readingsCode (h : SP E (fun i ↦ regularRows_aux_input (J i))) :
    SP E (fun i ↦ .integerMatrix (regularRows_aux_basis (J i))) := by
  have m : SP E (fun i ↦ .mat (overQ (regularRows_aux_E (J i).F))) := regularRows_aux_Ecode h.fst
  exact m.pickRows (m.greedyOrder m.len.empty (fun _ ↦ rfl))

/-- Enumerate the attainable corrections by retaining a representative of each
partial reading and label. Equality on a row basis determines all the readings.
This also supplies an integral representative for evaluating the correction. -/
private theorem regularRows_aux_listCode (h : SP E (fun i ↦ regularRows_aux_input (J i))) (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ .list .heights (regularRows_aux_list (J i))) := by
  refine (regularRows_aux_centerCode h hs).share hs fun D l hc ↦ ?_
  have a := h.pull l
  have hr := regularRows_aux_radiusCode a
  have b : SP D (fun i ↦ .heights fun _ : Fin (J i).F.I.n ↦ (regularRows_aux_R (J i) : ℤ)) :=
    hc.len.vector fun _ f _ ↦ (hr.castQ.pull f).congr fun _ ↦ by simp
  have hw : SP D (fun i ↦ .window (regularRows_aux_win (J i))) :=
    (hc.subHeights b).both (hc.addHeights b)
  have cost : SP D (fun i ↦ .fractions (regularRows_aux_w (J i))) :=
    regularRows_aux_workCode a.fst.fst.snd.snd.snd a.snd.snd.fst
  exact ISP.windowTable (l.silent hs) a.snd.fst (regularRows_aux_readingsCode a) hw
    ((Run.const D 2).mul hr) cost (.const Δ) (fun i ↦
      ((overQ (regularRows_aux_E (J i).F)).rank_submatrix_le (regularRows_aux_indices (J i)) id).trans
        (regularRows_aux_rank (J i).F))
      (fun i l ↦ regularRows_aux_entry (J i).F (regularRows_aux_indices (J i) l)) (fun i ↦ regularRows_aux_short (J i))

private theorem regularRows_aux_rhsCode (h : SP E (fun i ↦ regularRows_aux_input (J i)))
    (hu : SP E (fun i ↦ .heights (u i))) (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ .heights (regularRows_aux_rhs (J i) (u i))) := by
  have d : SP E (fun i ↦ .rat (((regularRows_aux_D (J i).F).den : ℤ) : ℚ)) :=
    ((regularRows_aux_basisCode h.fst).integerInverse fun i ↦ regularRows_aux_D (J i).F).fst.congr fun _ ↦ by simp
  have n := (d.timesHeights h.fst.fst.snd.snd.fst).subHeights ((regularRows_aux_Ecode h.fst).matrixVecZ hu)
  have den : SP E (fun i ↦ .heights fun _ : Fin (J i).F.I.p ↦ ((regularRows_aux_D (J i).F).den : ℤ)) :=
    n.len.vector fun _ l _ ↦ d.pull l
  exact (n.divArrayPass den hs (fun i _ ↦ by exact_mod_cast (regularRows_aux_D (J i).F).pos)).share hs
    fun _ l hx ↦ hx.fst.integer (l.silent hs)

private theorem regularRows_aux_radiusRows (h : SP E (fun i ↦ regularRows_aux_input (J i))) :
    SP E (fun i ↦ .heights (regularRows_aux_radius (J i))) := by
  have t : SP E (fun i ↦ .mat (overQ (regularRows_aux_T (J i).F))) := regularRows_aux_Tcode h.fst
  refine t.len.vector fun D l hi ↦ ?_
  have v := (t.pull l).line hi
  have hs : SP D (fun i ↦ .rat (∑ j, |overQ (regularRows_aux_T (J i.1).F) i.2 j|)) :=
    v.len.sumQ fun _ k hj ↦ ((v.pull k).entry hj).absQ
  exact (hs.mulQ ((regularRows_aux_radiusCode h).castQ.pull l)).congr fun _ ↦ by simp [regularRows_aux_radius,overQ]

private theorem regularRows_aux_ends {n : Ω → ℕ} {b : ∀ i, Vec ℤ (n i)}
    (hb : SP E (fun i ↦ .heights (b i))) :
    SP E (fun i ↦ .ends (some ∘ b i)) :=
  hb.len.vec fun D l hi ↦ (Run.yes D).both ((hb.pull l).entry hi)

private theorem regularRows_aux_queryCode (h : SP E (fun i ↦ regularRows_aux_input (J i)))
    (hu : SP E (fun i ↦ .heights (u i))) (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ regularRows_aux_query (J i) (u i)) := by
  refine ((regularRows_aux_centerCode h hs).pair (regularRows_aux_rhsCode h hu hs)).share hs fun D l hc ↦ ?_
  have a := h.pull l
  have t := regularRows_aux_Tcode a.fst
  have c := t.matrixVecZ hc.fst
  have w := regularRows_aux_radiusRows a
  have lo := regularRows_aux_ends (c.subHeights w)
  have hi := c.addHeights w
  have upper : SP D (fun i ↦ .heights fun j ↦
      min (regularRows_aux_hi (J i) j) (regularRows_aux_rhs (J i) (u i) j)) := by
    refine c.len.vector fun _ f hj ↦ ?_
    exact (((hi.pull f).entry hj).minQ ((hc.snd.pull f).entry hj)).congr fun _ ↦ by simp [regularRows_aux_hi]
  have b := regularRows_aux_readingsCode a
  have eq := regularRows_aux_ends (b.matrixVecZ (hu.pull l))
  exact ((a.snd.fst.both (t.both (lo.both ((regularRows_aux_ends upper).both (regularRows_aux_priceCode a))))).both
    (b.both (eq.both eq))).integer (l.silent hs)

private theorem regularRows_aux_read {n : Ω → ℕ} {z : ∀ i, Option (Vec ℤ (n i))}
    (hn : SP E (fun i ↦ .idx (n i)))
    (ha : SP E (fun i ↦ .ipAnswer (((z i).map Answer.optimal).getD .infeasible))) :
    SP E (fun i ↦ RowProgram.ans (z i)) := by
  let data := fun i ↦ ((z i).map fun x ↦ Value.pair (.bit false) (.integerVector x)).getD (.bit false)
  have h : SP E (fun i ↦ .pair (.bit (z i).isSome) (data i)) :=
    ha.congr fun i ↦ by unfold data; cases z i <;> rfl
  refine h.fst.holds.branchOn ?_ ?_
  · intro D l
    have b : SP D (fun i ↦ .pair (.bit false) (.integerVector ((z i.1).getD 0))) := by
      refine (h.snd.pull l).congr fun i ↦ ?_
      unfold data
      rw [← Option.some_get i.2]
      rfl
    exact (h.fst.pull l).both b.snd
  intro D l
  refine ((Run.no D).both (hn.pull l).zeroHeights).congr fun i ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp i.2]
  rfl

private def regularRows_aux_tag : LinearReply n → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded .. => 2
private def regularRows_aux_payload : LinearReply n → Value
  | .infeasible => .bit false
  | .optimal x => .fractions x
  | .unbounded x y d => .pair (.fractions x) (.pair (.fractions y) (.heights d))

private theorem regularRows_aux_tagCode {n : Ω → ℕ} {a : ∀ i, LinearReply (n i)}
    (h : SP E (fun i ↦ (a i).encode)) :
    SP E (fun i ↦ .pair (.idx (regularRows_aux_tag (a i))) (regularRows_aux_payload (a i))) :=
  h.congr fun i ↦ by cases a i <;> rfl

private theorem regularRows_aux_completeCode {n : Ω → ℕ} {a : ∀ i, LinearReply (n i)}
    {z : ∀ i, Option (Vec ℤ (n i))} (h : SP E (fun i ↦ (a i).encode))
    (hz : SP E (fun i ↦ RowProgram.ans (z i))) :
    SP E (fun i ↦ .ipAnswer (regularRows_aux_complete (a i) (z i))) := by
  have t := regularRows_aux_tagCode h
  let x := fun i ↦ (z i).getD 0
  have ans : SP E (fun i ↦ .ipAnswer (regularRows_aux_complete (a i) (some (x i)))) := by
    refine (t.fst.eq (Run.const E 2)).branchOn ?_ ?_
    · intro D l
      let data := fun i ↦ match a i with
        | .unbounded _ _ d => d
        | _ => 0
      let f := fun i ↦ match a i with | .unbounded y _ _ => Value.fractions y | _ => .bit false
      let g := fun i ↦ match a i with | .unbounded _ y _ => Value.fractions y | _ => .bit false
      have b : SP D (fun i ↦ .pair (f i.1) (.pair (g i.1) (.heights (data i.1)))) := by
        refine (t.snd.pull l).congr fun i ↦ ?_
        have he := i.2
        unfold f g data
        cases e : a i.1 <;> rw [e] at he <;> first | rfl | simp [regularRows_aux_tag] at he
      refine ((Run.yes D).both ((Run.yes D).both ((hz.snd.pull l).both b.snd.snd))).congr fun i ↦ ?_
      have he := i.2
      unfold data
      cases e : a i.1 <;> rw [e] at he <;> first | rfl | simp [regularRows_aux_tag] at he
    intro D l
    refine ((Run.yes D).both ((Run.no D).both (hz.snd.pull l))).congr fun i ↦ ?_
    have he := i.2
    cases e : a i.1 <;> rw [e] at he <;> first | rfl | exact (he rfl).elim
  refine (hz.fst.holds.ite ans ((Run.no E).both (Run.no E))).congr fun i ↦ ?_
  unfold x
  cases z i <;> cases a i <;> rfl

private theorem regularRows_aux_resultCode {z : ∀ i, Option (Vec ℤ (J i).F.I.n)}
    (h : SP E (fun i ↦ regularRows_aux_input (J i))) (ha : SP E (fun i ↦ RowProgram.ans (z i)))
    (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ .ipAnswer (regularRows_aux_result (J i) (z i))) := by
  have hd := (regularRows_aux_basisCode h.fst).integerInverse fun i ↦ regularRows_aux_D (J i).F
  refine (hd.latticeSolve ha.snd hs).share hs fun D l hx ↦ ?_
  have hz : SP D (fun i ↦ RowProgram.ans ((z i).map (regularRows_aux_D (J i).F).solve)) := by
    refine ((ha.fst.pull l).both hx).congr fun i ↦ ?_
    simp only [id_eq]
    cases z i with
    | some _ => rfl
    | none =>
      have he : (regularRows_aux_D (J i).F).solve 0 = 0 := by
        simpa using (regularRows_aux_D (J i).F).solve_mul 0
      change Value.pair (.bit false) (.heights ((regularRows_aux_D (J i).F).solve 0)) = _
      rw [he]; rfl
  exact (regularRows_aux_completeCode (h.snd.snd.fst.pull l) hz).integer (l.silent hs)
end

private theorem regularRows_aux_labelBound (J : regularRows_aux_Instance Δ k) : J.H.m ≤ Δ * J.F.I.L.m := by
  rw [J.label.1]
  refine Nat.mul_le_mul (J.F.minors _ J.F.full.symm (regularRows_aux_r J.F) id)
    ((Set.ncard_le_card _).trans ?_)
  rw [Nat.card_eq_fintype_card,← labellingOrder (L := J.F.I.L) (AddEquiv.refl _)]

section
variable {Ω : Type 1} (g : Ω → ℕ)
private def regularRows_aux_sizeBound (g m : Ω → ℕ) :=
  ∀ a, ∃ b, ∀ u, g u = a → m u ≤ b

private theorem regularRows_aux_trials (J : Ω → regularRows_aux_Instance Δ k) (u : ∀ i, Vec ℤ (J i).F.I.n)
    (hm : regularRows_aux_sizeBound g (fun i ↦ (J i).H.m)) :
    ∃ z : ∀ i, Option (Vec ℤ (J i).F.I.n),
      RowProgram.uniform g (fun i ↦ .pair (regularRows_aux_input (J i)) (.heights (u i))) (fun i ↦ RowProgram.ans (z i)) ∧
      ∀ i, RowProgram.best (regularRows_aux_good (J i) (u i)) (regularRows_aux_price (J i)) (z i) := by
  obtain ⟨q,d,e,_,_,run⟩ := constraintsBoundedOnCircuitDirections (Δ - 1 + k) (Δ * (Δ+1))
  let x := fun i ↦ Value.pair (regularRows_aux_input (J i)) (.heights (u i))
  let y := fun i ↦ regularRows_aux_query (J i) (u i)
  let I := fun i ↦ regularRows_aux_trial (J i) (u i)
  let Q := fun i ↦ regularRows_aux_extra (J i) (u i)
  let s := fun i ↦ (I i).size + (Q i).count
  have hy : RowProgram.uniform g x y := by
    have a : SP (RowProgram.env x) x := Run.arg _
    exact RowProgram.isp _ (regularRows_aux_queryCode a.fst a.snd (fun _ ↦ rfl))
  have size : Time (fun i ↦ (y i).words) s := by
    have a : SP (RowProgram.env y) (fun i ↦ (Q i).input (I i).input) := Run.arg _
    exact (((a.fst.snd.fst.len.add a.fst.snd.snd.snd.snd.fst.len).add
      a.fst.fst.fst.len).add a.snd.fst.len).idx_time
  let ok := fun i out ↦ ∃ a, out = Value.ipAnswer a ∧ (I i).Correct (Q i) a
  have call : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ D E C,
      ∀ i, ((J i).H.G ≃+ G) → Runs q D E (s i) (y i) (ok i) C := by
    intro G _ _
    obtain ⟨C,hC⟩ := run G
    refine ⟨d (Fintype.card G),e (Fintype.card G),C,fun i f ↦ ?_⟩
    rw [← labellingOrder (L := (J i).H) f]
    exact hC (I i) (Q i) f (regularRows_aux_rank (J i).F) (regularRows_aux_blocks (J i).F).1
      (regularRows_aux_Tfull (J i).F) (fun l v hv ↦ regularRows_aux_bound (J i).F v hv (regularRows_aux_indices (J i) l))
  obtain ⟨out,hout,ho⟩ := regularRows_aux_invoke (x := y) (g := g) (fun i ↦ (J i).H) size hm call
  choose a ha hc using ho
  choose z hz hb using fun i ↦ regularRows_aux_trial_ok (J i) (u i) (a i) (hc i)
  have H := RowProgram.pair (RowProgram.id g x) (RowProgram.comp hy hout)
  refine ⟨z,regularRows_aux_bind H ?_,hb⟩
  have a' := Run.arg (RowProgram.env (fun i ↦ Value.pair (x i) (out i)))
  exact regularRows_aux_read a'.fst.snd.len (a'.snd.congr fun i ↦ (ha i).trans (congrArg Value.ipAnswer (hz i)))

private theorem regularRows_aux_optimize (J : Ω → regularRows_aux_Instance Δ k)
    (hm : regularRows_aux_sizeBound g (fun i ↦ (J i).F.I.L.m)) :
    ∃ a : ∀ i, Answer (J i).F.I.n,
      RowProgram.uniform g (fun i ↦ regularRows_aux_input (J i)) (fun i ↦ .ipAnswer (a i)) ∧
      ∀ i, (J i).F.I.problem.Correct (a i) := by
  let L := fun i ↦ regularRows_aux_list (J i)
  let x := fun i ↦ regularRows_aux_input (J i)
  have hc : SP (RowProgram.env x) x := Run.arg _
  have H : regularRows_aux_sizeBound (fun j : Scan L ↦ g j.1) (fun j ↦ (J j.1).H.m) := by
    intro a
    obtain ⟨b,hb⟩ := hm a
    exact ⟨Δ * b,fun i hi ↦ (regularRows_aux_labelBound _).trans (Nat.mul_le_mul_left Δ (hb _ hi))⟩
  obtain ⟨z,hz,hb⟩ := regularRows_aux_trials (fun j : Scan L ↦ g j.1) (fun j ↦ J j.1)
    (fun j ↦ (L j.1).get j.2) H
  let best := fun i ↦ RowProgram.min (regularRows_aux_price (J i)) (fun j : Fin (L i).length ↦ z ⟨i,j⟩)
  have hy : RowProgram.uniform g x (fun i ↦ RowProgram.ans (best i)) :=
    RowProgram.batch_min (L := L) (enc := fun _ ↦ .heights) (v := z)
      (RowProgram.sp _ (regularRows_aux_priceCode hc)) (RowProgram.isp _ (regularRows_aux_listCode hc (fun _ ↦ rfl))) hz
  refine ⟨fun i ↦ regularRows_aux_result (J i) (best i),RowProgram.comp (RowProgram.pair (RowProgram.id g x) hy) (RowProgram.isp _ ?_),
    fun i ↦ regularRows_aux_best_ok (J i) _ (fun j ↦ hb ⟨i,j⟩)⟩
  have h := Run.arg (RowProgram.env (fun i ↦ Value.pair (x i) (RowProgram.ans (best i))))
  exact regularRows_aux_resultCode h.fst h.snd (fun _ ↦ rfl)
end

/-! ### Quotient and proximity subroutines -/

private def regularRows_aux_lpOk (I : StrictIP.Data) (Δ : ℕ) (out : Value) :=
  ∃ a : LinearReply I.n, a.Correct (region I.A I.b) I.c.val I.L.γ ∧
    ((out = .pair a.encode (.bit false) ∧ a = .infeasible) ∨
     ∃ v : Fractions I.n, out = .pair a.encode (.fractions v) ∧
       WorkingVertex I Δ (a.workingCost I.c.val) v)

private def regularRows_aux_accepted (q l : Value) : Prop :=
  (∃ y, q = withResult y) ∧ ∃ n y z, l = .pair (.pair (.idx n) y) z ∧ n ≠ 0

private theorem regularRows_aux_flags (F : regularRows_aux_Frame Δ k) {q l}
    (hq : QuotientReply F.I.L (regularRows_aux_B F) q) (hl : regularRows_aux_lpOk F.I Δ l) :
    ∃ (b : Bool) (m : ℕ) (x y z : Value),
      q = .pair (.bit b) x ∧ l = .pair (.pair (.idx m) y) z := by
  obtain ⟨a,_,h⟩ := hl
  have hx : ∃ z, l = .pair a.encode z := h.elim (fun h ↦ ⟨_,h.1⟩) (fun ⟨_,h,_⟩ ↦ ⟨_,h⟩)
  obtain ⟨z,rfl⟩ := hx
  have ha : a.encode = .pair (.idx (regularRows_aux_tag a)) (regularRows_aux_payload a) := by cases a <;> rfl
  rcases hq with ⟨rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact ⟨_,_,_,_,_,rfl,congrArg (·.pair z) ha⟩

private theorem regularRows_aux_reject (F : regularRows_aux_Frame Δ k) {q l}
    (hq : QuotientReply F.I.L (regularRows_aux_B F) q) (hl : regularRows_aux_lpOk F.I Δ l)
    (hn : ¬ regularRows_aux_accepted q l) : F.I.problem.Correct .infeasible := by
  intro x hx
  rcases hq with ⟨_,h⟩ | ⟨H,rfl,_⟩
  · exact h ⟨x,hx.2.2.2⟩
  obtain ⟨a,ha,h⟩ := hl
  have hx' := ((agrees F.I x).mp hx).1
  have hx : ∃ z, l = .pair a.encode z := h.elim (fun h ↦ ⟨_,h.1⟩) (fun ⟨_,h,_⟩ ↦ ⟨_,h⟩)
  obtain ⟨z,rfl⟩ := hx
  cases a with
  | infeasible => exact ha _ hx'
  | optimal _ => exact hn ⟨⟨_,rfl⟩,_,_,_,rfl,by decide⟩
  | unbounded _ _ _ => exact hn ⟨⟨_,rfl⟩,_,_,_,rfl,by decide⟩

private theorem regularRows_aux_accept (F : regularRows_aux_Frame Δ k) {q l}
    (hq : QuotientReply F.I.L (regularRows_aux_B F) q) (hl : regularRows_aux_lpOk F.I Δ l)
    (h : regularRows_aux_accepted q l) :
    ∃ (H : Labelling.{0} F.I.n) (a : LinearReply F.I.n) (v : Fractions F.I.n),
      QuotientLabelling F.I.L (regularRows_aux_B F) H ∧
      a.Correct (region F.I.A F.I.b) F.I.c.val F.I.L.γ ∧
      WorkingVertex F.I Δ (a.workingCost F.I.c.val) v ∧
      q = withResult H.input ∧ l = .pair a.encode (.fractions v) := by
  obtain ⟨⟨y,hy⟩,m,w,z,he,hn⟩ := h
  rcases hq with ⟨rfl,_⟩ | ⟨H,hq,hH⟩
  · simp [noResult,withResult] at hy
  obtain ⟨a,ha,⟨rfl,rfl⟩|⟨v,hv,h⟩⟩ := hl
  · simp [LinearReply.encode] at he
    exact (hn he.1.1.symm).elim
  exact ⟨H,a,v,hH,ha,h,hq,hv⟩

section
variable {Ω : Type 1} (g : Ω → ℕ) (F : Ω → regularRows_aux_Frame Δ k)

private theorem regularRows_aux_both (hΔ : 1 ≤ Δ)
    (hm : regularRows_aux_sizeBound g (fun i ↦ (F i).I.L.m)) :
    ∃ q l : Ω → Value,
      RowProgram.uniform g (fun i ↦ regularRows_aux_frameInput (F i)) (fun i ↦ .pair (q i) (l i)) ∧
      (∀ i, QuotientReply (F i).I.L (regularRows_aux_B (F i)) (q i)) ∧
      ∀ i, regularRows_aux_lpOk (F i).I Δ (l i) := by
  obtain ⟨p,d,e,_,_,hp⟩ := integralityAndLabel.2.1 Δ
  obtain ⟨t,ht⟩ := proximityInColumnSpace Δ hΔ
  let x := fun i ↦ regularRows_aux_frameInput (F i)
  let B := fun i ↦ regularRows_aux_B (F i)
  let I := fun i ↦ (F i).I
  let y := fun i ↦ Value.pair (I i).L.input (.integerMatrix (B i))
  have hx : SP (RowProgram.env x) x := Run.arg _
  have hy : RowProgram.uniform g x y := RowProgram.sp _ (hx.fst.fst.both (regularRows_aux_basisCode hx))
  have size : Time (fun i ↦ (y i).words) (fun i ↦ (I i).n + (I i).L.m) := by
    have h := Run.arg (RowProgram.env y)
    exact (h.snd.len.add h.fst.fst.len).idx_time
  have hq : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ D E C, ∀ i, ((I i).L.G ≃+ G) →
      Runs p D E ((I i).n + (I i).L.m) (y i) (QuotientReply (I i).L (B i)) C := by
    intro G _ _
    obtain ⟨C,hC⟩ := hp G
    refine ⟨d (Fintype.card G),e (Fintype.card G),C,fun i f ↦ ?_⟩
    rw [← labellingOrder (L := (I i).L) f]
    exact hC _ _ _ f (regularRows_aux_det (F i)) ((F i).minors _ (F i).full.symm (regularRows_aux_r (F i)) id)
  obtain ⟨q,qq,hq⟩ := regularRows_aux_invoke (x := y) (g := g) (fun i ↦ (I i).L) size hm hq
  have sz : Time (fun i ↦ (I i).input.words) (fun i ↦ (I i).size) := by
    have h := Run.arg (RowProgram.env (fun i ↦ (I i).input))
    exact ((h.snd.fst.len.add h.snd.snd.snd.fst.len).add h.fst.fst.len).idx_time
  have call : ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ D E C, ∀ i, ((I i).L.G ≃+ G) →
      Runs t D E (I i).size (I i).input (regularRows_aux_lpOk (I i) Δ) C := by
    intro G _ _
    obtain ⟨D,E,h⟩ := ht G
    exact ⟨D,E,1,fun i f ↦ h (I i) f (F i).full (F i).minors⟩
  obtain ⟨l,ll,hl⟩ := regularRows_aux_invoke (x := fun i ↦ (I i).input) (g := g) (fun i ↦ (I i).L) sz hm call
  exact ⟨q,l,RowProgram.pair (RowProgram.comp hy qq) (RowProgram.comp (RowProgram.sp _ hx.fst) ll),hq,hl⟩

private theorem regularRows_aux_frames (hΔ : 1 ≤ Δ)
    (hm : regularRows_aux_sizeBound g (fun i ↦ (F i).I.L.m)) :
    ∃ a : ∀ i, Answer (F i).I.n,
      RowProgram.uniform g (fun i ↦ regularRows_aux_frameInput (F i)) (fun i ↦ .ipAnswer (a i)) ∧
      ∀ i, (F i).I.problem.Correct (a i) := by
  let x := fun i ↦ regularRows_aux_frameInput (F i)
  obtain ⟨q,l,h,hq,hl⟩ := regularRows_aux_both g F hΔ hm
  let R := fun i ↦ regularRows_aux_accepted (q i) (l i)
  have test : RowProgram.uniform g x (fun i ↦ .bit (decide (R i))) := by
    choose b m u v z e₁ e₂ using fun i ↦ regularRows_aux_flags (F i) (hq i) (hl i)
    have hh := regularRows_aux_congr h (fun i ↦ congrArg₂ Value.pair (e₁ i) (e₂ i))
    refine regularRows_aux_bind hh ?_
    have a := Run.arg (RowProgram.env fun i ↦ Value.pair (.pair (.bit (b i)) (u i))
      (.pair (.pair (.idx (m i)) (v i)) (z i)))
    exact (a.fst.fst.holds.conj (a.snd.fst.fst.eq (Run.zero _)).neg).iff fun i ↦ by
      simp [R,regularRows_aux_accepted,e₁,e₂,withResult]
  let U := {i // R i}
  choose H a v hH ha hv eq el using fun i : U ↦ regularRows_aux_accept (F i.1) (hq i.1) (hl i.1) i.2
  let J := fun i : U ↦ (⟨F i.1,H i,hH i,a i,ha i,v i,hv i⟩ : regularRows_aux_Instance Δ k)
  have hj : RowProgram.uniform (fun i : U ↦ g i.1) (fun i ↦ x i.1) (fun i ↦ regularRows_aux_input (J i)) := by
    have hh := regularRows_aux_congr (regularRows_aux_pull (Subtype.val : U → Ω) h)
      (fun i ↦ congrArg₂ Value.pair (eq i) (el i))
    refine RowProgram.pair (RowProgram.id _ _) (regularRows_aux_bind hh ?_)
    have b := Run.arg (RowProgram.env fun i : U ↦ Value.pair (withResult (H i).input)
      (.pair (a i).encode (.fractions (v i))))
    exact b.fst.snd.both b.snd
  have bound : regularRows_aux_sizeBound (fun i : U ↦ g i.1) (fun i ↦ (J i).F.I.L.m) := by
    intro a
    obtain ⟨b,hb⟩ := hm a
    exact ⟨b,fun i ↦ hb i.1⟩
  obtain ⟨ans,code,ok⟩ := regularRows_aux_optimize (fun i : U ↦ g i.1) J bound
  let result := fun i ↦ if h : R i then ans ⟨i,h⟩ else (Answer.infeasible : Answer (F i).I.n)
  refine ⟨result,regularRows_aux_branch test ?_ ?_,?_⟩
  · exact regularRows_aux_congr (RowProgram.comp hj code) fun i ↦ by
      unfold result; rw [dite_eq_left i.2]
  · refine RowProgram.sp _ ?_
    let E := RowProgram.env (fun i : {i // ¬ R i} ↦ x i.1)
    exact ((Run.no E).both (Run.no E)).congr fun i ↦ by
      unfold result; rw [dite_eq_right i.2]; rfl
  intro i
  unfold result
  split
  · exact ok ⟨i,‹_›⟩
  exact regularRows_aux_reject _ (hq i) (hl i) ‹_›
end

/-! ### Finding the regular rows and eliminating dependent columns -/

private def regularRows_aux_rows (I : StrictIP.Data) := fun i ↦ whole (I.A i)

private theorem regularRows_aux_full {Ω : Type 1} (g : Ω → ℕ) (I : Ω → StrictIP.Data)
    (hΔ : 1 ≤ Δ) (hf : ∀ i, (overQ (I i).A).rank = (I i).n)
    (ha : ∀ i, RankMinors (I i).A Δ) (hr : ∀ i, RegularAfter (I i).A k)
    (hm : regularRows_aux_sizeBound g (fun i ↦ (I i).L.m)) :
    ∃ a : ∀ i, Answer (I i).n,
      RowProgram.uniform g (fun i ↦ (I i).input) (fun i ↦ .ipAnswer (a i)) ∧
      ∀ i, (I i).problem.Correct (a i) := by
  obtain ⟨q,test,d,e,run⟩ := findingRegularSubmatrix k
  let y := fun i ↦ rationalRows (I i).n (regularRows_aux_rows (I i))
  have search : ∀ i, ∃ S, SuccessfulCandidate (overQ (I i).A) k S ∧
      ∃ t, IExec (regularRows_aux_compile test q) (y i) t (.pair (.bit true) (.mask S)) ∧
        t.time ≤ 4 * ((I i).p + (I i).n + 2)^d ∧
        t.bits ≤ 4 * ((I i).p + (I i).n + (y i).width + 2)^e := by
    intro i
    have he : (Matrix.of fun j ↦ (regularRows_aux_rows (I i) j).val) = overQ (I i).A := by
      ext; simp [regularRows_aux_rows,intVec,overQ]
    obtain ⟨O,ho,hO⟩ := hr i
    have hp := run _ _ (regularRows_aux_rows (I i))
    dsimp only at hp
    rw [he] at hp
    have reg : RegularSelection (overQ (I i).A) k Oᶜ := by
      refine ⟨hO,?_⟩
      rw [compl_compl]
      exact ho
    obtain ⟨t,out,b,⟨_,ht,hw,S,rfl,hS,_⟩,hex,hb⟩ :=
      regularRows_aux_inline (regularRows_aux_rows (I i)) k test q _ _ (hp (hf i) ⟨_,reg⟩)
    simp only [one_mul] at ht hw
    exact ⟨S,hS,b,hex,hb.1.trans (Nat.mul_le_mul_left 4 ht),
      hb.2.trans (hw.trans (Nat.le_mul_of_pos_left _ (by decide)))⟩
  choose S hS hs using search
  let x := fun i ↦ (I i).input
  have hy : RowProgram.uniform g x y := by
    have h := Run.arg (RowProgram.env x)
    refine RowProgram.sp _ (h.snd.snd.snd.fst.len.both (h.snd.fst.len.vec fun D l hi ↦ ?_))
    have row := (h.snd.fst.pull l).get (i := fun i ↦ i.2) hi
    exact row.both (row.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp [regularRows_aux_rows,whole])
  have sz : Time (fun i ↦ (y i).words) (fun i ↦ (I i).p + (I i).n) := by
    have h := Run.arg (RowProgram.env y)
    exact (h.snd.len.add h.fst).idx_time
  have hq := RowProgram.call (g := g) (x := y) (y := fun i ↦ .pair (.bit true) (.mask (S i)))
    (q := regularRows_aux_compile test q) (d := fun _ ↦ d) (e := fun _ ↦ e) (C := fun _ ↦ 4)
    sz (fun _ ↦ ⟨d+e+4,fun _ _ ↦ by omega⟩) hs
  let F : Ω → regularRows_aux_Frame Δ k := fun i ↦ ⟨I i,hf i,ha i,S i,hS i⟩
  have load : RowProgram.uniform g x (fun i ↦ regularRows_aux_frameInput (F i)) :=
    RowProgram.pair (RowProgram.id _ _) (regularRows_aux_bind (RowProgram.comp hy hq) (Run.arg _).snd)
  obtain ⟨a,code,ok⟩ := regularRows_aux_frames g F hΔ hm
  exact ⟨a,RowProgram.comp load code,ok⟩

private theorem regularRows_aux_after {s} {A : Mat ℤ p n} {P : Mat ℤ n s}
    (h : ∀ X, LinearIndepOn ℚ (overQ (A*P)).row X ↔ LinearIndepOn ℚ (overQ A).row X)
    (hr : RegularAfter A k) : RegularAfter (A*P) k := by
  obtain ⟨O,ho,r,T,tu,ht⟩ := hr
  refine ⟨O,?_,r,T,tu,fun Y ↦ (regularRows_aux_transfer h Subtype.val_injective Y).trans (ht Y)⟩
  rw [castMM,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
  exact (rank_mul_le_left ..).trans ho

private theorem regularRows_aux_rowEquiv (I : StrictIP.Data) :
    RowAnswer I.L I.c I.A (fun _ ↦ none) (some ∘ I.b) = I.problem.Correct := by
  unfold RowAnswer Inequalities.Correct
  congr 1 <;> funext z <;>
    simp [StrictIP.Data.problem,Inequalities.plain,Inequalities.Feasible,Inequalities.Direction,
      Within,Recedes,Pi.le_def]

private def regularRows_aux_reduced (I : StrictIP.Data) {s : ℕ} (P : Mat ℤ I.n s)
    (H : Labelling.{0} s) (w : Fractions s) : StrictIP.Data :=
  ⟨I.p,s,H,I.A * P,I.b,w⟩

private def regularRows_aux_data (I : StrictIP.Data) {s : ℕ} (P : Mat ℤ I.n s) (Q : Mat ℤ s I.n) :=
  factorInput I.L I.c I.A (fun _ ↦ none) (some ∘ I.b) P Q

private theorem regularRows_aux_unpack (I : StrictIP.Data) {s : ℕ} (P : Mat ℤ I.n s) (Q : Mat ℤ s I.n)
    {post : ICode} {d e : ℕ} {out : Value}
    (h : LinealityReduction I.L I.c I.A (fun _ ↦ none) (some ∘ I.b) P Q post d e out) :
    ∃ (H : Labelling.{0} s) (w : Fractions s) (memory : Value),
      H.m ≤ I.L.m ∧ out = reducedOutput memory H w (I.A*P) (fun _ ↦ none) (some ∘ I.b) ∧
      ∀ ans, (regularRows_aux_reduced I P H w).problem.Correct ans →
        let x := recoveryInput (regularRows_aux_data I P Q) memory ans
        Solves post d e x.words x I.problem.Correct := by
  obtain ⟨H,w,ray,saved,⟨π,hπ,_⟩,_,_,hout,back⟩ := h
  refine ⟨H,w,_,?_,hout,?_⟩
  · rw [labellingOrder (L := H) (AddEquiv.refl _),labellingOrder (L := I.L) (AddEquiv.refl _)]
    exact Fintype.card_le_of_surjective π hπ
  intro ans hans
  rw [← regularRows_aux_rowEquiv] at hans
  obtain ⟨t,v,hex,hc,ht,hw,a,rfl,ha,_⟩ := back ans hans
  rw [regularRows_aux_rowEquiv] at ha
  exact ⟨t,_,hex,hc,ht,hw,a,rfl,ha⟩

section
variable {Ω : Type 1} (I : Ω → StrictIP.Data) {s : Ω → ℕ}
    (P : ∀ i, Mat ℤ (I i).n (s i)) (Q : ∀ i, Mat ℤ (s i) (I i).n)

private theorem regularRows_aux_factorCode
    (h : RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input)
      (fun i ↦ factorOutput (P i) (Q i))) :
    RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input)
      (fun i ↦ regularRows_aux_data (I i) (P i) (Q i)) := by
  refine regularRows_aux_bind (RowProgram.pair (RowProgram.id _ _) h) ?_
  have a := Run.arg (RowProgram.env (fun i ↦ Value.pair (I i).input (factorOutput (P i) (Q i))))
  have b := a.fst.snd.snd.fst
  have lo : SP _ (fun i ↦ .ends (fun _ : Fin (I i).p ↦ (none : Option ℤ))) :=
    b.len.vec fun D _ _ ↦ (Run.no D).both ((Run.zeroQ D).congr fun _ ↦ by simp)
  exact (a.fst.fst.both (a.fst.snd.fst.both (lo.both
    ((regularRows_aux_ends b).both a.fst.snd.snd.snd)))).both a.snd.snd

private theorem regularRows_aux_reduce (hΔ : 1 ≤ Δ)
    (hs : ∀ i, (overQ (I i).A).rank = s i) (hp : ∀ i, Q i * P i = 1)
    (hq : ∀ i, (I i).A * P i * Q i = (I i).A)
    (ha : ∀ i, RankMinors ((I i).A * P i) Δ)
    (hf : ∀ i, (overQ ((I i).A * P i)).rank = s i)
    (hr : ∀ i, RegularAfter ((I i).A * P i) k)
    (code : RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input)
      (fun i ↦ factorOutput (P i) (Q i))) :
    ∃ a : ∀ i, Answer (I i).n,
      RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input) (fun i ↦ .ipAnswer (a i)) ∧
      ∀ i, (I i).problem.Correct (a i) := by
  let g := fun i ↦ (I i).L.m
  let x := fun i ↦ regularRows_aux_data (I i) (P i) (Q i)
  let N := fun i ↦ (I i).p + (I i).n + s i + g i
  have size : Time (fun i ↦ (x i).words) N := by
    have h := Run.arg (RowProgram.env x)
    exact (((h.fst.snd.fst.len.add h.snd.fst.len).add h.snd.snd.len).add h.fst.fst.fst.len).idx_time
  obtain ⟨pre,post,run⟩ := removingLineality.2
  obtain ⟨b,hb⟩ := regularRows_aux_groupBound
    (fun G _ _ d e _ ↦ ∀ i, ((I i).L.G ≃+ G) → Runs pre d e (N i) (x i)
      (LinealityReduction (I i).L (I i).c (I i).A (fun _ ↦ none) (some ∘ (I i).b)
        (P i) (Q i) post d e)) (by
      intro G _ _
      obtain ⟨d,e,h⟩ := run G
      exact ⟨d,e,1,fun i f ↦ h _ _ _ _ _ _ _ _ _ _ f (hs i) (hp i) (hq i)⟩)
  choose U hU using fun i ↦ regularRows_aux_iso (I i).L
  choose d e C hd he _ h using fun i ↦ hb _ (U i)
  choose t y ht _ tt tw hy using fun i ↦ h i i (hU i).some
  have bound : ∀ a, ∃ B, ∀ i, g i = a → d i ≤ B ∧ e i ≤ B ∧ 1 ≤ B := by
    refine fun a ↦ ⟨b a + 1,fun i hi ↦ ?_⟩
    subst a
    exact ⟨(hd i).trans (Nat.le_succ _),(he i).trans (Nat.le_succ _),by omega⟩
  have hx := regularRows_aux_factorCode I P Q code
  have forward : RowProgram.uniform g (fun i ↦ (I i).input) y :=
    RowProgram.comp hx (RowProgram.call (q := pre) (d := d) (e := e) (C := fun _ ↦ 1) size bound
      (fun i ↦ ⟨_,ht i,tt i,tw i⟩))
  choose H w mem hH eq back using fun i ↦ regularRows_aux_unpack (I i) (P i) (Q i) (hy i)
  let K := fun i ↦ regularRows_aux_reduced (I i) (P i) (H i) (w i)
  have inputs : RowProgram.uniform g (fun i ↦ (I i).input) (fun i ↦ (K i).input) := by
    refine regularRows_aux_bind (RowProgram.pair (RowProgram.id _ _) (regularRows_aux_congr forward eq)) ?_
    have a := Run.arg (RowProgram.env (fun i ↦ Value.pair (I i).input
      (reducedOutput (mem i) (H i) (w i) ((I i).A * P i) (fun _ ↦ none) (some ∘ (I i).b))))
    have r := a.snd.snd
    exact r.fst.both (r.snd.fst.both (a.fst.snd.snd.fst.both r.snd.snd.snd.snd))
  obtain ⟨a,call,ok⟩ := regularRows_aux_full g K hΔ hf ha hr
    (fun m ↦ ⟨m,fun i hi ↦ (hH i).trans hi.le⟩)
  let z := fun i ↦ recoveryInput (x i) (mem i) (a i)
  have recover : RowProgram.uniform g (fun i ↦ (I i).input) z :=
    RowProgram.pair hx (RowProgram.pair (regularRows_aux_bind (regularRows_aux_congr forward eq) (Run.arg _).fst) (RowProgram.comp inputs call))
  choose t out hex _ time width ans eo good using fun i ↦ back i (a i) (ok i)
  refine ⟨ans,regularRows_aux_congr (RowProgram.comp recover ?_) eo,good⟩
  exact RowProgram.call (q := post) (x := z) (d := d) (e := e) (C := fun _ ↦ 1)
    Small.base bound (fun i ↦ ⟨_,hex i,time i,width i⟩)
end

private theorem regularRows_aux_all {Ω : Type 1} (I : Ω → StrictIP.Data)
    (hΔ : 1 ≤ Δ) (ha : ∀ i, RankMinors (I i).A Δ) (hr : ∀ i, RegularAfter (I i).A k) :
    ∃ a : ∀ i, Answer (I i).n,
      RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input) (fun i ↦ .ipAnswer (a i)) ∧
      ∀ i, (I i).problem.Correct (a i) := by
  obtain ⟨q,d,e,h⟩ := removingLineality.1 Δ hΔ
  choose t out hex _ ht hw P Q ho h₁ h₂ hb hf _ hi using fun i ↦ h _ _ _ (ha i)
  refine regularRows_aux_reduce I P Q hΔ (fun _ ↦ rfl) h₁ (fun i ↦ (h₂ i).symm) hb hf
    (fun i ↦ regularRows_aux_after (hi i) (hr i)) ?_
  let x := fun i ↦ Value.pair (.idx (I i).n) (.integerMatrix (I i).A)
  have sz : Time (fun i ↦ (x i).words) (fun i ↦ (I i).p + (I i).n) := by
    have a := Run.arg (RowProgram.env x)
    exact (a.snd.len.add a.fst).idx_time
  have a := Run.arg (RowProgram.env (fun i ↦ (I i).input))
  refine RowProgram.comp (RowProgram.sp _ (a.snd.snd.snd.fst.len.both a.snd.fst)) (regularRows_aux_congr ?_ ho)
  exact RowProgram.call (q := q) (x := x) (d := fun _ ↦ d) (e := fun _ ↦ e) (C := fun _ ↦ 1)
    sz (fun _ ↦ ⟨d+e+1,fun _ _ ↦ by omega⟩) (fun i ↦ ⟨_,hex i,ht i,hw i⟩)

/-! ### Initialization and the case of no columns -/

/-- In dimension zero the empty numerator array is the only candidate. -/
private def regularRows_aux_empty (I : StrictIP.Data) : Answer I.n :=
  if (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ ∀ j, 0 ≤ I.b j
  then .optimal I.c.num else .infeasible

private theorem regularRows_aux_emptyCorrect (I : StrictIP.Data) (h : I.n = 0) :
    I.problem.Correct (regularRows_aux_empty I) := by
  have unique (x y : Vec ℤ I.n) : x = y := funext fun j ↦ by have := j.isLt; omega
  have iff (x : Vec ℤ I.n) : I.problem.Feasible x ↔
      (I.L.e.symm 0).val = (I.L.e.symm I.L.r).val ∧ ∀ j, 0 ≤ I.b j := by
    rw [unique x 0]
    simp [StrictIP.Data.problem, Inequalities.plain, Inequalities.Feasible, Within,
      evaluate, Pi.le_def, ← Fin.ext_iff, and_comm]
  unfold regularRows_aux_empty
  split
  · rename_i ok
    exact ⟨(iff _).mpr ok, fun y _ ↦ by rw [unique y I.c.num]⟩
  rename_i hn
  exact fun x hx ↦ hn ((iff x).mp hx)

private theorem regularRows_aux_emptyProgram {Ω : Type*} {E : Env Ω} {I : Ω → StrictIP.Data}
    (hs : ∀ u, E.oracle u = silent) (he : E.src = fun u ↦ (I u).input) :
    Act E (fun u ↦ .ipAnswer (regularRows_aux_empty (I u))) := by
  have arg : Act E (fun u ↦ (I u).input) := Act.arg E he
  have h : Seed.SP E (fun u ↦ (I u).input) := (Seed.Run.arg E).congr (congrFun he)
  have group := (Seed.labellingGroup (L := fun u ↦ (I u).L) h.fst).fst.eq h.fst.snd.snd
  have b := h.snd.snd.fst
  have rhs : Seed.SP E (fun u ↦ .bit (decide (∀ i, 0 ≤ (I u).b i))) := by
    refine b.len.all (R := fun u i ↦ 0 ≤ (I u).b i) fun _ r hi ↦ ?_
    have t := (b.pull r).get (i := fun i ↦ i.2) hi
    exact ((t.subQ t).leQ t).iff fun _ ↦ by simp
  have yes := (Seed.Run.yes E).both ((Seed.Run.no E).both h.snd.snd.snd.fst)
  have no := (Seed.Run.no E).both (Seed.Run.no E)
  have out : Seed.SP E (fun u ↦ .ipAnswer (regularRows_aux_empty (I u))) := by
    refine ((group.conj rhs).ite yes no).congr fun u ↦ ?_
    unfold regularRows_aux_empty
    split <;> rfl
  obtain ⟨_, tab⟩ := arg.fst.fst
  obtain ⟨_, same⟩ := arg
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  obtain ⟨_, run⟩ := Seed.Integral.discrete hs out
  rw [he] at run
  exact ⟨_, ((init.comp init.out.first).pair same).comp run⟩

private theorem regularRows_aux_pullRun {Ω ι : Type 1} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {x y : Ω → Value}
    {q : ICode} (h : Seed.Integral.Runs N P x q y) (f : ι → Ω) :
    Seed.Integral.Runs (N ∘ f) (P ∘ f) (x ∘ f) q (y ∘ f) := by
  obtain ⟨t,he,ht,hw⟩ := h
  exact ⟨t ∘ f,fun i ↦ he (f i),ht.pull f,hw.pull f⟩

private theorem regularRows_aux_init {Ω : Type 1} (I : Ω → StrictIP.Data) (hn : ∀ i, (I i).n ≠ 0) :
    Act (make (fun i ↦ (I i).size) (fun i ↦ (I i).input) (Rows.words.pull I))
      (fun i ↦ RowProgram.pad (I i).input) := by
  let E := make (fun i ↦ (I i).size) (fun i ↦ (I i).input) (Rows.words.pull I)
  have h : Act E (fun i ↦ (I i).input) := Act.arg E rfl
  exact Act.begin (E := E) (fun _ ↦ rfl) h h.snd.snd.snd (fun i ↦ Nat.pos_of_ne_zero (hn i))
    (((Run.one E).both (Run.oneQ E)).both (Run.arg E))

private theorem regularRows_aux_assemble {Ω : Type 1} (I : Ω → StrictIP.Data)
    (a : ∀ i, Answer (I i).n)
    (code : RowProgram.uniform (fun i ↦ (I i).L.m) (fun i ↦ (I i).input) (fun i ↦ .ipAnswer (a i)))
    (ok : ∀ i, (I i).problem.Correct (a i)) :
    ∃ q : ICode, ∀ m : ℕ, ∃ d e, ∀ i, (I i).L.m = m →
      Solves q d e (I i).size (I i).input (I i).problem.Correct := by
  let E := make (fun i ↦ (I i).size) (fun i ↦ (I i).input) (Rows.words.pull I)
  let R := fun i ↦ (I i).n = 0
  have h : Act E (fun i ↦ (I i).input) := Act.arg E rfl
  obtain ⟨p,test⟩ := h.snd.snd.snd.fst.len.empty
  obtain ⟨q,nil⟩ := regularRows_aux_emptyProgram (I := I) (E := E) (fun _ ↦ rfl) rfl
  obtain ⟨s,start⟩ := regularRows_aux_init (fun i : {i // ¬R i} ↦ I i.1) (fun i ↦ i.2)
  obtain ⟨r,run⟩ := code
  refine ⟨.branch p q (.comp s r),fun m ↦ ?_⟩
  let U := {i // (I i).L.m = m}
  let f : U → Ω := Subtype.val
  let C := R ∘ f
  let v := fun i ↦ if R i then regularRows_aux_empty (I i) else a i
  have full : Seed.Integral.Runs (E.N ∘ f) (E.pre ∘ f) (E.src ∘ f)
      (.branch p q (.comp s r)) (fun i ↦ .ipAnswer (v (f i))) := by
    refine regularRows_aux_split (C := C) (regularRows_aux_pullRun test f) ?_ ?_
    · have eq : (fun i : {i // C i} ↦ Value.ipAnswer (v (f i.1))) =
          (fun i ↦ Value.ipAnswer (regularRows_aux_empty (I (f i.1)))) := by
        funext i
        exact congrArg Value.ipAnswer (ite_eq_left i.2)
      rw [eq]
      exact regularRows_aux_pullRun nil (fun i : {i // C i} ↦ f i.1)
    let j := fun i : {i // ¬C i} ↦ f i.1
    have eq : (fun i : {i // ¬C i} ↦ Value.ipAnswer (v (f i.1))) =
        (fun i ↦ Value.ipAnswer (a (j i))) := by
      funext i
      exact congrArg Value.ipAnswer (ite_eq_right i.2)
    rw [eq]
    have pos := regularRows_aux_pullRun start (fun i : {i // ¬C i} ↦ ⟨j i,i.2⟩)
    exact pos.comp (run (N := E.N ∘ j) (P := E.pre ∘ j) j m (fun i ↦ i.1.2)
      ⟨E.words.pull j,E.width.pull j⟩)
  obtain ⟨t,he,ht,e,hw⟩ := full
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨d,e,fun i hi ↦ ?_⟩
  let u : U := ⟨i,hi⟩
  refine ⟨_,_,he u,(Seed.Integral.noCalls (he u)).1,?_,?_,v i,rfl,?_⟩
  · rw [one_mul]; exact hd u
  · rw [one_mul]; exact hw u _ le_rfl
  unfold v
  split
  · exact regularRows_aux_emptyCorrect _ ‹_›
  exact ok i

/-- Theorem 1.5 (Integer programming with a regular row matroid).
For fixed Δ, k and G, solve (1.2) in deterministic strongly polynomial time when rank-order minors
have magnitude at most Δ and deleting rows of rank at most k leaves a regular row matroid. Neither
the deletion set nor a TU representation is supplied. -/
theorem regularRows (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ p : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ I : StrictIP.Data,
        (I.L.G ≃+ G) → RankMinors I.A Δ → RegularAfter I.A k →
        Solves p d e I.size I.input I.problem.Correct := by
  let D := {I : StrictIP.Data // RankMinors I.A Δ ∧ RegularAfter I.A k}
  let I : D → StrictIP.Data := Subtype.val
  obtain ⟨a,code,ok⟩ := regularRows_aux_all I hΔ (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  obtain ⟨q,run⟩ := regularRows_aux_assemble I a code ok
  refine ⟨q,?_⟩
  intro G _ _
  obtain ⟨d,e,h⟩ := run (Fintype.card G)
  exact ⟨d,e,fun J f ha hr ↦ h ⟨J,ha,hr⟩ (labellingOrder (L := J.L) f)⟩

end GroupConstrainedIP

end GroupOptimization
