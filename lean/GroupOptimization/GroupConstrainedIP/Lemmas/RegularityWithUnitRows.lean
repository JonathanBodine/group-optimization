import Challenges.GroupConstrainedIP.Lemmas.RowData
import GroupOptimization.GroupConstrainedIP.Lemmas.RegularRowMatroids

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

/-! ### Closing the padded guesses and characterizing their image -/

section

open Finset

variable {p n h k : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]

private def recognition_aux_span (v : Fin p → V) (S : Finset (Fin p)) :=
  Submodule.span ℚ (v '' (S : Set (Fin p)))

/-- A dependent guess repeats the trial with the empty independent set. -/
private def recognition_aux_basis (v : Fin p → V) (S : Finset (Fin p)) :=
  if LinearIndepOn ℚ v (S : Set (Fin p)) then S else ∅

private def recognition_aux_close (v : Fin p → V) (S : Finset (Fin p)) :=
  univ.filter fun i ↦ v i ∈ recognition_aux_span v (recognition_aux_basis v S)

private theorem recognition_aux_indep (v : Fin p → V) (S : Finset (Fin p)) :
    LinearIndepOn ℚ v (recognition_aux_basis v S : Set (Fin p)) := by
  unfold recognition_aux_basis
  split
  · assumption
  rw [coe_empty]
  exact linearIndepOn_empty _ _

private theorem recognition_aux_dim {v : Fin p → V} {S : Finset (Fin p)}
    (hi : LinearIndepOn ℚ v (S : Set (Fin p))) :
    Module.finrank ℚ (recognition_aux_span v S) = S.card := by
  rw [recognition_aux_span, finrank_span_set_eq_ncard hi.id_image, hi.injOn.ncard_image]
  simp

private theorem recognition_aux_sound [FiniteDimensional ℚ V] (v : Fin p → V)
    {S : Finset (Fin p)} (hs : S.card ≤ h) :
    let T := recognition_aux_close v S
    (∀ i, v i ∈ recognition_aux_span v T → i ∈ T) ∧
      Module.finrank ℚ (recognition_aux_span v T) ≤ h := by
  intro T
  have he : recognition_aux_span v T ≤ recognition_aux_span v (recognition_aux_basis v S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  refine ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _,he hi⟩, (Submodule.finrank_mono he).trans ?_⟩
  rw [recognition_aux_dim (recognition_aux_indep v S)]
  unfold recognition_aux_basis
  split <;> simp [hs]

private theorem recognition_aux_cover (v : Fin p → V) (S : Finset (Fin p))
    (hs : Module.finrank ℚ (recognition_aux_span v S) ≤ h) :
    ∃ B ∈ choices (List.finRange p) h,
      ∀ i, i ∈ recognition_aux_close v B ↔ v i ∈ recognition_aux_span v S := by
  obtain ⟨b,hb,_,he,hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℚ v)
    (Set.empty_subset (S : Set (Fin p)))
  let B := b.toFinset
  have hB : (B : Set (Fin p)) = b := Set.coe_toFinset _
  have hI : LinearIndepOn ℚ v (B : Set (Fin p)) := hB.symm ▸ hi
  have eq : recognition_aux_span v B = recognition_aux_span v S := by
    unfold recognition_aux_span
    rw [hB]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hb)) (Submodule.span_le.mpr he)
  refine ⟨B,mem_choices List.mem_finRange ?_,fun i ↦ ?_⟩
  · rw [← recognition_aux_dim hI,eq]
    exact hs
  · simp [recognition_aux_close,recognition_aux_basis,hI,eq]

private abbrev recognition_aux_pair (p n : ℕ) := Finset (Fin n) × Finset (Fin p)

private def recognition_aux_rows (A : Mat ℤ p n) (J : Finset (Fin n)) :=
  (overQ (A.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n))).row

private def recognition_aux_trial (A : Mat ℤ p n) (a : recognition_aux_pair p n) :
    recognition_aux_pair p n :=
  let J := recognition_aux_close (overQ A).col a.1
  (J, recognition_aux_close (recognition_aux_rows A J) a.2)

private def recognition_aux_trials (A : Mat ℤ p n) (h k : ℕ) :=
  (choices (List.finRange n) h ×ˢ choices (List.finRange p) k).map (recognition_aux_trial A)

private theorem recognition_aux_colRank (A : Mat ℤ p n) (J : Finset (Fin n)) :
    (overQ (A.submatrix id (Subtype.val : J → Fin n))).rank =
      Module.finrank ℚ (recognition_aux_span (overQ A).col J) := by
  rw [rank_eq_finrank_span_cols, recognition_aux_span]
  exact congrArg (fun s ↦ Module.finrank ℚ (Submodule.span ℚ s)) (Set.ext fun v ↦
    ⟨fun ⟨i,hi⟩ ↦ ⟨i,i.property,hi⟩,fun ⟨i,hi,he⟩ ↦ ⟨⟨i,hi⟩,he⟩⟩)

private theorem recognition_aux_rowRank (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :
    (overQ (Near.restrict A R Jᶜ)).rank =
      Module.finrank ℚ (recognition_aux_span (recognition_aux_rows A J) R) := by
  rw [rank_eq_finrank_span_row, recognition_aux_span]
  exact congrArg (fun s ↦ Module.finrank ℚ (Submodule.span ℚ s)) (Set.ext fun v ↦
    ⟨fun ⟨i,hi⟩ ↦ ⟨i,i.property,hi⟩,fun ⟨i,hi,he⟩ ↦ ⟨⟨i,hi⟩,he⟩⟩)

private theorem recognition_aux_mem (A : Mat ℤ p n) (h k : ℕ) (J : Finset (Fin n))
    (R : Finset (Fin p)) :
    (J,R) ∈ recognition_aux_trials A h k ↔ CandidatePair A h k J R := by
  unfold CandidatePair DeletionTest
  rw [recognition_aux_colRank,recognition_aux_rowRank]
  constructor
  · rintro hm
    obtain ⟨⟨s,t⟩,hm,eq⟩ := List.mem_map.mp hm
    obtain ⟨hs,ht⟩ := List.mem_product.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hc,hj⟩ := recognition_aux_sound (overQ A).col (choices_card hs)
    obtain ⟨hd,hr⟩ := recognition_aux_sound
      (recognition_aux_rows A (recognition_aux_close (overQ A).col s)) (choices_card ht)
    exact ⟨⟨hc,hd⟩,hj,hr,trivial⟩
  · rintro ⟨⟨hc,hd⟩,hj,hr,_⟩
    obtain ⟨s,hs,he⟩ := recognition_aux_cover _ _ hj
    obtain ⟨t,ht,hf⟩ := recognition_aux_cover _ _ hr
    have ej : recognition_aux_close (overQ A).col s = J := by
      ext i
      exact (he i).trans ⟨hc i,fun hi ↦ Submodule.subset_span (Set.mem_image_of_mem _ hi)⟩
    have er : recognition_aux_close (recognition_aux_rows A J) t = R := by
      ext i
      exact (hf i).trans ⟨hd i,fun hi ↦ Submodule.subset_span (Set.mem_image_of_mem _ hi)⟩
    exact List.mem_map.mpr ⟨(s,t),List.mem_product.mpr ⟨hs,ht⟩,by
      simp only [recognition_aux_trial,ej]
      rw [ej,er]⟩

end

/-! ### Computing both closures by Gram determinants -/

section

variable {p n : ℕ} {ι κ μ : Type}

/-- Reordering coordinates preserves every dependence on the row labels. -/
private theorem recognition_aux_perm (v : ι → κ → ℚ) (e : μ ≃ κ) (S : Set ι) :
    LinearIndepOn ℚ (fun i j ↦ v i (e j)) S ↔ LinearIndepOn ℚ v S := by
  let f : (κ → ℚ) →ₗ[ℚ] (μ → ℚ) := ⟨⟨fun x ↦ x ∘ e, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hf : Function.Injective f := fun _ _ h ↦ funext fun j ↦ by
    simpa [f] using congrFun h (e.symm j)
  exact f.linearIndependent_iff (LinearMap.ker_eq_bot.mpr hf)

private theorem recognition_aux_gram (M : Mat ℚ p n) (S : Finset (Fin p)) :
    let B := M.submatrix (S.orderEmbOfFin rfl) id
    (B * Bᵀ).det ≠ 0 ↔ LinearIndepOn ℚ M.row (S : Set (Fin p)) := by
  intro B
  have h : (B * Bᵀ).det ≠ 0 ↔ LinearIndependent ℚ B.row := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_row_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
      linearIndependent_iff_card_eq_finrank_span]
    simp only [Set.finrank, ← rank_eq_finrank_span_row, rank_self_mul_transpose]
  exact h.trans (linearIndependent_equiv (S.orderIsoOfFin rfl).toEquiv
    (f := fun i : S ↦ M.row i))

private theorem recognition_aux_insert {V : Type} [AddCommGroup V] [Module ℚ V]
    (v : Fin p → V) (S : Finset (Fin p)) (i : Fin p) :
    let B := recognition_aux_basis v S
    (i ∈ B ∨ ¬ LinearIndepOn ℚ v (↑(insert i B) : Set (Fin p))) ↔
      i ∈ recognition_aux_close v S := by
  intro B
  rw [recognition_aux_close,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  change _ ↔ v i ∈ recognition_aux_span v B
  rw [← not_iff_not, Finset.coe_insert,linearIndepOn_insert_iff,
    and_iff_right (recognition_aux_indep v S)]
  by_cases hi : i ∈ B
  · have hm : v i ∈ recognition_aux_span v B := Submodule.subset_span (Set.mem_image_of_mem _ hi)
    simp [hi,hm]
  · simp [hi,recognition_aux_span]

private def recognition_aux_block (A : Mat ℤ p n) (a : recognition_aux_pair p n) :
    Mat ℤ a.2ᶜ.card a.1ᶜ.card :=
  A.submatrix (a.2ᶜ.orderEmbOfFin rfl) (a.1ᶜ.orderEmbOfFin rfl)

private def recognition_aux_enc (a : recognition_aux_pair p n) : Value :=
  .pair (.mask a.1) (.mask a.2)

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
  {M : ∀ u, Mat ℚ (p u) (n u)} {S : ∀ u, Finset (Fin (p u))}

private theorem recognition_aux_pickRows (ha : SP E (fun u ↦ .mat (M u)))
    (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mat ((M u).submatrix ((S u).orderEmbOfFin rfl) id)) := by
  have hr := hs.orderedIndices (r := fun u ↦ (S u).card) fun _ ↦ rfl
  exact hr.len.vec fun _ l hi ↦ (ha.pull l).line ((hr.pull l).indexAt hi)

private theorem recognition_aux_pickCols {J : ∀ u, Finset (Fin (n u))}
    (ha : SP E (fun u ↦ .mat (M u))) (hj : SP E (fun u ↦ .mask (J u))) :
    SP E (fun u ↦ .mat ((M u).submatrix id ((J u).orderEmbOfFin rfl))) := by
  have hc := hj.orderedIndices (r := fun u ↦ (J u).card) fun _ ↦ rfl
  refine ha.len.vec fun _ l hi ↦ (hc.len.pull l).vector fun _ r hi' ↦ ?_
  exact (((ha.pull l).line hi).pull r).entry ((hc.pull (r.trans l)).indexAt hi')

private theorem recognition_aux_testIndep {κ : Ω → Type} (v : ∀ u, Fin (p u) → κ u → ℚ)
    (e : ∀ u, Fin (n u) ≃ κ u)
    (ha : SP E (fun u ↦ .mat (Matrix.of fun i j ↦ v u i (e u j))))
    (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .bit (decide (LinearIndepOn ℚ (v u) (S u : Set (Fin (p u)))))) := by
  let A := fun u ↦ Matrix.of fun i j ↦ v u i (e u j)
  let B := fun u ↦ (A u).submatrix ((S u).orderEmbOfFin rfl) id
  have hb : SP E (fun u ↦ .mat (B u)) := recognition_aux_pickRows ha hs
  have hg : SP E (fun u ↦ .mat (B u * (B u)ᵀ)) := by
    refine hb.len.vec fun _ l hi ↦ (hb.len.pull l).vector fun _ r hj ↦ ?_
    exact (((hb.pull l).line hi).pull r).dot ((hb.pull (r.trans l)).line hj)
  exact (hg.determinant.eqQ (Run.zeroQ E)).neg.iff fun u ↦
    (recognition_aux_gram (A u) (S u)).trans (recognition_aux_perm (v u) (e u) _)

private theorem recognition_aux_computeClose {κ : Ω → Type} (v : ∀ u, Fin (p u) → κ u → ℚ)
    (e : ∀ u, Fin (n u) ≃ κ u)
    (ha : SP E (fun u ↦ .mat (Matrix.of fun i j ↦ v u i (e u j))))
    (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mask (recognition_aux_close (v u) (S u))) := by
  have hb : SP E (fun u ↦ .mask (recognition_aux_basis (v u) (S u))) :=
    ((recognition_aux_testIndep v e ha hs).ite hs hs.len.empty).congr fun u ↦ by
      unfold recognition_aux_basis
      split <;> rfl
  refine hs.len.mask fun D l hi ↦ ?_
  have ht := recognition_aux_testIndep (E := D) (fun i ↦ v i.1) (fun i ↦ e i.1)
    (ha.pull l) ((hb.pull l).insert hi)
  exact (((hb.pull l).mem hi).disj ht.neg).iff fun _ ↦ recognition_aux_insert ..

private theorem recognition_aux_compl (hs : SP E (fun u ↦ .mask (S u))) :
    SP E (fun u ↦ .mask (S u)ᶜ) :=
  hs.len.mask fun _ l hi ↦ ((hs.pull l).mem hi).neg.iff fun _ ↦ Finset.mem_compl.symm

variable {A : ∀ u, Mat ℤ (p u) (n u)} {a : ∀ u, recognition_aux_pair (p u) (n u)}

private theorem recognition_aux_computeTrial
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hw : SP E (fun u ↦ recognition_aux_enc (a u))) :
    SP E (fun u ↦ recognition_aux_enc (recognition_aux_trial (A u) (a u))) := by
  have ht : SP E (fun u ↦ .mat (overQ (A u))ᵀ) :=
    hn.vec fun _ l hi ↦ (ha.pull l).matrixColumn hi
  let J := fun u ↦ recognition_aux_close (overQ (A u)).col (a u).1
  have hj : SP E (fun u ↦ .mask (J u)) := recognition_aux_computeClose
    (fun u ↦ (overQ (A u)).col) (fun _ ↦ Equiv.refl _) ht hw.fst
  have hr := recognition_aux_computeClose (fun u ↦ recognition_aux_rows (A u) (J u))
    (fun u ↦ ((J u)ᶜ.orderIsoOfFin rfl).toEquiv)
    (recognition_aux_pickCols ha (recognition_aux_compl hj)) hw.snd
  exact hj.both hr

private theorem recognition_aux_computeTrials (h k : ℕ)
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .mat (overQ (A u)))) :
    SP E (fun u ↦ .list recognition_aux_enc (recognition_aux_trials (A u) h k)) := by
  have hj := hn.choicesList (Run.const E h) ((hn.idx_time.add (.const 1)).pow h)
  have hr := ha.len.choicesList (Run.const E k) ((ha.len.idx_time.add (.const 1)).pow k)
  refine (hj.product hr).listMap (f := fun u ↦ recognition_aux_trial (A u))
    (d := fun _ ↦ recognition_aux_enc) ?_
  intro D l hw
  exact recognition_aux_computeTrial (hn.pull l) (ha.pull l) hw

end

/-! ### Regularity after enlarging the deletion sets -/

section

open Regular

variable {p n h k : ℕ} {ι κ ι' κ' : Type}

private theorem recognition_aux_reorder {C : Matrix ι κ ℚ}
    (h : RegularRows C) (f : ι' ≃ ι) (g : κ' ≃ κ) :
    RegularRows (C.submatrix f g) := by
  obtain ⟨r,T,ht,he⟩ := h
  refine ⟨r,T.submatrix f id,ht.submatrix _ _,fun S ↦ ?_⟩
  exact (recognition_aux_perm (C.row ∘ f) g S).trans
    ((linearIndepOn_equiv f).trans ((he _).trans (linearIndepOn_equiv f).symm))

private def recognition_aux_aug (B : Mat ℤ p n) : Mat ℤ (n+p) n :=
  ((1 : Mat ℤ n n).fromRows B).submatrix finSumFinEquiv.symm id

private theorem recognition_aux_id (B : Mat ℤ p n) :
    (overQ (recognition_aux_aug B)).submatrix (Fin.castAdd p) id = 1 := by
  ext i j
  simp [recognition_aux_aug,overQ, Matrix.one_apply]

private def recognition_aux_regular (B : Mat ℤ p n) :=
  RegularRows (overQ (recognition_aux_aug B))

private theorem recognition_aux_blockReg (A : Mat ℤ p n) (a : recognition_aux_pair p n) :
    recognition_aux_regular (recognition_aux_block A a) ↔
      RegularRows (overQ ((1 : Matrix ↥(a.1ᶜ) ↥(a.1ᶜ) ℤ).fromRows
        (Near.restrict A a.2ᶜ a.1ᶜ))) := by
  let f := (a.2ᶜ.orderIsoOfFin rfl).toEquiv
  let g := (a.1ᶜ.orderIsoOfFin rfl).toEquiv
  let e := finSumFinEquiv.symm.trans (Equiv.sumCongr g f)
  let C := overQ ((1 : Matrix ↥(a.1ᶜ) ↥(a.1ᶜ) ℤ).fromRows (Near.restrict A a.2ᶜ a.1ᶜ))
  have he : overQ (recognition_aux_aug (recognition_aux_block A a)) = C.submatrix e g := by
    ext i j
    induction i using Fin.addCases with
    | left i => simp [recognition_aux_aug,overQ,C,e,Matrix.one_apply]
    | right i => simp [recognition_aux_aug,overQ,C,e]; rfl
  unfold recognition_aux_regular
  rw [he]
  refine ⟨fun h ↦ ?_, fun h ↦ recognition_aux_reorder h e g⟩
  have hh := recognition_aux_reorder h e.symm g.symm
  simpa [submatrix_submatrix] using hh

private theorem recognition_aux_blockTU (A : Mat ℤ p n) (a : recognition_aux_pair p n) :
    TotallyUnimodular (recognition_aux_block A a) ↔
      (Near.restrict A a.2ᶜ a.1ᶜ).IsTotallyUnimodular := by
  let f := (a.2ᶜ.orderIsoOfFin rfl).toEquiv
  let g := (a.1ᶜ.orderIsoOfFin rfl).toEquiv
  let B := Near.restrict A a.2ᶜ a.1ᶜ
  change TotallyUnimodular (B.submatrix f g) ↔ TotallyUnimodular B
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix f g⟩
  simpa [submatrix_submatrix] using h.submatrix f.symm g.symm

/-- Normalize on the unit rows. Restricting the resulting scaled TU matrix contracts
the extra unit rows and deletes the extra ordinary rows. -/
private theorem recognition_aux_smaller {A : Mat ℤ p n} {a b : recognition_aux_pair p n}
    (ha : recognition_aux_regular (recognition_aux_block A a))
    (hj : a.1 ⊆ b.1) (hr : a.2 ⊆ b.2) :
    recognition_aux_regular (recognition_aux_block A b) := by
  let B := recognition_aux_block A a
  have hd : ((overQ (recognition_aux_aug B)).submatrix (Fin.castAdd a.2ᶜ.card) id).det ≠ 0 := by
    rw [recognition_aux_id, det_one]
    exact one_ne_zero
  have hs := (scalingTest.1 _ _ hd).mp ha
  dsimp only [Regular.normalize] at hs
  rw [recognition_aux_id,inv_one,Matrix.mul_one] at hs
  obtain ⟨ht,u,t,hu,hv,he⟩ := hs
  let sub {m : ℕ} (X Y : Finset (Fin m)) (h : X ⊆ Y) : Fin X.card → Fin Y.card :=
    fun i ↦ (Y.orderIsoOfFin rfl).symm ⟨X.orderEmbOfFin rfl i,h (X.orderEmbOfFin_mem _ i)⟩
  have spec {m : ℕ} (X Y : Finset (Fin m)) (h : X ⊆ Y) (i) :
      Y.orderEmbOfFin rfl (sub X Y h i) = X.orderEmbOfFin rfl i :=
    congrArg Subtype.val ((Y.orderIsoOfFin rfl).apply_symm_apply _)
  let c := sub b.1ᶜ a.1ᶜ (compl_le_compl hj)
  let r := sub b.2ᶜ a.2ᶜ (compl_le_compl hr)
  let f := Fin.append (Fin.castAdd a.2ᶜ.card ∘ c) (Fin.natAdd a.1ᶜ.card ∘ r)
  have hsub : recognition_aux_aug (recognition_aux_block A b) =
      (recognition_aux_aug B).submatrix f c := by
    have hc : Function.Injective c := by
      intro i j hij
      apply (b.1ᶜ.orderEmbOfFin rfl).injective
      rw [← spec _ _ (compl_le_compl hj) i, ← spec _ _ (compl_le_compl hj) j]
      exact congrArg _ hij
    ext i j
    induction i using Fin.addCases with
    | left i => simp [f,recognition_aux_aug,Matrix.one_apply,hc.eq_iff]
    | right i => simp [f,recognition_aux_aug,B,recognition_aux_block,c,r,spec]
  unfold recognition_aux_regular
  rw [hsub]
  exact Scalable.regular ⟨_,u ∘ f,t ∘ c,ht.submatrix f c,fun i ↦ hu _,fun j ↦ hv _,
    fun i j ↦ he _ _⟩

private theorem recognition_aux_success {A : Mat ℤ p n}
    (hw : ∃ J R, RegularDeletionWitness A h k J R) :
    ∃ a ∈ recognition_aux_trials A h k, recognition_aux_regular (recognition_aux_block A a) := by
  obtain ⟨J,R,hj,hr,hg⟩ := hw
  rw [recognition_aux_colRank] at hj
  obtain ⟨s,hs,he⟩ := recognition_aux_cover _ _ hj
  let C := recognition_aux_close (overQ A).col s
  have hJ : J ⊆ C := fun i hi ↦ (he i).mpr (Submodule.subset_span (Set.mem_image_of_mem _ hi))
  have hk : (overQ (Near.restrict A R Cᶜ)).rank ≤ k :=
    (rank_submatrix_le (overQ (Near.restrict A R Jᶜ)) id
      (fun i : ↥(Cᶜ) ↦ (⟨i.val,compl_le_compl hJ i.property⟩ : ↥(Jᶜ)))).trans hr
  rw [recognition_aux_rowRank] at hk
  obtain ⟨t,ht,hf⟩ := recognition_aux_cover _ _ hk
  have hR : R ⊆ recognition_aux_close (recognition_aux_rows A C) t :=
    fun i hi ↦ (hf i).mpr (Submodule.subset_span (Set.mem_image_of_mem _ hi))
  exact ⟨recognition_aux_trial A (s,t),List.mem_map.mpr ⟨_,List.mem_product.mpr ⟨hs,ht⟩,rfl⟩,
    recognition_aux_smaller ((recognition_aux_blockReg A (J,R)).mpr hg) hJ hR⟩

end

/-! ### Supplying the identity basis to Lemma 12.1 -/

section

variable {p n : ℕ}

private def recognition_aux_fractions (B : Mat ℤ p n) (i : Fin p) : Fractions n :=
  ⟨B i,fun _ ↦ 1,fun _ ↦ Nat.zero_lt_one⟩

private def recognition_aux_scaleInput (B : Mat ℤ p n) :=
  scalingInput (recognition_aux_fractions (recognition_aux_aug B)) (Fin.castAdd p)

private def recognition_aux_tuInput (B : Mat ℤ p n) :=
  Value.pair (.idx n) (.integerMatrix B)

private theorem recognition_aux_scaleSpec {q : ICode} {d e : ℕ}
    (hq : ∀ (p n : ℕ) (A : Fin p → Fractions n) (r : Fin n → Fin p),
      let C := Matrix.of fun i ↦ (A i).val
      (C.submatrix r id).det ≠ 0 →
      Runs q d e (p+n) (scalingInput A r) (ScalingReply (Regular.normalize C r)))
    (B : Mat ℤ p n) :
    Runs q d e (n+p+n) (recognition_aux_scaleInput B)
      fun out ↦ ∃ z, out = .pair (.bit (decide (recognition_aux_regular B))) z := by
  let C := overQ (recognition_aux_aug B)
  let r : Fin n → Fin (n+p) := Fin.castAdd p
  have hc : (Matrix.of fun i ↦ (recognition_aux_fractions (recognition_aux_aug B) i).val) = C := by
    ext i j
    simp [recognition_aux_fractions,Fractions.val,C,overQ]
  have hd : (C.submatrix r id).det ≠ 0 := by
    rw [recognition_aux_id,det_one]
    exact one_ne_zero
  have hr := hq _ _ (recognition_aux_fractions (recognition_aux_aug B)) r
  dsimp only at hr
  rw [hc] at hr
  obtain ⟨t,y,he,ho,ht,hb,hy⟩ := hr hd
  refine ⟨t,y,he,ho,ht,hb,?_⟩
  have hs := scalingTest.1 C r hd
  rcases hy with ⟨hy,hn⟩ | ⟨htu,⟨_,hsc,hy⟩ | ⟨u,v,hsc,hy⟩⟩
  · have h : ¬ recognition_aux_regular B := mt hs.mp hn
    rw [decide_eq_false h]
    exact ⟨_,hy⟩
  · have h : recognition_aux_regular B := hs.mpr ⟨htu,_,_,hsc⟩
    rw [decide_eq_true h]
    exact ⟨_,hy⟩
  · have h : recognition_aux_regular B := hs.mpr ⟨htu,_,_,hsc⟩
    rw [decide_eq_true h]
    exact ⟨_,hy⟩

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {B : ∀ u, Mat ℤ (p u) (n u)}

private theorem recognition_aux_computeAug (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ .mat (overQ (recognition_aux_aug (B u)))) := by
  have hi : SP E (fun u ↦ .mat (1 : Mat ℚ (n u) (n u))) := by
    refine hn.vec fun _ l i ↦ (hn.pull l).vector fun D r j ↦ ?_
    exact (((i.pull r).eqFin j).iteQ (Run.oneQ D) (Run.zeroQ D)).congr fun _ ↦ by
      rw [Matrix.one_apply]
  have hv := hi.concat (U := fun u ↦ Vec ℚ (n u)) (encode := fun _ ↦ Value.rats)
    (x := fun u ↦ (1 : Mat ℚ (n u) (n u)).row) (y := fun u ↦ (overQ (B u)).row) hb
  refine hv.congr fun u ↦ Value.vec_eq rfl fun i j he ↦ ?_
  obtain rfl := Fin.ext he
  congr 1
  ext t
  induction i using Fin.addCases with
  | left i => simp [recognition_aux_aug,overQ,Matrix.one_apply]
  | right i => simp [recognition_aux_aug,overQ]

private theorem recognition_aux_computeScale (hn : SP E (fun u ↦ .idx (n u)))
    (hb : SP E (fun u ↦ .mat (overQ (B u)))) :
    SP E (fun u ↦ recognition_aux_scaleInput (B u)) := by
  have ht := recognition_aux_computeAug hn hb
  have hd : SP E (fun u ↦ .rats fun _ : Fin (n u) ↦ ((1 : ℕ) : ℚ)) :=
    hn.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp
  refine (hn.both (ht.len.vec ?_)).both (hn.vec fun _ _ hi ↦ hi)
  exact fun _ l hi ↦ ((ht.pull l).line hi).both (hd.pull l)

end
/-! ### Execution bounds for the two matrix tests -/

section

variable {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop}

private theorem recognition_aux_call {q : ICode} {d e : ℕ} {s : Ω → ℕ}
    {x : Ω → Value} {accept : Ω → Value → Prop}
    (hs : Time N s) (hx : Seed.Integral.Fits N P x)
    (hr : ∀ u, Runs q d e (s u) (x u) (accept u)) :
    ∃ y, Seed.Integral.Runs N P x q y ∧ ∀ u, accept u (y u) := by
  choose t y he _ ht hb hy using hr
  refine ⟨y,⟨t,he,?_,?_⟩,hy⟩
  · exact ((hs.add (.const 2)).pow d).mono fun u ↦ by simpa using ht u
  · exact (((hs.of_time.add hx.2).add (.const 2)).pow e).mono fun u ↦ by simpa using hb u

private abbrev recognition_aux_input := ∀ {p n : ℕ}, Mat ℤ p n → Value
private abbrev recognition_aux_pred := ∀ {p n : ℕ}, Mat ℤ p n → Prop

/-- A charged test for every input size, including an empty retained rectangle. -/
private def recognition_aux_test (input : recognition_aux_input) (pred : recognition_aux_pred) :=
  ∃ q : ICode, ∀ {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop}
    {p n : Ω → ℕ} (B : ∀ u, Mat ℤ (p u) (n u)),
    Time N (fun u ↦ p u + n u) →
    Seed.Integral.Fits N P (fun u ↦ input (B u)) →
    Seed.Integral.Runs N P (fun u ↦ input (B u)) q (fun u ↦ .bit (decide (pred (B u))))

private theorem recognition_aux_tuTest :
    recognition_aux_test recognition_aux_tuInput TotallyUnimodular := by
  obtain ⟨q,d,e,hq⟩ := testingTotalUnimodularity
  refine ⟨q,?_⟩
  intro Ω N P p n B hs hx
  obtain ⟨y,hy,he⟩ := recognition_aux_call hs hx (fun u ↦ hq (B u))
  have eq : y = fun u ↦ Value.bit (decide (TotallyUnimodular (B u))) := by
    funext u
    obtain ⟨b,hb,h⟩ := he u
    simp [hb,← h]
  rwa [eq] at hy

/-- The program in the second conjunct of Lemma 12.1 works uniformly over both dimensions. -/
private theorem recognition_aux_regTest :
    recognition_aux_test recognition_aux_scaleInput recognition_aux_regular := by
  obtain ⟨q,d,e,hq⟩ := (scalingTest (p := 0) (n := 0)).2
  refine ⟨.comp q (.rational (.prim .fst)),?_⟩
  intro Ω N P p n B hs hx
  have hw : Time N (fun u ↦ n u + p u + n u) := (hs.add hs).mono fun _ ↦ by omega
  obtain ⟨y,hy,he⟩ := recognition_aux_call hw hx (fun u ↦ recognition_aux_scaleSpec hq (B u))
  choose z hz using he
  rw [funext hz] at hy
  exact hy.comp hy.out.first

end

/-! ### Testing the list and selecting the output -/

section

variable {p n : ℕ}

private def recognition_aux_flags (pred : recognition_aux_pred) (A : Mat ℤ p n)
    (xs : List (recognition_aux_pair p n)) :=
  Finset.univ.filter fun i : Fin xs.length ↦ pred (recognition_aux_block A (xs.get i))

private def recognition_aux_pass (xs : List (recognition_aux_pair p n))
    (F : Finset (Fin xs.length)) :=
  ((List.finRange xs.length).filter fun i ↦ decide (i ∈ F)).map xs.get

private theorem recognition_aux_passMem (pred : recognition_aux_pred) (A : Mat ℤ p n)
    (xs : List (recognition_aux_pair p n)) (a : recognition_aux_pair p n) :
    a ∈ recognition_aux_pass xs (recognition_aux_flags pred A xs) ↔
      a ∈ xs ∧ pred (recognition_aux_block A a) := by
  simp only [recognition_aux_pass,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    decide_eq_true_eq,recognition_aux_flags,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨xs.get_mem _,h⟩
  · rintro ⟨hm,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨i,h,rfl⟩

/-- The TU test returns both lists. The regularity test returns the first successful pair.
The failure bit is unreachable under the deletion promise. -/
private def recognition_aux_emit (find : Bool) (xs ys : List (recognition_aux_pair p n)) : Value :=
  if find then
    if h : 0 < ys.length then recognition_aux_enc (ys.get ⟨0,h⟩) else .bit false
  else .pair (.list recognition_aux_enc xs) (.list recognition_aux_enc ys)

private def recognition_aux_main (pred : recognition_aux_pred) (find : Bool)
    (A : Mat ℤ p n) (h k : ℕ) : Value :=
  let xs := recognition_aux_trials A h k
  recognition_aux_emit find xs (recognition_aux_pass xs (recognition_aux_flags pred A xs))

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {xs : ∀ u, List (recognition_aux_pair (p u) (n u))}
  {F : ∀ u, Finset (Fin (xs u).length)}

private theorem recognition_aux_post (find : Bool)
    (hx : SP E (fun u ↦ .list recognition_aux_enc (xs u)))
    (hf : SP E (fun u ↦ .mask (F u))) :
    SP E (fun u ↦ recognition_aux_emit find (xs u) (recognition_aux_pass (xs u) (F u))) := by
  let ys := fun u ↦ recognition_aux_pass (xs u) (F u)
  have hy : SP E (fun u ↦ .list recognition_aux_enc (ys u)) :=
    hf.selectedList.listMap (f := fun u ↦ (xs u).get) (d := fun _ ↦ recognition_aux_enc)
      fun _ l hi ↦ (hx.pull l).listGet hi
  cases find
  · exact hx.both hy
  let C := fun u ↦ 0 < (ys u).length
  apply ((Run.zero E).lt hy.len).branch
  · let i := fun u : {u // C u} ↦ (⟨0,u.2⟩ : Fin (ys u.1).length)
    exact ((hy.pull (E.on_lift C)).listGet (i := i) (Run.zero _)).congr fun u ↦ by
      simp only [recognition_aux_emit,ite_true]
      rw [dite_eq_left u.2]
  · exact (Run.no _).congr fun u ↦ by
      simp only [recognition_aux_emit,ite_true]
      rw [dite_eq_right u.2]

private def recognition_aux_prepare (input : recognition_aux_input) :=
  ∀ {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} (B : ∀ u, Mat ℤ (p u) (n u)),
    SP E (fun u ↦ .idx (n u)) → SP E (fun u ↦ .mat (overQ (B u))) →
    SP E (fun u ↦ input (B u))

private theorem recognition_aux_requests {input : recognition_aux_input}
    (prep : recognition_aux_prepare input)
    (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hx : SP E (fun u ↦ .list recognition_aux_enc (xs u))) :
    SP E (fun u ↦ .vec (xs u).length fun i ↦
      input (recognition_aux_block (A u) ((xs u).get i))) := by
  refine hx.len.vec fun D l hi ↦ ?_
  have hw := (hx.pull l).listGet (i := fun i ↦ i.2) hi
  have hj := recognition_aux_compl hw.fst
  have hr := recognition_aux_compl hw.snd
  exact prep _ hj.card (recognition_aux_pickRows (recognition_aux_pickCols (ha.pull l) hj) hr)

/-- Tabulate a call of the supplied integer program on each tested rectangle. -/
private theorem recognition_aux_batch {input : recognition_aux_input} {pred : recognition_aux_pred}
    (test : recognition_aux_test input pred)
    (hsize : Time E.N (fun u ↦ p u + n u))
    (fit : Seed.Integral.Fits E.N E.pre (fun u ↦ Value.vec (xs u).length fun i ↦
      input (recognition_aux_block (A u) ((xs u).get i)))) :
    ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ Value.vec (xs u).length fun i ↦
      input (recognition_aux_block (A u) ((xs u).get i))) q
      (fun u ↦ .mask (recognition_aux_flags pred (A u) (xs u))) := by
  obtain ⟨q,hq⟩ := test
  let m := fun u ↦ (xs u).length
  let a := fun i : Steps m ↦ (xs i.1).get i.2
  let B := fun i : Steps m ↦ recognition_aux_block (A i.1) (a i)
  let x := fun u ↦ Value.vec (m u) fun i ↦ input (B ⟨u,i⟩)
  have hx : Seed.Euclidean.Fits E.N E.pre x := fit
  have count : Seed.Euclidean.Runs E.N E.pre x (.rational (.prim .len))
      (fun u ↦ .idx (m u)) := hx.prim .len .len (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨.tab _ (.comp (.rational (.prim .get)) q),Seed.Euclidean.Runs.tab count hx ?_⟩
  intro y hy
  have get : Seed.Euclidean.Runs (fun i : Steps m ↦ E.N i.1) (fun i ↦ E.pre i.1) y
      (.rational (.prim .get)) (fun i ↦ input (B i)) :=
    hy.prim .get .get (fun i ↦ by simp [WithLiterals.Prim.eval,y,B,a]) fun i ↦ by
      simp [Prim.eval,y,B,a]
  have ht : Time (fun i : Steps m ↦ E.N i.1)
      (fun i ↦ (a i).2ᶜ.card + (a i).1ᶜ.card) := by
    refine (hsize.pull Sigma.fst).mono fun i ↦ Nat.add_le_add ?_ ?_
    · simpa using (Finset.card_le_univ (a i).2ᶜ)
    · simpa using (Finset.card_le_univ (a i).1ᶜ)
  have call := get.comp (hq B ht get.out)
  have he (i : Steps m) : Value.bit (decide (pred (B i))) =
      Value.bit (decide (i.2 ∈ recognition_aux_flags pred (A i.1) (xs i.1))) := by
    simp [recognition_aux_flags,B,a]
  rw [funext he] at call
  exact call

private theorem recognition_aux_run {input : recognition_aux_input} {pred : recognition_aux_pred}
    (prep : recognition_aux_prepare input) (test : recognition_aux_test input pred)
    (h k : ℕ) (find : Bool) (hs : ∀ u, E.oracle u = silent)
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .mat (overQ (A u)))) :
    ∃ q, Seed.Integral.Runs E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) q
      (fun u ↦ recognition_aux_main pred find (A u) h k) := by
  let xs := fun u ↦ recognition_aux_trials (A u) h k
  let F := fun u ↦ recognition_aux_flags pred (A u) (xs u)
  have hx := recognition_aux_computeTrials h k hn ha
  have hr := recognition_aux_requests prep ha hx
  obtain ⟨_,req⟩ := Seed.Integral.simulated (hr.integer hs)
  obtain ⟨_,bits⟩ := recognition_aux_batch (E := E) (A := A) (xs := xs) test
    (ha.len.idx_time.add hn.idx_time) req.out
  obtain ⟨_,list⟩ := Seed.Integral.simulated (hx.integer hs)
  have data := list.pair (req.comp bits)
  let D : Env Ω := ⟨fun _ ↦ silent, E.N,
    fun u ↦ .pair (.list recognition_aux_enc (xs u)) (.mask (F u)),
    E.pre,data.out.1,data.out.2⟩
  have arg : SP D (fun u ↦ .pair (.list recognition_aux_enc (xs u)) (.mask (F u))) := Run.arg _
  have post := recognition_aux_post find arg.fst arg.snd
  obtain ⟨_,finish⟩ := Seed.Integral.simulated (post.integer fun _ ↦ rfl)
  have fit : Seed.Integral.Fits E.N E.pre (fun u ↦ .pair (Seed.seed true) (E.src u)) :=
    ⟨(((Small.const 5).add E.words).add (.const 1)).mono fun u ↦ by
        simp only [Value.words]; have := Seed.sw true; omega,
      ((Small.const 3).max E.width).mono fun u ↦ max_le_max (Seed.sb true) le_rfl⟩
  exact ⟨_,(fit.first.pair data).comp finish⟩

end

/-! ### Zero matrices and construction of a rational unit -/

section

open Testing

private def recognition_aux_zero (p n : ℕ) (find : Bool) : Value :=
  let a : recognition_aux_pair p n := (Finset.univ, Finset.univ)
  if find then recognition_aux_enc a
  else .pair (deletionList [a]) (deletionList [a])

private def recognition_aux_result (pred : recognition_aux_pred) (find : Bool) (h k : ℕ)
    (I : Integral) : Value :=
  if I.A = 0 then recognition_aux_zero I.p I.n find
  else recognition_aux_main pred find I.A h k

variable {Ω : Type} {E : Env Ω} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}

private theorem recognition_aux_zeroTest (ha : Seed.SP E (fun u ↦ .mat (overQ (A u)))) :
    Seed.SP E (fun u ↦ .bit (decide (A u = 0))) := by
  have hz := ha.len.all (R := fun u i ↦ ∀ j, overQ (A u) i j = 0) fun D l hi ↦ by
    have row := (ha.pull l).get (i := fun i ↦ i.2) hi
    exact (row.len.all (R := fun i j ↦ overQ (A i.1) i.2 j = 0)
      fun _ r hj ↦ ((row.pull r).get (i := fun j ↦ j.2) hj).isZero).congr fun _ ↦
        congrArg Value.bit (congrArg (@decide _) (Subsingleton.elim _ _))
  exact hz.iff fun u ↦ by
    simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,Int.cast_eq_zero]
    exact ⟨fun h ↦ Matrix.ext h,fun h i j ↦ by rw [h]; rfl⟩

/-- A nonzero entry supplies the rational unit for the determinant programs. -/
private theorem recognition_aux_unit (ha : Seed.SP E (fun u ↦ .mat (overQ (A u))))
    (hz : ∀ u, A u ≠ 0) : Seed.SP E (fun _ ↦ .rat 1) := by
  have hex (u) : ∃ i, ∃ j, overQ (A u) i j ≠ 0 := by
    by_contra! he
    exact hz u (by ext i j; simpa [overQ] using he i j)
  have hi := ha.len.selectIndex hex fun _ l hi ↦ by
    have row := (ha.pull l).get (i := fun i ↦ i.2) hi
    exact (row.len.any (R := fun i j ↦ overQ (A i.1) i.2 j ≠ 0)
      fun _ r hj ↦ ((row.pull r).get (i := fun j ↦ j.2) hj).isZero.neg).congr fun _ ↦
        congrArg Value.bit (congrArg (@decide _) (Subsingleton.elim _ _))
  have row := ha.get (i := fun u ↦ Machine.pick (hex u)) hi
  have hj := row.len.selectIndex (fun u ↦ pick_spec (hex u))
    fun _ l hj ↦ ((row.pull l).get (i := fun j ↦ j.2) hj).isZero.neg
  have x := row.get (i := fun u ↦ Machine.pick (pick_spec (hex u))) hj
  exact (x.divQ x (fun u ↦ pick_spec (pick_spec (hex u)))).congr fun u ↦
    congrArg Value.rat (div_self (pick_spec (pick_spec (hex u))))

private theorem recognition_aux_zeroProgram (find : Bool) (hp : Seed.SP E (fun u ↦ .idx (p u)))
    (hn : Seed.SP E (fun u ↦ .idx (n u))) (hpos : ∀ u, p u + n u ≠ 0) :
    Seed.SP E (fun u ↦ recognition_aux_zero (p u) (n u) find) := by
  have pair := hn.univ.both hp.univ
  cases find
  · have one := pair.singleton (e := fun _ ↦ recognition_aux_enc)
      (a := fun u ↦ ((Finset.univ : Finset (Fin (n u))),(Finset.univ : Finset (Fin (p u)))))
    exact (one.both one).congr fun u ↦ by
      simp only [recognition_aux_zero,deletionList,ite_eq_right (hpos u)]
      rfl
  · exact pair

private theorem recognition_aux_eq {N : Ω → ℕ} {P : Ω → ℕ → Prop} {x a b : Ω → Value}
    {q : ICode} (h : Seed.Integral.Runs N P x q a) (he : ∀ u, a u = b u) :
    Seed.Integral.Runs N P x q b := by
  rwa [← funext he]

private theorem recognition_aux_positive {input : recognition_aux_input} {pred : recognition_aux_pred}
    (prep : recognition_aux_prepare input) (test : recognition_aux_test input pred)
    (h k : ℕ) (find : Bool) :
    let D := Integral.env.on (fun I ↦ ¬ I.dim = 0)
    ∃ q, Seed.Integral.Runs D.N D.pre (fun u ↦ .pair (Seed.seed false) (D.src u))
      q (fun u ↦ recognition_aux_result pred find h k u.1) := by
  intro D
  let C := fun u : {I : Integral // ¬ I.dim = 0} ↦ u.val.A = 0
  have arg : Seed.SP D (fun u ↦ u.val.input) := Seed.Run.arg _
  have ha : Seed.SP D (fun u ↦ .mat (overQ u.val.A)) := arg.snd
  obtain ⟨_,zero⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (recognition_aux_zeroTest ha)
  refine Seed.Integral.split (E := D) (C := C) zero ?_ ?_
  · have l := Seed.liftOn D C
    have out := recognition_aux_zeroProgram find (ha.len.pull l) (arg.fst.pull l) (fun u ↦ u.1.2)
    obtain ⟨_,done⟩ := Seed.Integral.discrete (fun _ ↦ rfl) out
    exact ⟨_,recognition_aux_eq done fun u ↦ by rw [recognition_aux_result,ite_eq_left u.2]⟩
  · let F := D.on (fun u ↦ ¬ C u)
    have l := Seed.liftOn D (fun u ↦ ¬ C u)
    have unit := recognition_aux_unit (ha.pull l) (fun u ↦ u.2)
    have start := ((Seed.Run.one F).both unit).both (Seed.Run.arg F)
    obtain ⟨_,init⟩ := Seed.Integral.discrete (fun _ ↦ rfl) start
    have src : SP F (fun u ↦ u.val.val.input) := Run.arg _
    have mat : SP F (fun u ↦ .mat (overQ u.val.val.A)) := src.snd
    obtain ⟨_,run⟩ := recognition_aux_run prep test h k find (fun _ ↦ rfl) src.fst mat
    exact ⟨_,recognition_aux_eq (init.comp run) fun u ↦ by
      rw [recognition_aux_result,ite_eq_right u.2]⟩

end

/-! ### The empty input and assembly of the integer programs -/

section

open Testing

variable {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {I : Ω → Integral}

private theorem recognition_aux_size
    (h : Seed.Integral.Fits N P (fun u ↦ (I u).input)) :
    ∃ q, Seed.Integral.Runs N P (fun u ↦ (I u).input) q (fun u ↦ .idx (I u).dim) := by
  have hp := h.second.comp (h.second.out.prim .len .len
    (b := fun u ↦ .idx (I u).p) (fun _ ↦ rfl) (fun _ ↦ rfl))
  have both := hp.pair h.first
  exact ⟨_,both.comp (both.out.prim .add .add (fun _ ↦ rfl) fun _ ↦ rfl)⟩

/-- A positive dimension sum supplies the index one by subtracting the last loop index. -/
private theorem recognition_aux_start :
    let D := Integral.env.on (fun I ↦ ¬ I.dim = 0)
    ∃ q, Seed.Integral.Runs D.N D.pre D.src q
      (fun u ↦ .pair (Seed.seed false) (D.src u)) := by
  intro D
  have fit : Seed.Integral.Fits D.N D.pre (fun u ↦ u.val.input) := ⟨D.words,D.width⟩
  obtain ⟨_,size⟩ := recognition_aux_size fit
  have same := fit.first.pair fit.second
  have pad := size.pair same
  let x := fun u : {I : Integral // ¬ I.dim = 0} ↦ Value.pair (.idx u.val.dim) u.val.input
  have short (u) : Seed.Short silent (x u).words (x u).width (x u) (Seed.countUnit Seed.left)
      (.idx 1) (3*(x u).words+22) := by
    have one : Seed.Short silent (x u).words (x u).width (x u) Seed.left (.idx u.val.dim) 1 := by
      apply Seed.Short.prim rfl
      · simp only [x,Value.words]; omega
      · exact le_rfl
      · exact Nat.zero_le _
    exact Seed.countUnit_short (one.mono (by decide)) (Nat.pos_of_ne_zero u.2)
      (by simp only [x,Value.words]; omega) le_rfl le_rfl
  choose t he ht hb _ using short
  have unit : Seed.Integral.Runs D.N D.pre x (.rational (Seed.countUnit Seed.left))
      (fun _ ↦ .idx 1) := by
    have hw : Time D.N (fun u ↦ (x u).words) := pad.out.1
    exact ⟨t,fun u ↦ .rational (he u),
      ((((Small.const 3).mul hw).add (.const 22)).mul
        ((((Small.const 8).mul hw).add (.const 80)).pow 2)).mono ht, pad.out.2.mono hb⟩
  exact ⟨_,(pad.comp (unit.pair unit)).pair same⟩

private theorem recognition_aux_empty (pred : recognition_aux_pred) (find : Bool) (h k : ℕ) :
    let D := Integral.env.on (fun I ↦ I.dim = 0)
    ∃ q, Seed.Integral.Runs D.N D.pre D.src q
      (fun u ↦ recognition_aux_result pred find h k u.1) := by
  intro D
  have fit : Seed.Integral.Fits D.N D.pre (fun u ↦ u.val.input) := ⟨D.words,D.width⟩
  have aux (u : {I : Integral // I.dim = 0}) : u.val.A = 0 := by
    have h : u.val.p + u.val.n = 0 := u.property
    ext i
    have := i.isLt
    omega
  cases find
  · have hn := fit.first.pair fit.first
    have yes := hn.comp (hn.out.prim .eq .eq
      (b := fun _ ↦ .bit true) (fun _ ↦ by simp [WithLiterals.Prim.eval])
      (fun _ ↦ by simp [Prim.eval]))
    refine ⟨_,recognition_aux_eq (yes.pair yes) fun u ↦ ?_⟩
    have hdim : u.val.p + u.val.n = 0 := u.property
    simp [recognition_aux_result,aux,recognition_aux_zero,deletionList,hdim]
  · refine ⟨_,recognition_aux_eq (fit.second.pair fit.second) fun u ↦ ?_⟩
    have hdim : u.val.p + u.val.n = 0 := u.property
    rw [recognition_aux_result,ite_eq_left (aux u)]
    apply congrArg₂ Value.pair
    · exact Value.vec_eq (by omega) fun i _ _ ↦ by have := i.isLt; omega
    · exact Value.vec_eq rfl fun i _ _ ↦ by have := i.isLt; omega

private theorem recognition_aux_program {input : recognition_aux_input} {pred : recognition_aux_pred}
    (prep : recognition_aux_prepare input) (test : recognition_aux_test input pred)
    (h k : ℕ) (find : Bool) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Integral,
      Runs q d e I.dim I.input (fun out ↦ out = recognition_aux_result pred find h k I) := by
  let E := Integral.env
  have fit : Seed.Integral.Fits E.N E.pre Integral.input := ⟨E.words,E.width⟩
  obtain ⟨_,size⟩ := recognition_aux_size fit
  have nn := fit.first.pair fit.first
  have zero := nn.comp (nn.out.prim .sub .sub (b := fun _ ↦ .idx 0)
    (fun _ ↦ by simp [WithLiterals.Prim.eval]) (fun _ ↦ by simp [Prim.eval]))
  have pair := size.pair zero
  have empty := pair.comp (pair.out.prim .eq .eq
    (b := fun I ↦ .bit (decide (I.dim = 0))) (fun _ ↦ rfl) (fun _ ↦ rfl))
  obtain ⟨_,start⟩ := recognition_aux_start
  obtain ⟨_,pos⟩ := recognition_aux_positive prep test h k find
  obtain ⟨q,t,he,ht,e,hb⟩ := Seed.Integral.split (E := E) (C := fun I ↦ I.dim = 0)
    (a := recognition_aux_result pred find h k) empty (recognition_aux_empty pred find h k)
    ⟨_,start.comp pos⟩
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,fun I ↦ ⟨t I,_,he I,(Seed.Integral.noCalls (he I)).1,?_,?_,rfl⟩⟩
  · rw [one_mul]; exact hd I
  · rw [one_mul]; exact hb I I.input.width le_rfl

end

/-! ### Correctness of both output formats -/

section

open Finset

variable {p n h k : ℕ}

private theorem recognition_aux_full (A : Mat ℤ p n) (ha : A = 0) (h k : ℕ) :
    CandidatePair A h k univ univ ∧ RetainedPair A h k univ univ ∧
      RegularDeletionWitness A h k univ univ := by
  have ht : (Near.restrict A (univ : Finset (Fin p))ᶜ
      (univ : Finset (Fin n))ᶜ).IsTotallyUnimodular := by
    intro r f g _ _
    cases r with
    | zero => exact ⟨1,by simp⟩
    | succ r => exact (mem_compl.mp (f 0).property (mem_univ _)).elim
  have hc : ClosedPair A univ univ := ⟨fun _ _ ↦ mem_univ _,fun _ _ ↦ mem_univ _⟩
  have hj : (overQ (A.submatrix id (Subtype.val : ↥(univ : Finset (Fin n)) → Fin n))).rank ≤ h := by
    rw [ha,show overQ ((0 : Mat ℤ p n).submatrix id
      (Subtype.val : ↥(univ : Finset (Fin n)) → Fin n)) = 0 by ext; simp [overQ],rank_zero]
    exact Nat.zero_le _
  have hr : (overQ (Near.restrict A (univ : Finset (Fin p))
      (univ : Finset (Fin n))ᶜ)).rank ≤ k := by
    rw [ha,show overQ (Near.restrict (0 : Mat ℤ p n) (univ : Finset (Fin p))
      (univ : Finset (Fin n))ᶜ) = 0 by ext; simp [Near.restrict,overQ],rank_zero]
    exact Nat.zero_le _
  refine ⟨⟨hc,hj,hr,trivial⟩,⟨hc,hj,hr,ht⟩,hj,hr,(recognition_aux_blockReg A (univ,univ)).mp ?_⟩
  have hb := (recognition_aux_blockTU A (univ,univ)).mpr ht
  exact ⟨_,_,hb.one_fromRows.submatrix finSumFinEquiv.symm id,fun _ ↦ Iff.rfl⟩

private theorem recognition_aux_only {A : Mat ℤ p n} (ha : A = 0)
    {J : Finset (Fin n)} {R : Finset (Fin p)} (hc : ClosedPair A J R) :
    (J,R) = (univ,univ) := by
  subst A
  refine Prod.ext (eq_univ_of_forall fun j ↦ hc.1 j ?_) (eq_univ_of_forall fun i ↦ hc.2 i ?_)
  · rw [show (overQ (0 : Mat ℤ p n)).col j = 0 by ext; simp [overQ]]
    exact Submodule.zero_mem _
  · rw [show (overQ ((0 : Mat ℤ p n).submatrix id
        (Subtype.val : ↥(Jᶜ) → Fin n))).row i = 0 by ext; simp [overQ]]
    exact Submodule.zero_mem _

private theorem recognition_aux_lists (A : Mat ℤ p n) (h k : ℕ) :
    DeletionLists A h k
      (recognition_aux_result TotallyUnimodular false h k ⟨p,n,A⟩) := by
  change DeletionLists A h k (if A = 0 then recognition_aux_zero p n false else
    recognition_aux_main TotallyUnimodular false A h k)
  split
  next ha =>
    obtain ⟨h₁,h₂,_⟩ := recognition_aux_full A ha h k
    refine ⟨[(univ,univ)],[(univ,univ)],rfl,?_,le_rfl,?_,?_⟩
    · change 1 ≤ _
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · intro J R
      rw [List.mem_singleton]
      exact ⟨fun he ↦ by obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact h₁,
        fun hc ↦ recognition_aux_only ha hc.1⟩
    · intro J R
      rw [List.mem_singleton]
      exact ⟨fun he ↦ by obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact h₂,
        fun hc ↦ recognition_aux_only ha hc.1⟩
  next ha =>
    have hdim : p+n ≠ 0 := by
      intro he
      apply ha
      ext i
      have := i.isLt
      omega
    let xs := recognition_aux_trials A h k
    let F := recognition_aux_flags TotallyUnimodular A xs
    refine ⟨xs,recognition_aux_pass xs F,?_,?_,?_,recognition_aux_mem A h k,?_⟩
    · simp only [deletionList,ite_eq_right hdim]
      rfl
    · simp [xs,recognition_aux_trials,List.length_product,choices_length]
    · rw [recognition_aux_pass,List.length_map]
      exact (List.length_filter_le ..).trans (List.length_finRange.le)
    · intro J R
      unfold F xs
      rw [recognition_aux_passMem,recognition_aux_mem,recognition_aux_blockTU]
      exact ⟨fun ⟨⟨hc,hj,hr,_⟩,ht⟩ ↦ ⟨hc,hj,hr,ht⟩,
        fun ⟨hc,hj,hr,ht⟩ ↦ ⟨⟨hc,hj,hr,trivial⟩,ht⟩⟩

private theorem recognition_aux_find (A : Mat ℤ p n) (h k : ℕ)
    (hw : ∃ J R, RegularDeletionWitness A h k J R) :
    ∃ (J : Finset (Fin n)) (R : Finset (Fin p)),
      recognition_aux_result recognition_aux_regular true h k ⟨p,n,A⟩ =
        .pair (.mask J) (.mask R) ∧ RegularDeletionWitness A h k J R := by
  by_cases ha : A = 0
  · refine ⟨univ,univ,?_,(recognition_aux_full A ha h k).2.2⟩
    simp [recognition_aux_result,ha,recognition_aux_zero,recognition_aux_enc]
  let xs := recognition_aux_trials A h k
  let ys := recognition_aux_pass xs (recognition_aux_flags recognition_aux_regular A xs)
  have hy : 0 < ys.length := by
    obtain ⟨a,hm,hr⟩ := recognition_aux_success hw
    have hmem : a ∈ ys := (recognition_aux_passMem _ _ _ _).mpr ⟨hm,hr⟩
    exact List.length_pos_of_mem hmem
  let a := ys.get ⟨0,hy⟩
  have hm : a ∈ ys := ys.get_mem _
  obtain ⟨ht,hr⟩ := (recognition_aux_passMem _ _ _ _).mp hm
  obtain ⟨_,hj,hk,_⟩ := (recognition_aux_mem A h k a.1 a.2).mp ht
  refine ⟨a.1,a.2,?_,hj,hk,(recognition_aux_blockReg A a).mp hr⟩
  simp only [recognition_aux_result,ite_eq_right ha,recognition_aux_main,recognition_aux_emit,ite_true]
  rw [dite_eq_left hy]
  rfl

end

/-- Claim 13.A (Recognition). For fixed h and k, enumerate the pairs obtained by closing
independent columns and then independent restricted rows. Also list those passing the TU
test of Proposition 15.2, step (a). Neither enumeration needs a bound on the minors.
Under the promises of Theorem 13.1 find a pair satisfying (13.1) in strongly polynomial
time. The two masks indicate the deleted columns J and rows R. -/
theorem recognition :
    (∀ h k : ℕ, ∃ (enumerate : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n),
      Runs enumerate d e (p+n) (.pair (.idx n) (.integerMatrix A)) (DeletionLists A h k)) ∧
    (∀ Δ h k : ℕ, 1 ≤ Δ → ∃ (q : ICode) (d e : ℕ), ∀ (p n : ℕ) (A : Mat ℤ p n),
      AllMinors A Δ → (∃ J R, RegularDeletionWitness A h k J R) →
      Runs q d e (p+n) (.pair (.idx n) (.integerMatrix A)) fun out ↦
        ∃ (J : Finset (Fin n)) (R : Finset (Fin p)), out = .pair (.mask J) (.mask R) ∧
          RegularDeletionWitness A h k J R) := by
  constructor
  · intro h k
    have prep : recognition_aux_prepare recognition_aux_tuInput :=
      fun _ hn ha ↦ hn.both ha
    obtain ⟨q,d,e,hq⟩ := recognition_aux_program prep recognition_aux_tuTest h k false
    refine ⟨q,d,e,fun p n A ↦ ?_⟩
    obtain ⟨t,y,he,ho,ht,hb,rfl⟩ := hq ⟨p,n,A⟩
    exact ⟨t,_,he,ho,ht,hb,recognition_aux_lists A h k⟩
  · intro Δ h k _
    have prep : recognition_aux_prepare recognition_aux_scaleInput :=
      fun _ hn ha ↦ recognition_aux_computeScale hn ha
    obtain ⟨q,d,e,hq⟩ := recognition_aux_program prep recognition_aux_regTest h k true
    refine ⟨q,d,e,fun p n A _ hw ↦ ?_⟩
    obtain ⟨t,y,he,ho,ht,hb,rfl⟩ := hq ⟨p,n,A⟩
    exact ⟨t,_,he,ho,ht,hb,recognition_aux_find A h k hw⟩

end GroupOptimization.GroupConstrainedIP
