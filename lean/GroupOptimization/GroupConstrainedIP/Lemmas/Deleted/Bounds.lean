import GroupOptimization.GroupConstrainedIP.Lemmas.Deleted.Data
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Deleted
open Polyhedra Matrix IP IP.Near GroupSFM GroupSFM.Machine Circuits
open scoped Classical

variable {d p n ω : ℕ}

theorem exchange (A B : Mat ℤ d d) (i : Fin d) :
    A.det * B.det = ∑ j, (B.updateRow j (A i)).det * (A.updateRow i (B j)).det := by
  have eq (C D : Mat ℤ d d) (a b : Fin d) :
      (C * D.adjugate) a b = (D.updateRow b (C a)).det := by
    have h : (D.updateRow b (C a))ᵀ = Dᵀ.updateCol b (C a) := by
      ext i j
      simp [updateRow_apply,updateCol_apply]
    rw [← det_transpose,h,← cramer_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
    simp [Matrix.mul_apply,mulVec,dotProduct,mul_comm]
  have h : (A * B.adjugate) * (B * A.adjugate) = B.det • A.det • (1 : Mat ℤ d d) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc A B.adjugate B,adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,mul_adjugate]
  have t := congrArg (fun M : Mat ℤ d d ↦ M i i) h
  simp only [Matrix.mul_apply (M := A * _) (N := B * _),eq,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,mul_one] at t
  rw [mul_comm]
  exact t.symm

def UnitRow (r : Fin d → ℤ) := ∃ i, r = Pi.single i 1

theorem complete (A : Mat ℤ d d) (ha : A.det ≠ 0) (s : Finset (Fin d)) :
    ∃ B : Mat ℤ d d, B.det ≠ 0 ∧ (∀ i ∈ s, UnitRow (B i)) ∧ ∀ i ∉ s, B i = A i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,ha,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hb,hu,he⟩ := ih
    obtain ⟨j,hj⟩ : ∃ j, B.adjugate j i ≠ 0 := by
      by_contra! h
      exact hb (by rw [det_eq_sum_mul_adjugate_row _ i]; simp [h])
    rw [adjugate_apply] at hj
    refine ⟨_,hj,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨j,updateRow_self⟩
      rw [updateRow_ne (show k ≠ i from fun e ↦ hi (e ▸ hk))]
      exact hu k hk
    intro k hk
    simp at hk
    rw [updateRow_ne hk.1]
    exact he k hk.2

/-- Complete the unmarked rows by unit vectors. Exchanging one of the marked rows
against this completion leaves only the marked positions in the determinant sum. -/
theorem manyRows (P Q : (Fin d → ℤ) → Prop) (hu : ∀ r, UnitRow r → P r)
    (h0 : ∀ B : Mat ℤ d d, (∀ i, P (B i)) → B.det.natAbs ≤ 1)
    (h1 : ∀ B : Mat ℤ d d, ∀ j, Q (B j) → (∀ i, i ≠ j → P (B i)) → B.det.natAbs ≤ ω)
    (s : Finset (Fin d)) (A : Mat ℤ d d) (hs : ∀ i ∈ s, Q (A i)) (ho : ∀ i ∉ s, P (A i)) :
    A.det.natAbs ≤ s.card.factorial * ω^s.card := by
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using h0 A (fun i ↦ ho i (by simp))
  | @insert i s hi ih =>
    by_cases he : A.det = 0
    · simp [he]
    let S := insert i s
    obtain ⟨B,hb,hb1,hb2⟩ := complete A he S
    have good (j) : P (B j) := by
      by_cases hj : j ∈ S
      · exact hu _ (hb1 j hj)
      rw [hb2 j hj]
      exact ho j hj
    let t := fun j ↦ (B.updateRow j (A i)).det * (A.updateRow i (B j)).det
    have val : A.det * B.det = ∑ j ∈ S, t j := by
      rw [exchange]
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hn : j ≠ i := fun e ↦ hj (e ▸ Finset.mem_insert_self ..)
      simp [t,hb2 j hj,det_updateRow_eq_zero hn]
    have bound (j) : (t j).natAbs ≤ ω * (s.card.factorial * ω^s.card) := by
      unfold t
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul
      · apply h1 _ j
        · rw [updateRow_self]
          exact hs i (Finset.mem_insert_self ..)
        intro a hn
        rw [updateRow_ne hn]
        exact good a
      · apply ih
        · intro a ha
          rw [updateRow_ne (show a ≠ i from fun e ↦ hi (e ▸ ha))]
          exact hs a (Finset.mem_insert_of_mem ha)
        intro a ha
        by_cases h : a = i
        · subst a; rw [updateRow_self]; exact good _
        rw [updateRow_ne h]
        exact ho a (by simp [ha,h])
    have le : A.det.natAbs ≤ (A.det * B.det).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hb)
    rw [val] at le
    have up : (∑ j ∈ S, t j).natAbs ≤ ∑ j ∈ S, (t j).natAbs := by
      apply Int.ofNat_le.mp
      simpa [Int.natCast_natAbs] using (Finset.abs_sum_le_sum_abs t S)
    refine (le.trans up).trans ((Finset.sum_le_sum (fun j _ ↦ bound j)).trans ?_)
    simp only [Finset.sum_const,smul_eq_mul,S,Finset.card_insert_of_notMem hi,Nat.factorial_succ,pow_succ]
    exact le_of_eq (by ring)
namespace Extra
variable {ι κ α : Type} {A : Matrix ι κ ℤ} {Δ : ℕ}
theorem pos (h : AllMinors A Δ) : 1 ≤ Δ := by
  have hl := h 0 Fin.elim0 Fin.elim0
  rwa [det_fin_zero, Int.natAbs_one] at hl

/-- Permitting any number of repeated original and unit rows covers both
coordinate padding and a later reordering or restriction of the rows. -/
theorem unit_rows [DecidableEq κ] (h : AllMinors A Δ) {B : Matrix α κ ℤ}
    (hb : ∀ i, (∃ j, B i = A j) ∨ ∃ j, B i = Pi.single j 1) : AllMinors B Δ := by
  intro r
  induction r with
  | zero => exact fun _ _ ↦ by rw [det_fin_zero, Int.natAbs_one]; exact pos h
  | succ r ih =>
    intro I J
    by_cases ho : ∀ i, ∃ j, B (I i) = A j
    · choose f hf using ho
      have he : B.submatrix I J = A.submatrix f J := by
        ext i j
        exact congrFun (hf i) _
      rw [he]
      exact h _ _ _
    obtain ⟨i, hi⟩ := not_forall.mp ho
    obtain ⟨k, hk⟩ := (hb (I i)).resolve_left hi
    by_cases hj : Function.Injective J
    · rw [det_succ_row _ i]
      by_cases hm : k ∈ Set.range J
      · obtain ⟨u, rfl⟩ := hm
        rw [Fintype.sum_eq_single u]
        · rw [submatrix_apply, hk, Pi.single_eq_same, mul_one, Int.natAbs_mul, Int.natAbs_pow,
            Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, submatrix_submatrix]
          exact ih _ _
        intro v hv
        rw [submatrix_apply, hk, Pi.single_eq_of_ne (hj.ne hv), mul_zero, zero_mul]
      rw [Finset.sum_eq_zero, Int.natAbs_zero]
      · exact Nat.zero_le _
      intro v _
      have hv : J v ≠ k := fun he ↦ hm ⟨v, he⟩
      rw [submatrix_apply, hk, Pi.single_eq_of_ne hv, mul_zero, zero_mul]
    obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hj
    rw [det_zero_of_column_eq hn (fun k ↦ by simp [he]), Int.natAbs_zero]
    exact Nat.zero_le _

/-- Each row can be drawn from the original rows or set to zero. -/
theorem with_zero_rows (h : AllMinors A Δ) {B : Matrix α κ ℤ}
    (hb : ∀ i, (∃ j, B i = A j) ∨ B i = 0) : AllMinors B Δ := by
  intro r I J
  by_cases ho : ∀ i, ∃ j, B (I i) = A j
  · choose f hf using ho
    have he : B.submatrix I J = A.submatrix f J := by
      ext i j
      exact congrFun (hf i) _
    rw [he]
    exact h _ _ _
  obtain ⟨i, hi⟩ := not_forall.mp ho
  rw [det_eq_zero_of_row_eq_zero i, Int.natAbs_zero]
  · exact Nat.zero_le _
  intro j
  rw [submatrix_apply, (hb _).resolve_left hi, Pi.zero_apply]

theorem transpose (h : AllMinors A Δ) : AllMinors Aᵀ Δ := by
  intro r I J
  rw [← transpose_submatrix, det_transpose]
  exact h _ _ _

end Extra

namespace Extra

variable {I J K : Type} {A : Matrix I J ℤ} {ω : ℕ}

theorem tu_all {M : Matrix I J ℤ} (h : TotallyUnimodular M) : AllMinors M 1 := by
  intro i f g
  have e := (Matrix.isTotallyUnimodular_iff_fintype M).mp h _ f g
  rcases e with ⟨s,he⟩
  rw [← he]
  cases s <;> decide

theorem sub (h : AllMinors A ω) {L : Type} (f : K → I) (g : L → J) :
    AllMinors (A.submatrix f g) ω :=
  fun _ _ _ ↦ h _ _ _

theorem signed (h : AllMinors A ω) (s : I → ℤ)
    (hs : ∀ i, (s i).natAbs = 1) : AllMinors (Matrix.of fun i j ↦ s i * A i j) ω := by
  intro r f g
  change (Matrix.of fun i j ↦ s (f i) * (A.submatrix f g) i j).det.natAbs ≤ _
  rw [Matrix.det_mul_column,Int.natAbs_mul]
  have e : (∏ i, s (f i)).natAbs = 1 := by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | @insert i t ht ih => rw [Finset.prod_insert ht,Int.natAbs_mul,hs,ih,one_mul]
  rw [e,one_mul]
  exact h _ _ _

theorem units_sub (h : AllMinors A ω) {g : Fin d → J} {B : Mat ℤ d d}
    (hb : ∀ i, (∃ t, B i = A t ∘ g) ∨ UnitRow (B i)) : B.det.natAbs ≤ ω := by
  have := unit_rows (sub h id g) (B := B) hb
  simpa using this _ id id

theorem rows {r : ℕ} {E : Matrix (Fin r) J ℤ}
    (h : AllMinors A 1) (he : ∀ i, AllMinors (A.fromRows
      (Matrix.of fun _ : Fin 1 ↦ E i)) ω) (hω : 0 < ω) :
    AllMinors (A.fromRows E) (r.factorial * ω^r) := by
  intro d f g
  by_cases hfi : Function.Injective f
  · let s := Finset.univ.filter fun i ↦ (f i).isRight
    have size : s.card ≤ r := by
      have hsub : s.image f ⊆ Finset.univ.image (Sum.inr : Fin r → I ⊕ Fin r) := by
        intro t ht
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        have hi' := (Finset.mem_filter.mp hi).2
        cases h : f i with
        | inl l => simp [h] at hi'
        | inr l => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [← Finset.card_image_of_injective _ hfi]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    let P := fun v ↦ (∃ t, v = A t ∘ g) ∨ UnitRow v
    let Q := fun v ↦ ∃ t, v = E t ∘ g
    have hp (B : Mat ℤ d d) (hb : ∀ i, P (B i)) : B.det.natAbs ≤ 1 :=
      units_sub h hb
    have hq (B : Mat ℤ d d) (j : Fin d) (hj : Q (B j)) (hb : ∀ i, i ≠ j → P (B i)) :
        B.det.natAbs ≤ ω := by
      obtain ⟨t,ht⟩ := hj
      apply units_sub (he t) (g := g)
      intro i
      by_cases hi : i = j
      · subst i
        exact Or.inl ⟨.inr 0,ht⟩
      rcases hb _ hi with ⟨a,ha⟩|hu
      · exact Or.inl ⟨.inl a,ha⟩
      exact Or.inr hu
    refine (manyRows P Q (fun _ t ↦ Or.inr t) hp hq s _
      ?_ ?_).trans (Nat.mul_le_mul (Nat.factorial_le size) (Nat.pow_le_pow_right hω size))
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      cases e : f i with
      | inl a => simp [e] at hi'
      | inr a => exact ⟨a,funext fun j ↦ by rw [submatrix_apply,e]; rfl⟩
    intro i hi
    cases e : f i with
    | inl a => exact Or.inl ⟨a,funext fun j ↦ by rw [submatrix_apply,e]; rfl⟩
    | inr a => simp [s,e] at hi
  obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp hfi
  rw [det_zero_of_row_eq (M := (A.fromRows E).submatrix f g) hn (funext fun t ↦ by simp [hij])]
  simp
end Extra

variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)} {h k : ℕ}

theorem core (hc : CorrectPair A h k ω J R) :
    AllMinors (lowerBlock A J R) 1 := by
  apply Extra.with_zero_rows (Extra.tu_all hc.1.2.2)
  intro i
  by_cases hi : i ∈ R
  · right; ext j; simp [lowerBlock,hi]
  left
  exact ⟨⟨i,Finset.mem_compl.mpr hi⟩,funext fun j ↦ by simp [lowerBlock,hi,IP.Near.restrict]⟩

theorem additional (hc : CorrectPair A h k ω J R) (i : R) :
    AllMinors ((lowerBlock A J R).fromRows
      (Matrix.of fun (_ : Fin 1) (j : ↥(Jᶜ)) ↦ A i j)) ω := by
  apply Extra.with_zero_rows (hc.2 i i.property)
  rintro (l|l)
  · by_cases hl : l ∈ R
    · right; change lowerBlock A J R l = 0;ext j; simp [lowerBlock,hl]
    left
    refine ⟨⟨l,Finset.mem_insert_of_mem (Finset.mem_compl.mpr hl)⟩,?_⟩
    change lowerBlock A J R l = _
    ext j
    simp [lowerBlock,hl,IP.Near.restrict]
  exact Or.inl ⟨⟨i,Finset.mem_insert_self ..⟩,rfl⟩

/-- Negating the lower block rows preserves minor magnitudes. The identity
columns on the right are coordinate columns, including after prefix restriction. -/
theorem trialMinors (hc : CorrectPair A h k ω J R) (ho : 0 < ω)
    {r} (basis : Fin r → R) (i) (hi : i ≤ r) :
    AllMinors (H A J R basis i hi) (i.factorial * ω^i) := by
  let E := (E' A J R basis).submatrix (fun j : Fin i ↦ j.castLE hi) id
  have b := Extra.rows (E := E) (core hc) (fun t ↦ additional hc (basis (t.castLE hi))) ho
  let s : Fin p ⊕ Fin i → ℤ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)
  have bs := Extra.signed b s (by rintro (j|j) <;> rfl)
  apply Extra.transpose
  apply Extra.unit_rows (Extra.transpose bs)
  rintro (a|a)
  · left; refine ⟨a,?_⟩
    ext (j|j)
    · change - lowerBlock A J R j a = -1 * lowerBlock A J R j a
      ring
    change E j a = 1 * E j a
    ring
  right; refine ⟨.inl a,?_⟩
  ext (j|j)
  · change (1 : Mat ℤ p p) j a = _
    simp [Matrix.one_apply,Pi.single_apply]
  · change (0 : ℤ) = _
    simp

theorem minorHeight {I L : Type} [Fintype I] [Fintype L]
    {B : Matrix I L ℤ} (h : AllMinors B ω) : μ (columns B) ≤ ω := by
  let y := (realMat B).col
  obtain ⟨b,hb,hs,hl⟩ := exists_linearIndependent ℝ (Set.range y)
  let : Fintype b := (Set.finite_range y |>.subset hb).fintype
  let e := (Fintype.equivFin b).symm
  choose f hf using fun v : b ↦ hb v.property
  let C := B.submatrix id (f ∘ e)
  have eq : (realMat C).col = (Subtype.val : b → _) ∘ e := by
    ext i a
    exact congrFun (hf (e i)) a
  have cf : MinorBounds.Full C := by
    unfold MinorBounds.Full
    rw [eq]
    exact hl.comp e e.injective
  have cs : columns C = columns B := by
    unfold columns
    rw [range_mulVecLin,range_mulVecLin,eq,e.surjective.range_comp,Subtype.range_coe]
    exact hs
  rw [← cs,cf.mu_eq]
  apply (Nat.div_le_self ..).trans
  apply Finset.sup_le
  intro g _
  exact h _ g (f ∘ e)

theorem basisSize (hc : CorrectPair A h k ω J R)
    {r : ℕ} {basis : Fin r → R} (hb : ErrorBasis A J R basis) : r ≤ k := by
  have hr := hc.1.2.1
  let X := overQ (IP.Near.restrict A R Jᶜ)
  have hs : (overQ (E' A J R basis)).rank ≤ X.rank := X.rank_submatrix_le basis id
  rw [rank_eq_finrank_span_row,finrank_span_eq_card hb.1,Fintype.card_fin] at hs
  exact hs.trans hr

theorem trials_bound (hc : CorrectPair A h k ω J R) (ho : 0 < ω)
    {r : ℕ} {basis : Fin r → R} (hb : ErrorBasis A J R basis) :
    TrialBounds A J R basis (k.factorial * ω^k) := by
  intro i hi
  have bound := hi.trans (basisSize hc hb)
  exact (minorHeight (Extra.transpose (trialMinors hc ho basis i hi))).trans
    (Nat.mul_le_mul (Nat.factorial_le bound) (Nat.pow_le_pow_right ho bound))

end GroupOptimization.GroupConstrainedIP.Deleted
