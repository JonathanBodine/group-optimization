import GroupOptimization.RAM.Determinism
import GroupOptimization.GroupConstrainedIP.Programs.RowPrograms
import GroupOptimization.GroupConstrainedIP.Lemmas.RegularityWithUnitRows
import GroupOptimization.GroupConstrainedIP.AdjoiningColumn

/-!
# Proposition 15.2. Unknown deleted columns

First bound the minors after removing a possible exceptional column. In the bounded
case, apply Corollary E.4 to the graph of the matrix and minimize over the retained
pairs of Claim 13.A. Claim 15.B supplies both the deleted assignments and the
attainable error vectors used to run the trials of Claim 15.C.

For the exceptional column, use the uniform solver substitution
of the second part of Theorem 15.1. Each request recovers coordinate bounds from the
signed unit rows before invoking the bounded solver.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Proposition 15.2. Delete columns J of rank at most h. At most one of them may have an entry
larger than Φ in absolute value. In the remaining columns, the deleted rows R
have rank at most k. The other rows form a TU matrix, and adding back any one
row of R gives absolute determinants at most ω at every order. -/
def DeletedColumnPromise (A : Matrix (Fin p) (Fin n) ℤ) (h k ω Φ : ℕ) : Prop :=
  ∃ (J : Finset (Fin n)) (R : Finset (Fin p)),
    CorrectPair A h k ω J R ∧
    Set.Subsingleton {j | j ∈ J ∧ ∃ i, Φ < (A i j).natAbs}

open Polyhedra Deleted Circuits FiniteBox Certificates
open scoped Classical

section

variable {h k ω P : ℕ} {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)}

private theorem deletedColumns_aux_count {I L : Type} [Fintype I] [Fintype L]
    {M : Matrix I L ℤ} {d : ℕ} {D : Mat ℤ d d} (hd : D.det ≠ 0)
    (s : Finset (Fin d)) (f : s → I) (g : Fin d → L)
    (he : ∀ i : s, ∀ j, D i j = M (f i) (g j)) :
    s.card ≤ (overQ M).rank := by
  have hu : IsUnit (overQ D).det := by
    change IsUnit (D.map (fun a ↦ (a : ℚ))).det
    rw [← Int.cast_det]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  have hl := Matrix.linearIndependent_row_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hu)
  have e : ((overQ M).submatrix f g).row =
      (overQ D).row ∘ (Subtype.val : s → Fin d) := by
    ext i j
    exact congrArg (Int.castRingHom ℚ) (he i j).symm
  have hli : LinearIndependent ℚ ((overQ M).submatrix f g).row := by
    rw [e]
    exact hl.comp _ Subtype.val_injective
  have hr := (overQ M).rank_submatrix_le f g
  rwa [rank_eq_finrank_span_row,finrank_span_eq_card hli,Fintype.card_coe] at hr

private theorem deletedColumns_aux_entry (hc : CorrectPair A h k ω J R) (ho : 1 ≤ ω)
    (i : Fin p) (j : Fin n) (hj : j ∉ J) : (A i j).natAbs ≤ ω := by
  let col : Fin 1 → ↥(Jᶜ) := fun _ ↦ ⟨j,Finset.mem_compl.mpr hj⟩
  by_cases hi : i ∈ R
  · have t := hc.2 i hi 1 (fun _ ↦ ⟨i,Finset.mem_insert_self ..⟩) col
    rw [Matrix.det_fin_one] at t
    exact t
  have t := Extra.tu_all hc.1.2.2 1 (fun _ ↦ ⟨i,Finset.mem_compl.mpr hi⟩) col
  rw [Matrix.det_fin_one] at t
  exact t.trans ho

/-- A nonsingular minor uses at most k of the deleted rows. Complete the other
rows by unit vectors and apply the bordered determinant bound on those k rows. -/
private theorem deletedColumns_aux_retained (hc : CorrectPair A h k ω J R) (ho : 1 ≤ ω) :
    AllMinors (A.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n)) (K k ω) := by
  intro d f g
  let D := A.submatrix f (Subtype.val ∘ g)
  change D.det.natAbs ≤ _
  by_cases hd : D.det = 0
  · simp [hd]
  let s := Finset.univ.filter fun i ↦ f i ∈ R
  let r : s → R := fun i ↦ ⟨f i,(Finset.mem_filter.mp i.property).2⟩
  have hs := (deletedColumns_aux_count (M := Near.restrict A R Jᶜ) hd s r g
    (fun _ _ ↦ rfl)).trans hc.1.2.1
  let e := s.equivFin.symm
  have hx := Extra.rows (r := s.card) (E := E' A J R (r ∘ e)) (Deleted.core hc)
    (fun i ↦ additional hc (r (e i))) ho
  have t := Extra.sub hx (K := Fin d)
    (fun i ↦ if hi : i ∈ s then Sum.inr (e.symm ⟨i,hi⟩) else Sum.inl (f i)) g
  have he : D = ((lowerBlock A J R).fromRows (E' A J R (r ∘ e))).submatrix
      (fun i ↦ if hi : i ∈ s then Sum.inr (e.symm ⟨i,hi⟩) else Sum.inl (f i)) g := by
    ext i j
    by_cases hi : i ∈ s
    · simp [hi,D,E',r]
    have hfi : f i ∉ R := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [D,hi,lowerBlock,hfi]
  rw [← he] at t
  have u := t _ id id
  rw [submatrix_id_id] at u
  exact u.trans (Nat.mul_le_mul (Nat.factorial_le hs) (Nat.pow_le_pow_right ho hs))

private theorem deletedColumns_aux_expand {d : ℕ} (hc : CorrectPair A h k ω J R)
    (ho : 1 ≤ ω) (f : Fin d → Fin p) (g : Fin d → Fin n)
    (hp : ∀ i j, g j ∈ J → (A (f i) (g j)).natAbs ≤ P)
    (a : ℕ) (ha : (Finset.univ.filter fun j ↦ g j ∈ J).card ≤ a) :
    (A.submatrix f g).det.natAbs ≤ K k ω * (1+p*P)^a := by
  have hm := deletedColumns_aux_retained hc ho
  induction d generalizing a with
  | zero =>
    rw [det_fin_zero,Int.natAbs_one]
    exact Nat.one_le_iff_ne_zero.mpr (mul_pos (Extra.pos hm) (pow_pos (by omega) a)).ne'
  | succ d ih =>
    by_cases hz : (A.submatrix f g).det = 0
    · simp [hz]
    have hi : Function.Injective f := MinorBounds.injective_of_det (A := A.submatrix id g) hz
    have hd : d+1 ≤ p := by simpa using Fintype.card_le_of_injective f hi
    by_cases hx : ∃ u, g u ∈ J
    · obtain ⟨u,hu⟩ := hx
      let S := Finset.univ.filter fun j ↦ g j ∈ J
      have hu' : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      have hh : 0 < a := (Finset.card_pos.mpr ⟨u,hu'⟩).trans_le ha
      have he : (Finset.univ.filter fun j ↦ g (u.succAbove j) ∈ J).card ≤
          (S.erase u).card := by
        refine Finset.card_le_card_of_injOn u.succAbove ?_ Fin.succAbove_right_injective.injOn
        intro i h
        exact Finset.mem_erase.mpr ⟨u.succAbove_ne i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩⟩
      rw [Finset.card_erase_of_mem hu'] at he
      rw [det_succ_column _ u]
      apply (Int.natAbs_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : Fin (d+1), P * (K k ω * (1+p*P)^(a-1)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,
            one_pow,one_mul,submatrix_apply,submatrix_submatrix]
          exact Nat.mul_le_mul (hp _ _ hu) (ih _ _ (fun i j ↦ hp _ _) _
            (he.trans (Nat.sub_le_sub_right ha _)))
        _ = (d+1)*P * (K k ω * (1+p*P)^(a-1)) := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc]
        _ ≤ (1+p*P) * (K k ω * (1+p*P)^(a-1)) :=
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hd).trans (Nat.le_add_left _ _))
        _ = K k ω * (1+p*P)^a := by
          rw [← mul_assoc,mul_comm _ (K k ω),mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
    push Not at hx
    let col : Fin (d+1) → ↥(Jᶜ) := fun j ↦ ⟨g j,Finset.mem_compl.mpr (hx j)⟩
    exact (hm _ f col).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))

private theorem deletedColumns_aux_minors (hc : CorrectPair A h k ω J R)
    (ho : 1 ≤ ω) (hp : ∀ i j, (A i j).natAbs ≤ P) : AllMinors A (D' p h k ω P) := by
  intro d f g
  by_cases hz : (A.submatrix f g).det = 0
  · simp [hz]
  apply deletedColumns_aux_expand hc ho f g (fun i j _ ↦ hp _ _)
  let s := Finset.univ.filter fun j ↦ g j ∈ J
  let c : s → J := fun j ↦ ⟨g j,(Finset.mem_filter.mp j.property).2⟩
  have ht : (A.submatrix f g)ᵀ.det ≠ 0 := by rwa [det_transpose]
  exact (deletedColumns_aux_count (M := (A.submatrix id (Subtype.val : J → Fin n))ᵀ)
    ht s c f (fun _ _ ↦ rfl)).trans
    ((rank_transpose (overQ (A.submatrix id (Subtype.val : J → Fin n)))).trans_le hc.1.1)

/-- Leave a zero column in the original position after taking out the exceptional
variable. Its two coordinate bounds can then be set to zero. -/
private def deletedColumns_aux_omit (A : Mat ℤ p n) (j : Fin n) : Mat ℤ p n :=
  Matrix.of fun i b ↦ if b = j then 0 else A i b

private theorem deletedColumns_aux_omit_correct (hc : CorrectPair A h k ω J R)
    (j : Fin n) (hj : j ∈ J) : CorrectPair (deletedColumns_aux_omit A j) h k ω J R := by
  let M := A.submatrix id (Subtype.val : J → Fin n)
  let N := (deletedColumns_aux_omit A j).submatrix id (Subtype.val : J → Fin n)
  have hr : (overQ N).rank ≤ (overQ M).rank := by
    rw [rank_eq_finrank_span_cols,rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    by_cases he : b.val = j
    · have hz : (overQ N).col b = 0 := by
        ext i
        simp [N,overQ,Matrix.col,deletedColumns_aux_omit,he]
      rw [hz]
      exact Submodule.zero_mem _
    apply Submodule.subset_span
    exact ⟨b,by ext i; simp [N,M,overQ,Matrix.col,deletedColumns_aux_omit,he]⟩
  have eq (S : Finset (Fin p)) :
      Near.restrict (deletedColumns_aux_omit A j) S Jᶜ = Near.restrict A S Jᶜ := by
    ext i b
    have he : b.val ≠ j := fun e ↦ Finset.mem_compl.mp b.property (e.symm ▸ hj)
    simp [Near.restrict,deletedColumns_aux_omit,he]
  refine ⟨⟨hr.trans hc.1.1,by rw [eq];exact hc.1.2.1,by rw [eq];exact hc.1.2.2⟩,?_⟩
  intro i hi
  rw [eq]
  exact hc.2 i hi

private theorem deletedColumns_aux_large (ha : DeletedColumnPromise A h k ω P)
    (ho : 1 ≤ ω) (hb : ω ≤ P) (j : Fin n) (hj : ∃ i, P < (A i j).natAbs) :
    (∀ i b, (deletedColumns_aux_omit A j i b).natAbs ≤ P) ∧
    (∃ S T, CorrectPair (deletedColumns_aux_omit A j) h k ω S T) ∧
    AllMinors (deletedColumns_aux_omit A j) (D' p h k ω P) := by
  obtain ⟨S,T,hc,hu⟩ := ha
  have inside (a) (he : ∃ i, P < (A i a).natAbs) : a ∈ S := by
    obtain ⟨i,hi⟩ := he
    exact by_contra fun h ↦ hi.not_ge ((deletedColumns_aux_entry hc ho i a h).trans hb)
  have hs := deletedColumns_aux_omit_correct hc j (inside j hj)
  have bound (i b) : (deletedColumns_aux_omit A j i b).natAbs ≤ P := by
    by_cases he : b = j
    · simp [deletedColumns_aux_omit,he]
    simp only [deletedColumns_aux_omit,of_apply,ite_eq_right he]
    exact le_of_not_gt fun h ↦ he (hu ⟨inside b ⟨i,h⟩,i,h⟩ ⟨inside j hj,hj⟩)
  exact ⟨bound,⟨S,T,hs⟩,deletedColumns_aux_minors hs ho bound⟩

end


section

variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)}
  {B : Deleted.Box p n} {h k ω P D : ℕ}

/-! ### Splitting off the deleted coordinates -/

private def deletedColumns_aux_join (J : Finset (Fin n)) (z : J → ℤ) (x : ↥(Jᶜ) → ℤ) :
    Vec ℤ n := fun j ↦ if hj : j ∈ J then z ⟨j,hj⟩ else x ⟨j,Finset.mem_compl.mpr hj⟩

private theorem deletedColumns_aux_sum {G : Type} [AddCommMonoid G] (J : Finset (Fin n))
    (v : Vec G n) :
    ∑ j, v j = (∑ j : J, v j.val) + ∑ j : ↥(Jᶜ), v j.val := by
  rw [← Finset.sum_subtype J (fun _ ↦ Iff.rfl) v,
    ← Finset.sum_subtype Jᶜ (fun _ ↦ Iff.rfl) v,Finset.sum_add_sum_compl]

private theorem deletedColumns_aux_cost_split {G : Type} [AddCommGroup G]
    (v : Vec G n) (z : J → ℤ) (x : ↥(Jᶜ) → ℤ) :
    evaluate v (deletedColumns_aux_join J z x) =
      (∑ i : J, z i • v i) + (∑ i : ↥(Jᶜ), x i • v i) := by
  rw [evaluate,deletedColumns_aux_sum J]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [deletedColumns_aux_join,i.property]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [deletedColumns_aux_join,Finset.mem_compl.mp i.property]

private theorem deletedColumns_aux_read (A : Mat ℤ p n) (z : J → ℤ) (x : ↥(Jᶜ) → ℤ) :
    A *ᵥ deletedColumns_aux_join J z x =
    (A.submatrix id (Subtype.val : J → Fin n)) *ᵥ z +
    (A.submatrix id (Subtype.val : ↥(Jᶜ) → Fin n)) *ᵥ x := by
  ext i
  simp only [Pi.add_apply,mulVec,dotProduct,submatrix_apply,id_eq]
  rw [deletedColumns_aux_sum J]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [deletedColumns_aux_join,j.property]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [deletedColumns_aux_join,Finset.mem_compl.mp j.property]

private theorem deletedColumns_aux_shift (A : Mat ℤ p n) (B : Deleted.Box p n)
    (z : J → ℤ) (x : ↥(Jᶜ) → ℤ) :
    RowProgram.allowed A B (deletedColumns_aux_join J z x) ↔
      (∀ i : J, B.l i ≤ z i ∧ z i ≤ B.u i) ∧ Shifted A J B z x := by
  rw [RowProgram.allowed,deletedColumns_aux_read,deletedColumns_aux_cost_split]
  have hbox : (∀ i, B.l i ≤ deletedColumns_aux_join J z x i ∧
      deletedColumns_aux_join J z x i ≤ B.u i) ↔
      (∀ i : J, B.l i ≤ z i ∧ z i ≤ B.u i) ∧ (∀ i : ↥(Jᶜ), B.l i ≤ x i ∧ x i ≤ B.u i) := by
    constructor
    · intro ht
      exact ⟨fun i ↦ by simpa [deletedColumns_aux_join,i.property] using ht i,
        fun i ↦ by simpa [deletedColumns_aux_join,Finset.mem_compl.mp i.property] using ht i⟩
    rintro ⟨ht,hu⟩ i
    by_cases hi : i ∈ J
    · simpa [deletedColumns_aux_join,hi] using ht ⟨i,hi⟩
    simpa [deletedColumns_aux_join,hi] using hu ⟨i,Finset.mem_compl.mpr hi⟩
  rw [hbox]
  simp only [Shifted,sub_le_iff_le_add',le_sub_iff_add_le',eq_sub_iff_add_eq',and_assoc]

private def deletedColumns_aux_code (J : Finset (Fin n)) := (J.orderIsoOfFin rfl).toEquiv

private def deletedColumns_aux_block (A : Mat ℤ p n) (J : Finset (Fin n)) :=
  A.submatrix id (J.orderEmbOfFin rfl)

private abbrev deletedColumns_aux_labels (B : Deleted.Box p n) (J : Finset (Fin n)) :
    Labelling.{0} J.card :=
  ⟨B.L.m,B.L.G,B.L.add,B.L.e,B.L.γ ∘ J.orderEmbOfFin rfl,B.L.r⟩

private def deletedColumns_aux_coeff (B : Deleted.Box p n) (J : Finset (Fin n)) : Fractions J.card :=
  ⟨B.c.num ∘ J.orderEmbOfFin rfl,B.c.den ∘ J.orderEmbOfFin rfl,fun _ ↦ B.c.pos _⟩

private def deletedColumns_aux_values (A : Mat ℤ p n) (J : Finset (Fin n)) (B : Deleted.Box p n)
    (out : Value) :=
  ContributionList (deletedColumns_aux_labels B J) (deletedColumns_aux_block A J)
    (deletedColumns_aux_coeff B J).val (B.l ∘ J.orderEmbOfFin rfl)
    (B.u ∘ J.orderEmbOfFin rfl) out

private def deletedColumns_aux_sig (A : Mat ℤ p n) (J : Finset (Fin n)) (B : Deleted.Box p n)
    (z : J → ℤ) :=
  (A.submatrix id (Subtype.val : J → Fin n) *ᵥ z,∑ i, z i • B.L.γ i)

private theorem deletedColumns_aux_reindex (A : Mat ℤ p n) (B : Deleted.Box p n)
    (J : Finset (Fin n)) (z : J → ℤ) :
    let w := z ∘ deletedColumns_aux_code J
    let a := J.orderEmbOfFin rfl
    ((B.l ∘ a ≤ w ∧ w ≤ B.u ∘ a) ↔ (∀ i : J, B.l i ≤ z i ∧ z i ≤ B.u i)) ∧
      ((deletedColumns_aux_block A J *ᵥ w, evaluate (deletedColumns_aux_labels B J).γ w) =
        deletedColumns_aux_sig A J B z) ∧
      evaluate (deletedColumns_aux_coeff B J).val w = ∑ i, z i • B.c.val i := by
  intro w a
  constructor
  · exact ⟨fun t ↦ (deletedColumns_aux_code J).surjective.forall.mpr
      (fun i ↦ ⟨t.1 i,t.2 i⟩),fun t ↦ ⟨fun i ↦ (t _).1,fun i ↦ (t _).2⟩⟩
  refine ⟨Prod.ext ?_ ?_,?_⟩
  · ext i
    exact Fintype.sum_equiv (deletedColumns_aux_code J) _ _ (fun _ ↦ rfl)
  · exact Fintype.sum_equiv (deletedColumns_aux_code J) _ _ (fun _ ↦ rfl)
  exact Fintype.sum_equiv (deletedColumns_aux_code J) _ _ (fun _ ↦ rfl)

private def deletedColumns_aux_cover (A : Mat ℤ p n) (J : Finset (Fin n)) (B : Deleted.Box p n)
    (xs : List (J → ℤ)) :=
  (∀ z ∈ xs, Listed A J B z) ∧
  ∀ y : J → ℤ, (∀ i : J, B.l i ≤ y i ∧ y i ≤ B.u i) →
    ∃ z ∈ xs, deletedColumns_aux_sig A J B z = deletedColumns_aux_sig A J B y ∧
      (∑ i, z i • B.c.val i) ≤ ∑ i, y i • B.c.val i

private def deletedColumns_aux_record (A : Mat ℤ p n) (J : Finset (Fin n)) (B : Deleted.Box p n)
    (z : J → ℤ) : Value :=
  let s := deletedColumns_aux_sig A J B z
  .pair (.integerVector (z ∘ deletedColumns_aux_code J))
    (.pair (.integerVector s.1) (.groupIndex B.L.e s.2))

private theorem deletedColumns_aux_table {out : Value} (hc : deletedColumns_aux_values A J B out) :
    ∃ xs : List (J → ℤ), deletedColumns_aux_cover A J B xs ∧
      out = .list (deletedColumns_aux_record A J B) xs := by
  obtain ⟨ts,eq,hn,ok,full⟩ := hc
  let z := fun v : Contribution B.L.G p J.card ↦ v.witness ∘ (deletedColumns_aux_code J).symm
  have read (v) (hv : v ∈ ts) :
      (∀ i : J, B.l i ≤ z v i ∧ z v i ≤ B.u i) ∧
      (v.rows, v.label) = deletedColumns_aux_sig A J B (z v) ∧
      evaluate (deletedColumns_aux_coeff B J).val v.witness = ∑ i, z v i • B.c.val i := by
    have hs := deletedColumns_aux_reindex A B J (z v)
    have e : z v ∘ deletedColumns_aux_code J = v.witness := by ext;simp [z]
    dsimp only at hs
    rw [e] at hs
    obtain ⟨hl,hu,hr,hg⟩ := ok v hv
    exact ⟨hs.1.mp ⟨hl,hu⟩, (Prod.ext hr hg).trans hs.2.1,hs.2.2⟩
  have improve (y : J → ℤ) (hy : ∀ i : J, B.l i ≤ y i ∧ y i ≤ B.u i) :
      ∃ v ∈ ts, (v.rows,v.label) = deletedColumns_aux_sig A J B y ∧
        (∑ i, z v i • B.c.val i) ≤ ∑ i, y i • B.c.val i := by
    have hs := deletedColumns_aux_reindex A B J y
    obtain ⟨hl,hu⟩ := hs.1.mpr hy
    obtain ⟨v,hv,hr,hg,hp⟩ := full _ hl hu
    exact ⟨v,hv,(Prod.ext hr hg).trans hs.2.1,
      (read v hv).2.2.symm.trans_le (hp.trans_eq hs.2.2)⟩
  have enc : out = .list (deletedColumns_aux_record A J B) (ts.map z) := by
    rw [eq,Value.list_map]
    unfold Value.ofList Value.list
    congr 1
    funext i
    have h := (read _ (ts.get_mem i)).2.1
    have e : z (ts.get i) ∘ deletedColumns_aux_code J = (ts.get i).witness := by ext;simp [z]
    dsimp only [deletedColumns_aux_record]
    rw [← h,e]
    rfl
  refine ⟨ts.map z,⟨?_,?_⟩,enc⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    refine ⟨(read v hv).1,fun y hy he ↦ ?_⟩
    obtain ⟨u,hu,hu',hp⟩ := improve y hy
    have eq : (u.rows,u.label) = (v.rows,v.label) :=
      hu'.trans (he.trans (read v hv).2.1.symm)
    have hvu : u = v := List.inj_on_of_nodup_map hn hu hv eq
    exact hvu ▸ hp
  intro y hy
  obtain ⟨v,hv,he,hp⟩ := improve y hy
  exact ⟨z v,List.mem_map.mpr ⟨v,hv,rfl⟩,(read v hv).2.1.symm.trans he,hp⟩

end

section
variable {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)}
  {B : Deleted.Box p n} {h k ω Φ D d b r : ℕ} {q : Trial.Program}
  {basis : Fin r → R} {z : J → ℤ}

/-- Compute a basis after numbering the retained columns. -/
private def deletedColumns_aux_rows (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  Greedy.basis (overQ (deletedColumns_aux_block A Jᶜ)) R

private def deletedColumns_aux_basis (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :
    Fin (deletedColumns_aux_rows A J R).card → R :=
  fun i ↦ ⟨(deletedColumns_aux_rows A J R).orderEmbOfFin rfl i,
    (Greedy.basis_spec (overQ (deletedColumns_aux_block A Jᶜ)) R).1
      ((deletedColumns_aux_rows A J R).orderEmbOfFin_mem rfl i)⟩

private theorem deletedColumns_aux_basis_ok (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p)) :
    ErrorBasis A J R (deletedColumns_aux_basis A J R) := by
  let T := overQ (deletedColumns_aux_block A Jᶜ)
  let S := deletedColumns_aux_rows A J R
  let W := overQ (E' A J R (deletedColumns_aux_basis A J R))
  let e := deletedColumns_aux_code Jᶜ
  let U := LinearMap.funLeft ℚ ℚ e
  have hs : Set.range (S.orderEmbOfFin rfl) = (S : Set (Fin p)) := Finset.range_orderEmbOfFin _ _
  have h := Greedy.basis_spec T R
  have hi : LinearIndependent ℚ (T ∘ S.orderEmbOfFin rfl) := by
    apply (linearIndepOn_range_iff (S.orderEmbOfFin rfl).injective T).mp
    rw [hs]
    exact h.2.1
  refine ⟨LinearIndependent.of_comp U hi,?_⟩
  have span : Greedy.span T R = Submodule.span ℚ (Set.range (U ∘ W.row)) := by
    rw [← h.2.2,Greedy.span]
    change Submodule.span ℚ (T '' (S : Set (Fin p))) = _
    erw [← hs,← Set.range_comp]
    rfl
  let V := LinearMap.funLeft ℚ ℚ e.symm
  intro i
  have hv (j : Fin p) (hj : j ∈ R) : V (T j) ∈ Submodule.span ℚ (Set.range W.row) := by
    have hm := Greedy.subset_span T hj
    rw [span] at hm
    suffices ht : Submodule.span ℚ (Set.range (U ∘ W.row)) ≤
        (Submodule.span ℚ (Set.range W.row)).comap V from ht hm
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change V (U (W.row a)) ∈ Submodule.span ℚ (Set.range W.row)
    have eq : V (U (W.row a)) = W.row a := funext fun j ↦ congrArg (W.row a) (e.apply_symm_apply j)
    rw [eq]
    exact Submodule.subset_span (Set.mem_range_self a)
  cases i with
  | inl j =>
    have eq : (overQ (M A J - T₀ A J R)).row (.inl j) = 0 := by
      ext t
      simp [row,overQ,M,T₀]
    rw [eq]; exact Submodule.zero_mem _
  | inr i =>
    by_cases hR : i ∈ R
    · have eq : (overQ (M A J - T₀ A J R)).row (.inr i) = V (T i) := by
        ext t
        change (↑(A i t - lowerBlock A J R i t) : ℚ) = ↑(A i (e (e.symm t)))
        simp [lowerBlock,hR]
      rw [eq]
      exact hv i hR
    have eq : (overQ (M A J - T₀ A J R)).row (.inr i) = 0 := by
      ext t
      simp [row,overQ,M,T₀,lowerBlock,hR]
    rw [eq]; exact Submodule.zero_mem _

/-- A successful guarded run really satisfied the ordered equations. This allows
the enumeration of readings to discard unattainable tuples. -/
private theorem deletedColumns_aux_reading {τ : Vec ℤ r} {e : Y (p := p) J}
    {x : Vec ℤ (Jᶜ.card + p)}
    (hr : Trial.Run q d b (shiftedInstance A J R B z e) (trialRows A J R basis τ)
      D Φ (some x)) :
    E' A J R basis *ᵥ decode J (readTrial J x) = τ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := hr
  have ho := hs.2.2.2.1.2
  ext i
  have hi := ho i
  change ((1 : ℕ) : ℤ) * ((Sum.elim ((E' A J R basis) i) (fun _ : Fin p ↦ (0 : ℤ)) ∘
    trialOrder J) ⬝ᵥ x) = τ i at hi
  rw [Nat.cast_one,one_mul] at hi
  let v := Sum.elim ((E' A J R basis) i) (fun _ : Fin p ↦ (0 : ℤ))
  have eq : (v ∘ trialOrder J) ⬝ᵥ x = v ⬝ᵥ readTrial J x := by
    apply Fintype.sum_equiv (trialOrder J)
    intro j
    have a : readTrial J x = x ∘ (trialOrder J).symm := by ext (a|a) <;> rfl
    simp [a]
  rw [eq] at hi
  simpa [v,dotProduct,Fintype.sum_sum_type,Matrix.mulVec,Deleted.decode] using hi

private def deletedColumns_aux_error (A : Mat ℤ p n) (R : Finset (Fin p)) :
    Mat ℤ p n := Matrix.of fun i j ↦ if i ∈ R then A i j else 0

private theorem deletedColumns_aux_error_rank (hk : Kept A h k J R) :
    (overQ ((deletedColumns_aux_error A R).submatrix id (Subtype.val : ↥(Jᶜ) → Fin n))).rank ≤ k := by
  apply le_trans _ hk.2.1
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i ∈ R
  · apply Submodule.subset_span
    exact ⟨⟨i,hi⟩,by ext;simp [row,Near.restrict,overQ,deletedColumns_aux_error,hi]⟩
  have eq : (overQ ((deletedColumns_aux_error A R).submatrix id
      (Subtype.val : ↥(Jᶜ) → Fin n))).row i = 0 := by
    ext;simp [row,overQ,deletedColumns_aux_error,hi]
  rw [eq];exact Submodule.zero_mem _

private theorem deletedColumns_aux_attained {xs : List (↥(Jᶜ) → ℤ)}
    (hx : deletedColumns_aux_cover (deletedColumns_aux_error A R) Jᶜ B xs)
    (basis : Fin r → R) (x : ↥(Jᶜ) → ℤ) (h : ∀ i : ↥(Jᶜ), B.l i ≤ x i ∧ x i ≤ B.u i) :
    ∃ v ∈ xs, E' A J R basis *ᵥ v = E' A J R basis *ᵥ x := by
  obtain ⟨v,hv,he,_⟩ := hx.2 _ h
  refine ⟨v,hv,?_⟩
  ext i
  have he' := congrFun (congrArg Prod.fst he) (basis i)
  simpa [deletedColumns_aux_sig,deletedColumns_aux_error,Matrix.mulVec,
    (basis i).property,E',dotProduct] using he'

private theorem deletedColumns_aux_hit {trial : Vec ℤ r → Option (Y (p := p) J)}
    {xs : List (↥(Jᶜ) → ℤ)} {x : ↥(Jᶜ) → ℤ}
    (hx : deletedColumns_aux_cover (deletedColumns_aux_error A R) Jᶜ B xs)
    (ht : ExecutedTrials A J R basis q d b D Φ B z trial)
    (hs : SafeAnswers A J R basis B z trial)
    (hr : Returned A J R basis B trial x) :
    ∃ v ∈ xs, (trial (E' A J R basis *ᵥ v)).map (decode J) = some x := by
  obtain ⟨v,hv,he⟩ := deletedColumns_aux_attained hx basis x (hs x hr).1
  obtain ⟨τ,y,hen,hy,rfl⟩ := hr
  obtain ⟨miss,step⟩ := ht τ hen
  obtain ⟨e,hh⟩ : ∃ e, ImpliedError A J R basis τ e := by
    by_contra hn
    rw [miss hn] at hy
    contradiction
  obtain ⟨a,ha,h⟩ := step _ hh
  rw [h] at hy
  cases a with
  | none => contradiction
  | some a =>
    cases hy
    exact ⟨v,hv,by rw [he,deletedColumns_aux_reading ha,h];rfl⟩

end


/-! Determinism identifies the cost and output of the loop preceding the final
instruction of a guarded trial. Its final state carries an explicit success bit. -/

section

private def deletedColumns_aux_loop (q : Trial.Program) :=
  ICode.loop q.count q.init (q.advance.comp q.verify)

private def deletedColumns_aux_raw (ans : Option (Vec ℤ n)) :=
  (ans.map Value.integerVector).getD (.bit false)

private theorem deletedColumns_aux_state {q : Trial.Program} {I : Center.Data}
    {k d e D R : ℕ} {w : Fin k → OrderedRow I.n} {ans : Option (Vec ℤ I.n)}
    (run : Trial.Run q d e I w D R ans) :
    let src := Trial.trialInput I w R
    let s := I.size+k+R
    ∃ y t, IExec (deletedColumns_aux_loop q) src t (.pair (.bit ans.isSome) y) ∧
      t.time ≤ 1 * (s+2)^d ∧ t.bits ≤ 1 * (s+src.width+2)^e := by
  intro src s
  obtain ⟨c,out,hc,_,ht,hw,_,A,N,state,raw,a,b,spec,count,init,step⟩ := run
  let y := fun i ↦ Trial.tape src A (state i)
  have next (i : Fin N) : ∃ t, IExec (q.advance.comp q.verify)
      (.pair src (.pair (.idx i.val) (y i.val))) t (y (i.val+1)) := by
    obtain ⟨⟨a,ha⟩,b,hb⟩ := (step i i.isLt).1
    exact ⟨_,ha.comp hb⟩
  choose c' he using next
  have hl : IExec (deletedColumns_aux_loop q) src _ (y N) :=
    .loop (y := y) count init he
  obtain ⟨v,hv⟩ : ∃ v, y N = .pair (.bit ans.isSome) v := by
    unfold y
    rw [spec.2.2.1]
    cases ans <;> exact ⟨_,rfl⟩
  rw [hv] at hl
  cases hc with
  | comp f g =>
    obtain ⟨rfl,_⟩ := hl.deterministic f
    refine ⟨v,_,hl,?_,?_⟩
    · exact le_trans (by simp only [Cost.join]; omega) ht
    exact le_trans (le_max_left _ _) hw

variable {Ω Γ : Type 1} {g : Ω → Γ} {k R : Ω → ℕ} {d e : Γ → ℕ}
    {q : Trial.Program} {D : ℕ} {I : Ω → Center.Data}
    {w : ∀ u, Fin (k u) → OrderedRow (I u).n} {ans : ∀ u, Option (Vec ℤ (I u).n)}

private theorem deletedColumns_aux_trial
    (run : ∀ u, Trial.Run q (d (g u)) (e (g u)) (I u) (w u) D (R u) (ans u)) :
    RowProgram.uniform g (fun u ↦ Trial.trialInput (I u) (w u) (R u))
      (fun u ↦ RowProgram.ans (ans u)) := by
  let x := fun u ↦ Trial.trialInput (I u) (w u) (R u)
  let s := fun u ↦ (I u).size + k u + R u
  have a : SP (RowProgram.env x) x := Run.arg _
  have len := a.fst.snd.snd.snd.fst.len
  have hs : Time (fun u ↦ (x u).words) s :=
    (((a.fst.snd.fst.len.idx_time.add len.idx_time).add
      a.fst.fst.fst.len.idx_time).add a.snd.snd.len.idx_time).add a.snd.fst.idx_time
  have hd : ∀ a, ∃ b, ∀ u, g u = a → d (g u) ≤ b ∧ e (g u) ≤ b ∧ 1 ≤ b :=
    fun a ↦ ⟨d a + e a + 1,fun u ho ↦ by rw [ho];omega⟩
  choose y h using fun u ↦ deletedColumns_aux_state (run u)
  have pre := RowProgram.call (x := x) (g := g) (d := d ∘ g) (e := e ∘ g)
    (C := fun _ ↦ 1) hs hd h
  have post : RowProgram.uniform g x (fun u ↦ deletedColumns_aux_raw (ans u)) := by
    refine RowProgram.call (q := q.code) (d := d ∘ g) (e := e ∘ g)
      (C := fun _ ↦ 1) hs hd fun u ↦ ?_
    obtain ⟨t,_,he,_,ht,hw,rfl,_⟩ := run u
    exact ⟨t,he,ht,hw⟩
  let src := fun u ↦ Value.pair (.pair (.bit (ans u).isSome) (y u))
    (.pair (.idx (I u).n) (deletedColumns_aux_raw (ans u)))
  refine RowProgram.comp (RowProgram.pair pre
    (RowProgram.pair (RowProgram.sp g len) post)) (RowProgram.sp g ?_)
  have b : SP (RowProgram.env src) src := Run.arg _
  refine b.fst.fst.holds.branchOn ?_ ?_
  · intro E l
    refine ((Run.yes E).both (b.snd.snd.pull l)).congr fun u ↦ ?_
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp u.2
    rw [hv];rfl
  intro E l
  refine ((Run.no E).both (b.snd.fst.zeroHeights.pull l)).congr fun u ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp u.2];rfl

end

section
variable {h k ω D d b : ℕ} {q : Trial.Program}
    {A : Mat ℤ p n} {J : Finset (Fin n)} {R : Finset (Fin p)}
    {B : Deleted.Box p n} {z : J → ℤ}

private def deletedColumns_aux_good (A : Mat ℤ p n) (B : Deleted.Box p n)
    (F : Vec ℤ n → Prop) (ans : Option (Vec ℤ n)) :=
  (∀ x, ans = some x → RowProgram.allowed A B x) ∧
    ∀ y, F y → ∃ x, ans = some x ∧ evaluate B.c.val x ≤ evaluate B.c.val y

private theorem deletedColumns_aux_merge {r : ℕ} {v : Fin r → Option (Vec ℤ n)}
    {F : Vec ℤ n → Prop}
    (safe : ∀ i x, v i = some x → RowProgram.allowed A B x)
    (full : ∀ y, F y → ∃ i x, v i = some x ∧ evaluate B.c.val x ≤ evaluate B.c.val y) :
    deletedColumns_aux_good A B F (RowProgram.min B.c v) := by
  have m := RowProgram.min_spec B.c v
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := m.1 x hx
    exact safe i x hi
  intro y hy
  obtain ⟨i,x,hx,le⟩ := full y hy
  obtain ⟨w,hw,l⟩ := m.2 x ⟨i,hx⟩
  exact ⟨w,hw,l.trans le⟩

private def deletedColumns_aux_restore (J : Finset (Fin n)) (z : J → ℤ)
    (x : Option (Vec ℤ (Jᶜ.card + p))) :=
  x.map fun a ↦ deletedColumns_aux_join J z (decode J (readTrial J a))

private def deletedColumns_aux_piece (A : Mat ℤ p n) (B : Deleted.Box p n)
    (J : Finset (Fin n)) (z : J → ℤ) (ok : Prop) (x : Vec ℤ n) :=
  ok ∧ ∃ w, Shifted A J B z w ∧ deletedColumns_aux_join J z w = x

private abbrev deletedColumns_aux_instance (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p))
    (B : Deleted.Box p n) (z : J → ℤ) (v : ↥(Jᶜ) → ℤ) :=
  shiftedInstance A J R B z ((M A J - T₀ A J R) *ᵥ v)

private abbrev deletedColumns_aux_equations (A : Mat ℤ p n) (J : Finset (Fin n)) (R : Finset (Fin p))
    (v : ↥(Jᶜ) → ℤ) :=
  let basis := deletedColumns_aux_basis A J R
  trialRows A J R basis (E' A J R basis *ᵥ v)

/-- Every successful trial has its prescribed reading on the returned point.
Consequently the list of attained errors contains a representative for every
successful reading, even if the Cartesian product of the scalar ranges is larger. -/
private theorem deletedColumns_aux_trials {G : Type} [AddCommGroup G]
    {xs : List (↥(Jᶜ) → ℤ)} (step : StepDTrials q G d b A h k ω J R (K k ω) D)
    (g : B.L.G ≃+ G) (hw : B.WidthBound D) (hz : Listed A J B z)
    (hx : deletedColumns_aux_cover (deletedColumns_aux_error A R) Jᶜ B xs) :
    ∃ a : Fin xs.length → Option (Vec ℤ (Jᶜ.card+p)),
      (∀ i, Trial.Run q d b (deletedColumns_aux_instance A J R B z (xs.get i))
        (deletedColumns_aux_equations A J R (xs.get i)) (K k ω) (B.widthIndex D) (a i)) ∧
      deletedColumns_aux_good A B (deletedColumns_aux_piece A B J z (CorrectPair A h k ω J R))
        (RowProgram.min B.c (fun i ↦ deletedColumns_aux_restore J z (a i))) := by
  let basis := deletedColumns_aux_basis A J R
  obtain ⟨trial,ht,hs,ho⟩ := step _ basis (deletedColumns_aux_basis_ok A J R) B z g hw hz
  let t := fun i ↦ E' A J R basis *ᵥ xs.get i
  have hen (i) : Enumerated A J R basis B (t i) := by
    have hy := (hx.1 (xs.get i) (xs.get_mem i)).1
    exact fun _ ↦ ⟨⟨_,hy,le_rfl⟩,_,hy,le_rfl⟩
  choose a ha he using fun i ↦ (ht (t i) (hen i)).2 _ (exactError (x := xs.get i) rfl)
  refine ⟨a,ha,deletedColumns_aux_merge ?_ ?_⟩
  · intro i x eq
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact (deletedColumns_aux_shift A B z _).mpr ⟨hz.1,
      hs _ ⟨t i,_,hen i,by rw [he, hw];rfl,rfl⟩⟩
  rintro _ ⟨hc,w,hsw,rfl⟩
  obtain ⟨y,hr,hy⟩ := (ho hc).1 ⟨w,hsw⟩
  obtain ⟨v,hv,hret⟩ := deletedColumns_aux_hit hx ht hs hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  change (trial (t i)).map _ = _ at hret
  rw [he] at hret
  refine ⟨i,deletedColumns_aux_join J z y,?_,?_⟩
  · cases eq : a i <;> rw [eq] at hret
    · contradiction
    exact congrArg (Option.map (deletedColumns_aux_join J z)) hret
  rw [deletedColumns_aux_cost_split,deletedColumns_aux_cost_split]
  exact add_le_add le_rfl (hy w hsw)

private theorem deletedColumns_aux_shifts {zs : List (J → ℤ)} {ok : Prop}
    {a : Fin zs.length → Option (Vec ℤ n)} (ht : deletedColumns_aux_cover A J B zs)
    (ha : ∀ i, deletedColumns_aux_good A B (deletedColumns_aux_piece A B J (zs.get i) ok) (a i)) :
    deletedColumns_aux_good A B (fun x ↦ ok ∧ RowProgram.allowed A B x)
      (RowProgram.min B.c a) := by
  refine deletedColumns_aux_merge (fun i ↦ (ha i).1) ?_
  rintro x ⟨ho,hx⟩
  let y : J → ℤ := fun i ↦ x i
  let w : ↥(Jᶜ) → ℤ := fun i ↦ x i
  have eq : deletedColumns_aux_join J y w = x := by
    ext i; by_cases hi : i ∈ J <;> simp [deletedColumns_aux_join,hi,y,w]
  rw [← eq] at hx ⊢
  obtain ⟨hy,hw⟩ := (deletedColumns_aux_shift A B y w).mp hx
  obtain ⟨z,hz,he,le⟩ := ht.2 y hy
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  have shift : Shifted A J B (zs.get i) w := by
    obtain ⟨e,f⟩ := Prod.mk.inj he
    unfold Shifted
    rw [e,f]
    exact hw
  obtain ⟨v,hv,c⟩ := (ha i).2 _ ⟨ho,w,shift,rfl⟩
  refine ⟨i,v,hv,c.trans ?_⟩
  rw [deletedColumns_aux_cost_split,deletedColumns_aux_cost_split]
  exact add_le_add le le_rfl

end

/-! ### Programs for the two contribution lists and the guarded trials -/

private structure deletedColumns_aux_Group where
  G : Type
  add : AddCommGroup G
  finite : Fintype G

attribute [local instance] deletedColumns_aux_Group.add deletedColumns_aux_Group.finite

private def deletedColumns_aux_pack (A : Mat ℤ p n) (B : Deleted.Box p n) (W : ℕ) : Value :=
  .pair (.idx W) (.pair (.integerMatrix A) (.pair B.L.input (.pair (.fractions B.c)
    (.pair (.pair (.integerVector B.l) (.integerVector B.u))
      (.pair (.integerVector B.a) (.integerVector B.b))))))

private def deletedColumns_aux_request (A : Mat ℤ p n) (B : Deleted.Box p n)
    (J : Finset (Fin n)) (W : ℕ) : Value :=
  .pair (.pair (.idx n) (.idx W)) (boxInput (deletedColumns_aux_labels B J)
    (deletedColumns_aux_coeff B J) (deletedColumns_aux_block A J)
    (some ∘ B.l ∘ J.orderEmbOfFin rfl) (some ∘ B.u ∘ J.orderEmbOfFin rfl)
    (fun _ ↦ none) (fun _ ↦ none))

section
variable {Ω : Type 1} {E : Env Ω} {p n W : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {J : ∀ u, Finset (Fin (n u))}
    {x : Ω → Value} {g : Ω → deletedColumns_aux_Group}

private theorem deletedColumns_aux_select {v : ∀ u, Fin (n u) → Value}
    (hj : SP E (fun u ↦ .mask (J u))) (hv : SP E (fun u ↦ .vec (n u) (v u))) :
    SP E (fun u ↦ .vec (J u).card (v u ∘ (J u).orderEmbOfFin rfl)) := by
  have h := hj.orderedIndices (fun _ ↦ rfl)
  refine h.len.vec fun _ l hi ↦ ?_
  exact (hv.pull l).get (i := fun i ↦ (J i.1).orderEmbOfFin rfl i.2) ((h.pull l).indexAt hi)

private theorem deletedColumns_aux_ends {v : ∀ u, Vec ℤ (n u)}
    (hv : SP E (fun u ↦ .integerVector (v u))) :
    SP E (fun u ↦ .ends (some ∘ v u)) := by
  refine hv.len.vec fun F l hi ↦ ?_
  exact (Run.yes F).both ((hv.pull l).get (i := fun i ↦ i.2) hi)

private theorem deletedColumns_aux_request_code
    (src : SP E (fun u ↦ deletedColumns_aux_pack (A u) (B u) (W u)))
    (hj : SP E (fun u ↦ .mask (J u))) :
    SP E (fun u ↦ deletedColumns_aux_request (A u) (B u) (J u) (W u)) := by
  have a : SP E (fun u ↦ .mat (overQ (A u))) := src.snd.fst
  have L := src.snd.snd.fst
  have c := src.snd.snd.snd.fst
  have b := src.snd.snd.snd.snd.fst
  have lab : SP E (fun u ↦ (deletedColumns_aux_labels (B u) (J u)).input) :=
    L.fst.both ((deletedColumns_aux_select hj L.snd.fst).both L.snd.snd)
  have cost : SP E (fun u ↦ .fractions (deletedColumns_aux_coeff (B u) (J u))) :=
    (deletedColumns_aux_select hj c.fst).both (deletedColumns_aux_select hj c.snd)
  have bl : SP E (fun u ↦ .integerMatrix (deletedColumns_aux_block (A u) (J u))) :=
    a.pickColumns (C := fun u ↦ (J u).orderEmbOfFin rfl) (hj.orderedIndices fun _ ↦ rfl)
  have none : SP E (fun u ↦ .ends (fun _ : Fin (p u) ↦ none)) := by
    refine a.len.vec fun F _ _ ↦ ?_
    exact ((Run.no F).both (Run.zeroQ F)).congr fun _ ↦ by simp [Value.endpoint]
  exact (hj.len.both src.fst).both ((lab.both (bl.both (none.both (none.both cost)))).both
    ((deletedColumns_aux_ends (v := fun u ↦ (B u).l ∘ (J u).orderEmbOfFin rfl)
      (deletedColumns_aux_select hj b.fst)).both
    (deletedColumns_aux_ends (v := fun u ↦ (B u).u ∘ (J u).orderEmbOfFin rfl)
      (deletedColumns_aux_select hj b.snd))))

private theorem deletedColumns_aux_witnesses {h ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hh : 0 < h) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (iso : ∀ u, (B u).L.G ≃+ (g u).G)
    (ha : ∀ u i j, (A u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hr : ∀ u, (overQ ((A u).submatrix id (Subtype.val : J u → Fin (n u)))).rank ≤ h)
    (hw : ∀ u i, (B u).u i - (B u).l i ≤ (W u : ℤ))
    (src : SP (RowProgram.env x) (fun u ↦ deletedColumns_aux_pack (A u) (B u) (W u)))
    (hj : SP (RowProgram.env x) (fun u ↦ .mask (J u))) :
    ∃ xs : ∀ u, List (J u → ℤ),
      RowProgram.uniform g x (fun u ↦ .list (deletedColumns_aux_record (A u) (J u) (B u))
        (xs u)) ∧ ∀ u, deletedColumns_aux_cover (A u) (J u) (B u) (xs u) := by
  obtain ⟨q,run⟩ := deletedColumnValues h ω Φ hh ho hp
  let v := fun u ↦ deletedColumns_aux_request (A u) (B u) (J u) (W u)
  let s := fun u ↦ p u + n u + (B u).L.m + W u
  have a : SP (RowProgram.env v) v := Run.arg _
  have hs : Time (fun u ↦ (v u).words) s :=
    ((a.snd.fst.snd.fst.len.idx_time.add a.fst.fst.idx_time).add
      a.snd.fst.fst.fst.len.idx_time).add a.fst.snd.idx_time
  have call : ∀ t, ∃ d e C, ∀ u, g u = t → Runs q d e (s u) (v u)
      (deletedColumns_aux_values (A u) (J u) (B u)) C := by
    intro t
    obtain ⟨d,e,he⟩ := run t.G
    refine ⟨d,e,1,?_⟩
    rintro u rfl
    have rank : (overQ (deletedColumns_aux_block (A u) (J u))).rank ≤ h :=
      le_trans ((overQ ((A u).submatrix id (Subtype.val : J u → Fin (n u)))).rank_submatrix_le
        id (deletedColumns_aux_code (J u))) (hr u)
    refine he (p u) (n u) _ (W u) (deletedColumns_aux_labels (B u) (J u))
      (deletedColumns_aux_block (A u) (J u)) (deletedColumns_aux_coeff (B u) (J u))
      ((B u).l ∘ (J u).orderEmbOfFin rfl) ((B u).u ∘ (J u).orderEmbOfFin rfl)
      (by simpa using (J u).card_le_univ) (iso u) rank ?_ (fun _ ↦ hw u _)
    intro i j
    rw [← Int.natCast_natAbs]
    exact (Int.ofNat_le.mpr (ha u i ((J u).orderEmbOfFin rfl j))).trans_eq
      (Int.toNat_of_nonneg (le_trans (by omega : (0 : ℤ) ≤ ω) (hp _ _)))
  obtain ⟨y,hy,ok⟩ := RowProgram.invoke hs call
  choose xs hxs eq using fun u ↦ deletedColumns_aux_table (ok u)
  rw [funext eq] at hy
  exact ⟨xs,RowProgram.comp (RowProgram.sp g
    (deletedColumns_aux_request_code src hj)) hy,hxs⟩

end

section

private theorem deletedColumns_aux_left (J : Finset (Fin n)) (i : Fin Jᶜ.card) :
    trialOrder (p := p) J (i.castAdd p) = Sum.inl (deletedColumns_aux_code Jᶜ i) := by
  simp [trialOrder,deletedColumns_aux_code]

private theorem deletedColumns_aux_right (J : Finset (Fin n)) (i : Fin p) :
    trialOrder J (i.natAdd Jᶜ.card) = Sum.inr i := by
  simp [trialOrder]

private theorem deletedColumns_aux_error_right (A : Mat ℤ p n) (J : Finset (Fin n))
    (R : Finset (Fin p)) (v : ↥(Jᶜ) → ℤ) (i : Fin p) :
    ((M A J - T₀ A J R) *ᵥ v) (.inr i) =
      ((deletedColumns_aux_error A R).submatrix id (Subtype.val : ↥(Jᶜ) → Fin n) *ᵥ v) i := by
  by_cases hi : i ∈ R <;>
    simp [mulVec,dotProduct,M,T₀,lowerBlock,deletedColumns_aux_error,hi]

variable {Ω : Type 1} {E : Env Ω} {p n W : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {J : ∀ u, Finset (Fin (n u))}
    {R : ∀ u, Finset (Fin (p u))} {z : ∀ u, J u → ℤ} {v : ∀ u, ↥((J u)ᶜ) → ℤ}

private theorem deletedColumns_aux_compl (hj : SP E (fun u ↦ .mask (J u))) :
    SP E (fun u ↦ .mask (J u)ᶜ) :=
  hj.len.mask fun _ l hi ↦ ((hj.pull l).mem hi).neg.iff fun _ ↦ Finset.mem_compl.symm

private theorem deletedColumns_aux_error_code (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hr : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .integerMatrix (deletedColumns_aux_error (A u) (R u))) := by
  refine hr.len.vec fun _ l hi ↦ ?_
  refine (((hr.pull l).mem hi).ite ((ha.pull l).get (i := fun i ↦ i.2) hi)
    (hn.zeroHeights.pull l)).congr fun i ↦ ?_
  split <;> rename_i h <;> simp [deletedColumns_aux_error,h,Value.integerVector,Value.heights]

private theorem deletedColumns_aux_sub {v w : ∀ u, Vec ℤ (n u)}
    (hv : SP E (fun u ↦ .integerVector (v u))) (hw : SP E (fun u ↦ .integerVector (w u))) :
    SP E (fun u ↦ .integerVector (v u - w u)) := by
  refine hv.len.vector fun _ l hi ↦ ?_
  exact (((hv.pull l).entry hi).subQ ((hw.pull l).entry hi)).congr fun _ ↦ by simp

private theorem deletedColumns_aux_bounds {x : ∀ u, Vec ℤ (n u)} {a b c : ∀ u, Vec ℤ (p u)}
    (hj : SP E (fun u ↦ .mask (J u)ᶜ))
    (hx : SP E (fun u ↦ .integerVector (x u))) (ha : SP E (fun u ↦ .integerVector (a u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hc : SP E (fun u ↦ .integerVector (c u))) :
    SP E (fun u ↦ .ends (some ∘ Fin.append (x u ∘ (J u)ᶜ.orderEmbOfFin rfl)
      (a u - b u - c u))) :=
  deletedColumns_aux_ends (appendProgram (b := fun u ↦ x u ∘ (J u)ᶜ.orderEmbOfFin rfl)
    (deletedColumns_aux_select hj hx) (deletedColumns_aux_sub (deletedColumns_aux_sub ha hb) hc))

private theorem deletedColumns_aux_cost_code (hp : SP E (fun u ↦ .idx (p u)))
    {c : ∀ u, Fractions (n u)} (hc : SP E (fun u ↦ .fractions (c u))) :
    SP E (fun u ↦ .fractions (RowProgram.cost (c u) (p u))) := by
  have den : SP E (fun u ↦ .rats fun _ : Fin (p u) ↦ (↑(1 : ℕ) : ℚ)) :=
    hp.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp
  exact (appendProgram hc.fst (zeroProgram hp)).both
    (Run.concat (U := fun _ ↦ ℕ) (encode := fun _ v ↦ .rat v)
      (x := fun u ↦ (c u).den) (y := fun u ↦ (1 : Vec ℕ (p u))) hc.snd den)

private theorem deletedColumns_aux_labels_code {L : ∀ u, Labelling.{0} (n u)}
    (hp : SP E (fun u ↦ .idx (p u))) (hl : SP E (fun u ↦ (L u).input)) :
    SP E (fun u ↦ .labels (L u).e (Fin.append (L u).γ (0 : Vec (L u).G (p u)))) :=
  Run.concat (U := fun u ↦ (L u).G) (encode := fun u ↦ Value.groupIndex (L u).e)
    (x := fun u ↦ (L u).γ) (y := fun u ↦ (0 : Vec (L u).G (p u))) hl.snd.fst
    (hp.vec fun _ l _ ↦ (hl.labellingGroup.fst.pull l))

private theorem deletedColumns_aux_rows_code
    (ha : SP E (fun u ↦ .mat (overQ (deletedColumns_aux_block (A u) (J u)ᶜ))))
    (hr : SP E (fun u ↦ .mask (R u)))
    (hv : SP E (fun u ↦ .integerVector
      ((deletedColumns_aux_sig (deletedColumns_aux_error (A u) (R u)) (J u)ᶜ (B u) (v u)).1))) :
    SP E (fun u ↦ .vec (deletedColumns_aux_rows (A u) (J u) (R u)).card
      fun i ↦ (deletedColumns_aux_equations (A u) (J u) (R u) (v u) i).input) := by
  have hb := (ha.greedyBasis hr).orderedIndices (fun _ ↦ rfl)
  refine hb.len.vec fun F l hi ↦ ?_
  have j := (hb.pull l).indexAt hi
  have row : SP F (fun i ↦ .integerVector
      (deletedColumns_aux_block (A i.1) (J i.1)ᶜ
        (deletedColumns_aux_basis (A i.1) (J i.1) (R i.1) i.2))) :=
    (ha.pull l).line j
  have rhs := (hv.pull l).entry j
  refine ((appendProgram row (zeroProgram (hr.len.pull l))).both
    (rhs.both (Run.oneQ F))).congr fun i ↦ ?_
  let b := deletedColumns_aux_basis (A i.1) (J i.1) (R i.1)
  have eq : (deletedColumns_aux_equations (A i.1) (J i.1) (R i.1) (v i.1) i.2).w =
      Fin.append (deletedColumns_aux_block (A i.1) (J i.1)ᶜ (b i.2))
        (0 : Vec ℤ (p i.1)) := by
    funext t
    cases t using Fin.addCases <;> simp only [deletedColumns_aux_equations,trialRows,
      Function.comp_apply,deletedColumns_aux_left,deletedColumns_aux_right,
      Fin.append_left,Fin.append_right] <;> rfl
  have eq' : (deletedColumns_aux_equations (A i.1) (J i.1) (R i.1) (v i.1) i.2).num =
      (deletedColumns_aux_sig (deletedColumns_aux_error (A i.1) (R i.1)) (J i.1)ᶜ (B i.1)
        (v i.1)).1 (b i.2) := by
    change (E' _ _ _ b *ᵥ v i.1) i.2 = _
    simp [deletedColumns_aux_sig,mulVec,dotProduct,deletedColumns_aux_error,(b i.2).property,E']
    rfl
  unfold OrderedRow.input
  rw [eq,eq']
  simp only [deletedColumns_aux_equations,trialRows,Nat.cast_one]
  rfl

end

section
variable {Ω : Type 1} {E : Env Ω} {p n W : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {J : ∀ u, Finset (Fin (n u))}
    {R : ∀ u, Finset (Fin (p u))} {z : ∀ u, J u → ℤ} {v : ∀ u, ↥((J u)ᶜ) → ℤ}

private theorem deletedColumns_aux_initial_code
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hj : SP E (fun u ↦ .mask (J u)ᶜ)) (hr : SP E (fun u ↦ .mask (R u))) :
    SP E (fun u ↦ .integerMatrix ((initial (A u) (J u) (R u)).submatrix id (trialOrder (J u)))) := by
  have h : SP E (fun u ↦ .mat (overQ (deletedColumns_aux_error (A u) (R u)ᶜ))) :=
    deletedColumns_aux_error_code ha hj.len (deletedColumns_aux_compl hr)
  have left : SP E (fun u ↦ .integerMatrix
      (deletedColumns_aux_block (deletedColumns_aux_error (A u) (R u)ᶜ) (J u)ᶜ)) :=
    h.pickColumns (C := fun u ↦ (J u)ᶜ.orderEmbOfFin rfl) (hj.orderedIndices fun _ ↦ rfl)
  have right : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (p u) (p u))) :=
    hr.len.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (p u) (p u)) by
      ext; simp [overQ,Matrix.one_apply])
  refine hr.len.vec fun F l hi ↦ ?_
  have x := ((minus left).pull l).get (i := fun i ↦ i.2) hi
  have y := (right.pull l).get (i := fun i ↦ i.2) hi
  refine (appendProgram x y).congr fun i ↦ congrArg Value.integerVector ?_
  ext j
  cases j using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Matrix.submatrix_apply,
    deletedColumns_aux_left,deletedColumns_aux_right]
  · by_cases h : i.2 ∈ R i.1 <;>
      simp [initial,deletedColumns_aux_block,deletedColumns_aux_error,lowerBlock,h,deletedColumns_aux_code]
  rfl

private theorem deletedColumns_aux_extended
    (hp : SP E (fun u ↦ .idx (p u))) (hj : SP E (fun u ↦ .mask (J u)ᶜ))
    (hl : SP E (fun u ↦ (B u).L.input))
    (hc : SP E (fun u ↦ .fractions (B u).c))
    (hz : SP E (fun u ↦ .groupIndex (B u).L.e (∑ i, z u i • (B u).L.γ i))) :
    SP E (fun u ↦ (extendedLabelling (J u) (B u) (z u)).input) ∧
    SP E (fun u ↦ .fractions (extendedCost (J u) (B u))) := by
  have lab : SP E (fun u ↦ (deletedColumns_aux_labels (B u) (J u)ᶜ).input) :=
    hl.fst.both ((deletedColumns_aux_select hj hl.snd.fst).both hl.snd.snd)
  have price : SP E (fun u ↦ .fractions (deletedColumns_aux_coeff (B u) (J u)ᶜ)) :=
    (deletedColumns_aux_select hj hc.fst).both (deletedColumns_aux_select hj hc.snd)
  have r := hl.labellingGroup.groupSub (a := fun u ↦ (B u).L.r)
    (b := fun u ↦ ∑ i, z u i • (B u).L.γ i) hl.snd.snd hz
  constructor
  · refine hl.fst.both ((Run.congr (deletedColumns_aux_labels_code hp lab) ?_).both r)
    intro u
    apply congrArg (Value.labels (B u).L.e)
    funext i
    cases i using Fin.addCases <;> simp only [extendedLabelling,Function.comp_apply,Fin.append_left,
      Fin.append_right,deletedColumns_aux_left,deletedColumns_aux_right] <;> rfl
  refine (deletedColumns_aux_cost_code hp price).congr fun u ↦ congrArg Value.fractions ?_
  have e : (RowProgram.cost (deletedColumns_aux_coeff (B u) (J u)ᶜ) (p u)).num =
      (extendedCost (J u) (B u)).num := by
    funext i
    cases i using Fin.addCases <;> simp only [extendedCost,RowProgram.cost,Function.comp_apply,
      Fin.append_left,Fin.append_right,deletedColumns_aux_left,deletedColumns_aux_right] <;> rfl
  have f : (RowProgram.cost (deletedColumns_aux_coeff (B u) (J u)ᶜ) (p u)).den =
      (extendedCost (J u) (B u)).den := by
    funext i
    cases i using Fin.addCases <;> simp only [extendedCost,RowProgram.cost,
      Fin.append_left,Fin.append_right,deletedColumns_aux_left,deletedColumns_aux_right] <;> rfl
  exact (by cases h₁ : RowProgram.cost (deletedColumns_aux_coeff (B u) (J u)ᶜ) (p u)
            cases h₂ : extendedCost (J u) (B u)
            rw [h₁,h₂] at e f
            cases e; cases f; rfl)

private theorem deletedColumns_aux_trial_input
    (src : SP E (fun u ↦ deletedColumns_aux_pack (A u) (B u) (W u)))
    (hj : SP E (fun u ↦ .mask (J u))) (hr : SP E (fun u ↦ .mask (R u)))
    (hz : SP E (fun u ↦ deletedColumns_aux_record (A u) (J u) (B u) (z u)))
    (hv : SP E (fun u ↦ deletedColumns_aux_record
      (deletedColumns_aux_error (A u) (R u)) (J u)ᶜ (B u) (v u))) :
    SP E (fun u ↦ Trial.trialInput (deletedColumns_aux_instance (A u) (J u) (R u) (B u) (z u) (v u))
      (deletedColumns_aux_equations (A u) (J u) (R u) (v u)) (W u)) := by
  have hj' := deletedColumns_aux_compl hj
  have ha : SP E (fun u ↦ .mat (overQ (A u))) := src.snd.fst
  have m : SP E (fun u ↦ .mat (overQ (deletedColumns_aux_block (A u) (J u)ᶜ))) :=
    ha.pickColumns (C := fun u ↦ (J u)ᶜ.orderEmbOfFin rfl) (hj'.orderedIndices fun _ ↦ rfl)
  obtain ⟨lab,c⟩ := deletedColumns_aux_extended (z := z) (B := B) hr.len hj' src.snd.snd.fst
    src.snd.snd.snd.fst hz.snd.snd
  have box := src.snd.snd.snd.snd
  have lo := deletedColumns_aux_bounds hj' box.fst.fst box.snd.fst hz.snd.fst hv.snd.fst
  have hi := deletedColumns_aux_bounds hj' box.fst.snd box.snd.snd hz.snd.fst hv.snd.fst
  refine (lab.both ((deletedColumns_aux_initial_code src.snd.fst hj' hr).both
    ((zeroProgram hr.len).both ((lo.congr ?_).both ((hi.congr ?_).both c))))).both
    (src.fst.both (deletedColumns_aux_rows_code (B := B) (v := v) m hr hv.snd.fst))
  all_goals
    intro u
    apply congrArg Value.ends
    funext i
    cases i using Fin.addCases
    · simp [deletedColumns_aux_instance,shiftedInstance,shiftedBox,deletedColumns_aux_left,
        mulVec,dotProduct,M,T₀,deletedColumns_aux_code]
    · simp only [deletedColumns_aux_instance,shiftedInstance,shiftedBox,Function.comp_apply,
        Fin.append_right,deletedColumns_aux_right,Pi.sub_apply,deletedColumns_aux_error_right]
      rfl

end

section
variable {Ω : Type 1} {E : Env Ω} {p n W : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {J : ∀ u, Finset (Fin (n u))}
    {R : ∀ u, Finset (Fin (p u))} {z : ∀ u, J u → ℤ} {v : ∀ u, ↥((J u)ᶜ) → ℤ}
    {x : Ω → Value} {g : Ω → deletedColumns_aux_Group}

private theorem deletedColumns_aux_position {i : ∀ u, J u}
    (hj : SP E (fun u ↦ .mask (J u))) (hi : SP E (fun u ↦ .idx (i u).val.val)) :
    SP E (fun u ↦ .idx ((deletedColumns_aux_code (J u)).symm (i u)).val) := by
  let Q := fun u j ↦ (deletedColumns_aux_code (J u) j).val = (i u).val
  have e : ∀ u, ∃ j, Q u j := fun u ↦ ⟨_, congrArg Subtype.val
    ((deletedColumns_aux_code (J u)).apply_symm_apply (i u))⟩
  have h := hj.orderedIndices (fun _ ↦ rfl)
  refine (h.len.selectIndex (R := Q) e ?_).congr fun u ↦ ?_
  · intro _ l ht
    exact (((h.pull l).indexAt ht).eq (hi.pull l)).iff fun _ ↦ Fin.ext_iff.symm
  rw [show pick (e u) = (deletedColumns_aux_code (J u)).symm (i u) from
    (deletedColumns_aux_code (J u)).eq_symm_apply.mpr (Subtype.ext (pick_spec (e u)))]

private theorem deletedColumns_aux_restore_code {ans : ∀ u, Option (Vec ℤ ((J u)ᶜ.card + p u))}
    (hj : SP E (fun u ↦ .mask (J u)))
    (hz : SP E (fun u ↦ .integerVector (z u ∘ deletedColumns_aux_code (J u))))
    (ha : SP E (fun u ↦ RowProgram.ans (ans u))) :
    SP E (fun u ↦ RowProgram.ans (deletedColumns_aux_restore (J u) (z u) (ans u))) := by
  refine ha.fst.holds.branchOn ?_ ?_
  · intro D l
    let y := fun u : {u // (ans u).isSome = true} ↦ (ans u.1).get u.2
    have he (u) : ans u.val = some (y u) := (Option.some_get u.2).symm
    have hy : SP D (fun u ↦ .integerVector (y u)) :=
      (ha.snd.pull l).congr fun u ↦ by rw [he];rfl
    have hx : SP D (fun u ↦ .integerVector (deletedColumns_aux_join (J u.1) (z u.1)
        (decode (J u.1) (readTrial (J u.1) (y u))))) := by
      refine (hj.len.pull l).vec fun F r hi ↦ ?_
      have mask := hj.pull (r.trans l)
      refine (mask.mem hi).branchOn ?_ ?_
      · intro H s
        have t := deletedColumns_aux_position (i := fun u ↦ ⟨u.val.2,u.property⟩)
          (mask.pull s) (hi.pull s)
        refine ((hz.pull (s.trans (r.trans l))).get
          (i := fun u ↦ (deletedColumns_aux_code _).symm ⟨u.val.2,u.property⟩) t).congr fun u ↦ ?_
        simp [deletedColumns_aux_join,u.property]
      intro H s
      let j := fun u : {u : Steps (fun u : {u // (ans u).isSome = true} ↦ n u.1) //
        u.2 ∉ J u.1.1} ↦ (⟨u.val.2,Finset.mem_compl.mpr u.property⟩ : ↥((J u.val.1.1)ᶜ))
      have t := deletedColumns_aux_position (i := j)
        (deletedColumns_aux_compl (mask.pull s)) (hi.pull s)
      refine ((hy.pull (s.trans r)).get (i := fun u ↦
        ((deletedColumns_aux_code _).symm (j u)).castAdd (p u.val.1.1)) t).congr fun u ↦ ?_
      have eq : (trialOrder (p := p u.val.1.1) (J u.val.1.1)).symm (.inl (j u)) =
          ((deletedColumns_aux_code _).symm (j u)).castAdd (p u.val.1.1) := by
        apply (Equiv.symm_apply_eq _).mpr
        rw [deletedColumns_aux_left,Equiv.apply_symm_apply]
      simp only [deletedColumns_aux_join,dite_eq_right u.property,Deleted.decode,readTrial,Function.comp_apply,
        Sum.elim_inl]
      rw [← eq]
    exact ((Run.yes D).both hx).congr fun u ↦ by rw [he];rfl
  intro D l
  refine ((Run.no D).both (hj.len.zeroHeights.pull l)).congr fun u ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp u.2];rfl

private theorem deletedColumns_aux_do_trial {d b : deletedColumns_aux_Group → ℕ}
    {D : ℕ} {q : Trial.Program} {ans : ∀ u, Option (Vec ℤ ((J u)ᶜ.card+p u))}
    (src : SP (RowProgram.env x) (fun u ↦ deletedColumns_aux_pack (A u) (B u) (W u)))
    (hj : SP (RowProgram.env x) (fun u ↦ .mask (J u)))
    (hr : SP (RowProgram.env x) (fun u ↦ .mask (R u)))
    (hz : SP (RowProgram.env x) (fun u ↦ deletedColumns_aux_record (A u) (J u) (B u) (z u)))
    (hv : SP (RowProgram.env x) (fun u ↦ deletedColumns_aux_record
      (deletedColumns_aux_error (A u) (R u)) (J u)ᶜ (B u) (v u)))
    (run : ∀ u, Trial.Run q (d (g u)) (b (g u))
      (deletedColumns_aux_instance (A u) (J u) (R u) (B u) (z u) (v u))
      (deletedColumns_aux_equations (A u) (J u) (R u) (v u)) D (W u) (ans u)) :
    RowProgram.uniform g x (fun u ↦ RowProgram.ans
      (deletedColumns_aux_restore (J u) (z u) (ans u))) := by
  have pre := deletedColumns_aux_trial_input src hj hr hz hv
  have post := RowProgram.comp (RowProgram.sp g pre)
    (deletedColumns_aux_trial (d := d) (e := b) (g := g) run)
  refine RowProgram.comp
    (RowProgram.pair (RowProgram.sp g (hj.both hz.fst)) post)
    (RowProgram.sp g ?_)
  let args := fun u ↦ Value.pair (.pair (.mask (J u))
    (.integerVector (z u ∘ deletedColumns_aux_code (J u)))) (RowProgram.ans (ans u))
  have a : SP (RowProgram.env args) args := Run.arg _
  exact deletedColumns_aux_restore_code (z := z) a.fst.fst a.fst.snd a.snd

end

private def deletedColumns_aux_masks (t : Finset (Fin n) × Finset (Fin p)) :=
  Value.pair (.mask t.1) (.mask t.2)

private def deletedColumns_aux_task (A : Mat ℤ p n) (B : Deleted.Box p n) (D : ℕ)
    (J : Finset (Fin n)) (R : Finset (Fin p)) :=
  Value.pair (deletedColumns_aux_pack A B (B.widthIndex D)) (deletedColumns_aux_masks (J,R))

section
variable {Ω : Type 1} {p n D : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {J : ∀ u, Finset (Fin (n u))}
    {R : ∀ u, Finset (Fin (p u))} {z : ∀ u, J u → ℤ}
    {g : Ω → deletedColumns_aux_Group} {d b : deletedColumns_aux_Group → ℕ}
    {q : Trial.Program} {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}

private theorem deletedColumns_aux_step_d
    (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (iso : ∀ u, (B u).L.G ≃+ (g u).G)
    (ha : ∀ u i j, (A u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hw : ∀ u, (B u).WidthBound (D u))
    (hr : ∀ u, RetainedPair (A u) h k (J u) (R u))
    (hs : ∀ u, StepDTrials q (g u).G (d (g u)) (b (g u)) (A u) h k ω (J u) (R u)
      (K k ω) (D u))
    (hz : ∀ u, Listed (A u) (J u) (B u) (z u)) :
    ∃ ans : ∀ u, Option (Vec ℤ (n u)),
      RowProgram.uniform g (fun u ↦ .pair (deletedColumns_aux_task (A u) (B u) (D u)
        (J u) (R u)) (deletedColumns_aux_record (A u) (J u) (B u) (z u)))
        (fun u ↦ RowProgram.ans (ans u)) ∧
      ∀ u, deletedColumns_aux_good (A u) (B u) (deletedColumns_aux_piece (A u) (B u) (J u)
        (z u) (CorrectPair (A u) h k ω (J u) (R u))) (ans u) := by
  let x := fun u ↦ Value.pair (deletedColumns_aux_task (A u) (B u) (D u) (J u) (R u))
    (deletedColumns_aux_record (A u) (J u) (B u) (z u))
  have a : SP (RowProgram.env x) x := Run.arg _
  let M := fun u ↦ deletedColumns_aux_error (A u) (R u)
  have he : ∀ u i j, (M u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat := by
    intro u i j
    by_cases hi : i ∈ R u
    · simpa [M,deletedColumns_aux_error,hi] using ha u i j
    simp [M,deletedColumns_aux_error,hi]
  have err := deletedColumns_aux_error_code a.fst.fst.snd.fst a.fst.snd.fst.len a.fst.snd.snd
  obtain ⟨xs,hxs,hcov⟩ := deletedColumns_aux_witnesses (x := x) (A := M) (B := B) (g := g)
    (J := fun u ↦ (J u)ᶜ) hk ho hp iso he (fun u ↦ deletedColumns_aux_error_rank (hr u).2)
    (fun u ↦ (hw u).1) (a.fst.fst.fst.both (err.both a.fst.fst.snd.snd))
    (deletedColumns_aux_compl a.fst.snd.fst)
  choose ans run good using fun u ↦ deletedColumns_aux_trials (hs u) (iso u) (hw u) (hz u) (hcov u)
  let enc := fun u ↦ deletedColumns_aux_record (M u) (J u)ᶜ (B u)
  let y := RowProgram.item x enc xs
  have f : SP (RowProgram.env y) y := Run.arg _
  have body := deletedColumns_aux_do_trial (x := y) (g := fun i ↦ g i.1)
    (d := d) (b := b) (A := fun i ↦ A i.1) (B := fun i ↦ B i.1) (z := fun i ↦ z i.1)
    (J := fun i ↦ J i.1) (R := fun i ↦ R i.1) (v := fun i ↦ (xs i.1).get i.2)
    (ans := fun i ↦ ans i.1 i.2) f.fst.fst.fst f.fst.fst.snd.fst f.fst.fst.snd.snd
    f.fst.snd f.snd (q := q) (D := K k ω) (fun i ↦ run i.1 i.2)
  exact ⟨_,RowProgram.batch_min (RowProgram.sp g a.fst.fst.snd.snd.snd.fst)
    hxs body,good⟩

private theorem deletedColumns_aux_pair_code
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (iso : ∀ u, (B u).L.G ≃+ (g u).G)
    (ha : ∀ u i j, (A u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hw : ∀ u, (B u).WidthBound (D u))
    (hr : ∀ u, RetainedPair (A u) h k (J u) (R u))
    (hs : ∀ u, StepDTrials q (g u).G (d (g u)) (b (g u)) (A u) h k ω (J u) (R u)
      (K k ω) (D u)) :
    ∃ ans : ∀ u, Option (Vec ℤ (n u)),
      RowProgram.uniform g (fun u ↦ deletedColumns_aux_task (A u) (B u) (D u) (J u) (R u))
        (fun u ↦ RowProgram.ans (ans u)) ∧
      ∀ u, deletedColumns_aux_good (A u) (B u) (fun y ↦ CorrectPair (A u) h k ω (J u) (R u) ∧
        RowProgram.allowed (A u) (B u) y) (ans u) := by
  let x := fun u ↦ deletedColumns_aux_task (A u) (B u) (D u) (J u) (R u)
  have a : SP (RowProgram.env x) x := Run.arg _
  obtain ⟨xs,hxs,hcov⟩ := deletedColumns_aux_witnesses (x := x) (A := A) (B := B) (g := g) (J := J)
    hh ho hp iso ha (fun u ↦ (hr u).2.1) (fun u ↦ (hw u).1) a.fst a.snd.fst
  obtain ⟨ans,body,good⟩ := deletedColumns_aux_step_d (Ω := Scan xs) (g := fun i ↦ g i.1)
    (A := fun i ↦ A i.1) (B := fun i ↦ B i.1) (D := fun i ↦ D i.1) (d := d) (b := b)
    (J := fun i ↦ J i.1) (R := fun i ↦ R i.1) (z := fun i ↦ (xs i.1).get i.2)
    hk ho hp (fun i ↦ iso i.1) (fun i ↦ ha i.1) (fun i ↦ hw i.1) (fun i ↦ hr i.1)
    (fun i ↦ hs i.1) (fun i ↦ (hcov i.1).1 _ ((xs i.1).get_mem i.2))
  refine ⟨_,RowProgram.batch_min (RowProgram.sp g a.fst.snd.snd.snd.fst)
    hxs body,fun u ↦ ?_⟩
  exact deletedColumns_aux_shifts (hcov u) fun i ↦ good ⟨u,i⟩

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    {B : ∀ u, Deleted.Box (p u) (n u)} {g : Ω → deletedColumns_aux_Group}
    {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}

private theorem deletedColumns_aux_recognize (g : Ω → deletedColumns_aux_Group)
    (A : ∀ u, Mat ℤ (p u) (n u)) (h k : ℕ) (hn : ∀ u, 0 < n u) :
    ∃ ps : ∀ u, List (Finset (Fin (n u)) × Finset (Fin (p u))),
      RowProgram.uniform g (fun u ↦ .pair (.idx (n u)) (.integerMatrix (A u)))
        (fun u ↦ .list deletedColumns_aux_masks (ps u)) ∧
      ∀ u J R, (J,R) ∈ ps u ↔ RetainedPair (A u) h k J R := by
  obtain ⟨q,d,e,hq⟩ := recognition.1 h k
  let x := fun u ↦ Value.pair (.idx (n u)) (.integerMatrix (A u))
  have a : SP (RowProgram.env x) x := Run.arg _
  have hs : Time (fun u ↦ (x u).words) (fun u ↦ p u + n u) :=
    a.snd.len.idx_time.add a.fst.idx_time
  obtain ⟨y,hy,hg⟩ := RowProgram.invoke (g := g) (x := x) (q := q)
    (accept := fun u ↦ DeletionLists (A u) h k) hs (fun _ ↦ ⟨d,e,1,fun u _ ↦ hq _ _ _⟩)
  choose cs ps eq _ _ _ ok using hg
  rw [funext eq] at hy
  refine ⟨ps,RowProgram.comp hy (RowProgram.sp g ?_),ok⟩
  have t := Run.arg (RowProgram.env (fun u ↦ Value.pair (deletionList (cs u))
    (deletionList (ps u))))
  exact t.snd.congr fun u ↦ by
    rw [deletionList,ite_eq_right (Nat.ne_of_gt (Nat.add_pos_right _ (hn u)))]
    rfl

private def deletedColumns_aux_D (h k ω : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (p n : ℕ) :=
  D' p h k ω (columnBound Φ p n).toNat

private theorem deletedColumns_aux_bounded_box
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (hn : ∀ u, 0 < n u) (iso : ∀ u, (B u).L.G ≃+ (g u).G)
    (ha : ∀ u i j, (A u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hc : ∀ u, ∃ J R, CorrectPair (A u) h k ω J R)
    (hw : ∀ u, (B u).WidthBound (deletedColumns_aux_D h k ω Φ (p u) (n u))) :
    ∃ ans : ∀ u, Option (Vec ℤ (n u)),
      RowProgram.uniform g (fun u ↦ deletedColumns_aux_pack (A u) (B u)
        ((B u).widthIndex (deletedColumns_aux_D h k ω Φ (p u) (n u))))
        (fun u ↦ RowProgram.ans (ans u)) ∧
      ∀ u, RowProgram.best (RowProgram.allowed (A u) (B u)) (B u).c (ans u) := by
  obtain ⟨q,hq⟩ := correctPairs k ω hk ho
  choose d b run using fun t : deletedColumns_aux_Group ↦ hq t.G
  have spec := fun u ↦ run (g u) _ _ (A u) h _ hh
    (show ω ≤ (columnBound Φ (p u) (n u)).toNat from by have := hp (p u) (n u);omega) (ha u) (hc u)
  let D := fun u ↦ deletedColumns_aux_D h k ω Φ (p u) (n u)
  let x := fun u ↦ deletedColumns_aux_pack (A u) (B u) ((B u).widthIndex (D u))
  have a : SP (RowProgram.env x) x := Run.arg _
  obtain ⟨ps,hps,mem⟩ := deletedColumns_aux_recognize g A h k hn
  let J := fun i : Scan ps ↦ ((ps i.1).get i.2).1
  let R := fun i : Scan ps ↦ ((ps i.1).get i.2).2
  have keep (i) : RetainedPair (A i.1) h k (J i) (R i) :=
    (mem i.1 _ _).mp ((ps i.1).get_mem i.2)
  obtain ⟨ans,body,ok⟩ := deletedColumns_aux_pair_code (g := fun i : Scan ps ↦ g i.1)
    (A := fun i ↦ A i.1) (B := fun i ↦ B i.1) (D := fun i ↦ D i.1) (d := d) (b := b)
    (J := J) (R := R) hh hk ho hp (fun i ↦ iso i.1) (fun i ↦ ha i.1) (fun i ↦ hw i.1)
    keep (fun i ↦ (spec i.1).2.2 _ _ (keep i))
  have ps' := RowProgram.comp
    (RowProgram.sp g (a.snd.snd.snd.fst.fst.len.both a.snd.fst)) hps
  refine ⟨_,RowProgram.batch_min (RowProgram.sp g a.snd.snd.snd.fst)
    ps' body,fun u ↦ ?_⟩
  apply deletedColumns_aux_merge (F := RowProgram.allowed (A u) (B u))
  · exact fun i ↦ (ok ⟨u,i⟩).1
  intro y hy
  obtain ⟨j,r,hr,hj⟩ := (spec u).1
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem u j r).mpr hr)
  have corr : CorrectPair (A u) h k ω (J ⟨u,i⟩) (R ⟨u,i⟩) := by
    simpa only [J,R,hi] using hj
  exact ⟨i,(ok ⟨u,i⟩).2 _ ⟨corr,hy⟩⟩

end

private def deletedColumns_aux_input (I : RowProgram.Data p n) :=
  boxInput I.L I.c I.A I.l I.u I.a I.b

private def deletedColumns_aux_status : LinearReply n → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded _ _ _ => 2

private def deletedColumns_aux_payload : LinearReply n → Value
  | .infeasible => .bit false
  | .optimal x => .fractions x
  | .unbounded x r d => .pair (.fractions x) (.pair (.fractions r) (.integerVector d))

section
variable {Ω : Type 1} {E : Env Ω} {p n D : Ω → ℕ}
    {I : ∀ u, RowProgram.Data (p u) (n u)}

private theorem deletedColumns_aux_poly (Φ : MvPolynomial (Fin 2) ℤ)
    (hp : SP E (fun u ↦ .idx (p u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .idx (columnBound Φ (p u) (n u)).toNat) := by
  suffices ∃ a b : Ω → ℕ, SP E (fun u ↦ .idx (a u)) ∧ SP E (fun u ↦ .idx (b u)) ∧
      ∀ u, columnBound Φ (p u) (n u) = a u - (b u : ℤ) by
    obtain ⟨a,b,ha,hb,eq⟩ := this
    exact (ha.sub hb).congr fun u ↦ by rw [eq];congr;omega
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,_,Run.const E a.toNat,Run.const E (-a).toNat,fun u ↦ ?_⟩
    simp only [columnBound,MvPolynomial.eval_C]; omega
  | add _ _ h f =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    obtain ⟨c,d,hc,hd,l⟩ := f
    refine ⟨_,_,ha.add hc,hb.add hd,fun u ↦ ?_⟩
    unfold columnBound at *
    rw [map_add,e,l]; omega
  | mul_X _ i h =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    fin_cases i
    · refine ⟨_,_,ha.mul hp,hb.mul hp,fun u ↦ ?_⟩
      unfold columnBound at *
      rw [map_mul,e,MvPolynomial.eval_X];simp [sub_mul]
    refine ⟨_,_,ha.mul hn,hb.mul hn,fun u ↦ ?_⟩
    unfold columnBound at *
    rw [map_mul,e,MvPolynomial.eval_X];simp [sub_mul]

private theorem deletedColumns_aux_D_code (h k ω : ℕ) (Φ : MvPolynomial (Fin 2) ℤ)
    (hp : SP E (fun u ↦ .idx (p u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .idx (deletedColumns_aux_D h k ω Φ (p u) (n u))) := by
  refine (Run.const E (K k ω)).mul (Q := fun _ _ ↦ True) ?_
  induction h with
  | zero => exact (Run.one E).congr fun _ ↦ by simp
  | succ m ih =>
    exact (ih.mul ((Run.one E).add (hp.mul (deletedColumns_aux_poly Φ hp hn)))).congr
      fun _ ↦ by rw [pow_succ]

private theorem deletedColumns_aux_integral_code {v : ∀ u, Vec ℤ (n u)}
    (hv : SP E (fun u ↦ .integerVector (v u))) :
    SP E (fun u ↦ .fractions (RowProgram.integral (v u))) :=
  hv.both (hv.len.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by
    simp [RowProgram.integral])

private theorem deletedColumns_aux_pres_code
    (src : SP E (fun u ↦ deletedColumns_aux_input (I u))) :
    SP E (fun u ↦ (RowProgram.pres (I u)).input) := by
  have hn := src.snd.fst.len
  have hp := src.fst.snd.fst.len
  have ident : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (n u) (n u))) :=
    hn.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (n u) (n u)) by
      ext; simp [overQ,Matrix.one_apply])
  have graph : SP E (fun u ↦ .mat (overQ (RowProgram.graph (I u).A))) :=
    stackProgram ident src.fst.snd.fst
  have basis : SP E (fun u ↦ .vec (n u) fun i ↦ .fractions
      (RowProgram.integral ((RowProgram.graph (I u).A).col i))) :=
    hn.vec fun F l hi ↦ deletedColumns_aux_integral_code (v := fun i : Steps n ↦
      (RowProgram.graph (I i.1).A).col i.2) ((graph.pull l).matrixColumn hi)
  have L := src.fst.fst
  have row := src.fst.snd.snd
  exact (Run.yes E).both ((L.fst.both ((deletedColumns_aux_labels_code hp L).both L.snd.snd)).both
    ((Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
      (x := fun u ↦ (I u).l) (y := fun u ↦ (I u).a) src.snd.fst row.fst).both
    ((Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
      (x := fun u ↦ (I u).u) (y := fun u ↦ (I u).b) src.snd.snd row.snd.fst).both
    ((deletedColumns_aux_cost_code hp row.snd.snd).both (basis.both
      (deletedColumns_aux_integral_code (zeroProgram (hn.add hp))))))))

private theorem deletedColumns_aux_reply {r : ∀ u, LinearReply (n u)}
    (h : SP E (fun u ↦ (r u).encode)) :
    SP E (fun u ↦ .pair (.idx (deletedColumns_aux_status (r u))) (deletedColumns_aux_payload (r u))) :=
  h.congr fun u ↦ by cases r u <;> rfl

private theorem deletedColumns_aux_clip {e : Ω → Option ℤ} {a : Ω → ℤ}
    (he : SP E (fun u ↦ .endpoint (e u))) (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .rat (max ((e u).getD (a u)) (a u) : ℤ)) ∧
    SP E (fun u ↦ .rat (min ((e u).getD (a u)) (a u) : ℤ)) := by
  have b := he.fst.holds.iteQ he.snd ha
  have hb : SP E (fun u ↦ .rat ((e u).getD (a u))) := b.congr fun u ↦ by cases e u <;> simp
  constructor
  · exact ((hb.leQ ha).iteQ ha hb).congr fun _ ↦ by simp [max_def]
  exact (hb.minQ ha).congr fun _ ↦ by simp

private theorem deletedColumns_aux_pack_code {r : ∀ u, LinearReply (n u+p u)}
    {lo hi : ∀ u, Vec ℤ (n u+p u)}
    (src : SP E (fun u ↦ deletedColumns_aux_input (I u)))
    (hd : SP E (fun u ↦ .idx (D u))) (hr : SP E (fun u ↦ (r u).encode))
    (hl : SP E (fun u ↦ .integerVector (lo u))) (hu : SP E (fun u ↦ .integerVector (hi u))) :
    SP E (fun u ↦ let B := RowProgram.box (I u) (r u) (lo u) (hi u)
      deletedColumns_aux_pack (I u).A B (B.widthIndex (D u))) := by
  have hn := src.snd.fst.len
  have hp := src.fst.snd.fst.len
  have c : SP E (fun u ↦ .fractions (RowProgram.work (I u).c (r u))) := by
    refine ((((deletedColumns_aux_reply hr).fst.eq (Run.one E)).ite
      src.fst.snd.snd.snd.snd (deletedColumns_aux_integral_code (zeroProgram hn)))).congr fun u ↦ ?_
    cases r u <;> simp [RowProgram.work,deletedColumns_aux_status]
  refine ((((Run.const E 2).mul (hn.add hp)).mul src.fst.fst.fst.len).mul hd).both
    (src.fst.snd.fst.both (src.fst.fst.both (c.both
      ((Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_).both
        (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)))))
  · refine hn.vec fun _ l hi ↦ ?_
    exact (deletedColumns_aux_clip ((src.snd.fst.pull l).get (i := fun i ↦ i.2) hi)
      ((hl.pull l).get (i := fun i ↦ i.2.castAdd (p i.1)) hi)).1
  · refine hn.vec fun _ l hi ↦ ?_
    exact (deletedColumns_aux_clip ((src.snd.snd.pull l).get (i := fun i ↦ i.2) hi)
      ((hu.pull l).get (i := fun i ↦ i.2.castAdd (p i.1)) hi)).2
  · refine hp.vec fun _ l hi ↦ ?_
    exact (deletedColumns_aux_clip ((src.fst.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hi)
      ((hl.pull l).get (i := fun i ↦ i.2.natAdd (n i.1)) ((hn.pull l).add hi))).1
  refine hp.vec fun _ l hi ↦ ?_
  exact (deletedColumns_aux_clip ((src.fst.snd.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hi)
    ((hu.pull l).get (i := fun i ↦ i.2.natAdd (n i.1)) ((hn.pull l).add hi))).2

end

section
variable {Ω : Type 1} {E : Env Ω} {p n D : Ω → ℕ}
    {I : ∀ u, RowProgram.Data (p u) (n u)} {g : Ω → deletedColumns_aux_Group}

private theorem deletedColumns_aux_finish_code {r : ∀ u, LinearReply (n u+p u)}
    {ans : ∀ u, Option (Vec ℤ (n u))}
    (hr : SP E (fun u ↦ (r u).encode)) (ha : SP E (fun u ↦ RowProgram.ans (ans u))) :
    SP E (fun u ↦ .ipAnswer (RowProgram.finish (r u) (ans u))) := by
  have hs := deletedColumns_aux_reply hr
  refine ha.fst.holds.branchOn ?_ ?_
  · intro F l
    let y := fun u : {u // (ans u).isSome = true} ↦ (ans u.1).get u.2
    have he (u) : ans u.val = some (y u) := (Option.some_get u.2).symm
    have hy : SP F (fun u ↦ .integerVector (y u)) :=
      (ha.snd.pull l).congr fun u ↦ by rw [he];rfl
    refine ((hs.fst.pull l).eq (Run.const F 2)).branchOn ?_ ?_
    · intro H s
      let d := fun u ↦ match r u with
        | .unbounded _ _ v => v
        | _ => (0 : Vec ℤ (n u+p u))
      have hd : SP H (fun u ↦ .integerVector (d u.val.val)) := by
        let A := fun u ↦ match r u with
          | .unbounded x y _ => (Value.fractions x,Value.fractions y)
          | _ => (.bit false,.bit false)
        have ht : SP H (fun u ↦ .pair (A u.val.val).1
            (.pair (A u.val.val).2 (.integerVector (d u.val.val)))) := by
          refine (hs.snd.pull (s.trans l)).congr fun u ↦ ?_
          have h := u.property
          cases e : r u.val.val <;> simp [e,deletedColumns_aux_status,deletedColumns_aux_payload,d,A] at h ⊢
        exact ht.snd.snd
      have ray : SP H (fun u ↦ .integerVector (d u.val.val ∘ Fin.castAdd (p u.val.val))) :=
        (hy.len.pull s).vec fun _ k hi ↦
          (hd.pull k).get (i := fun i ↦ i.2.castAdd _) hi
      refine ((Run.yes H).both ((Run.yes H).both ((hy.pull s).both ray))).congr fun u ↦ ?_
      rw [he]
      have h := u.property
      cases e : r u.val.val <;> simp [e,deletedColumns_aux_status,d,RowProgram.finish,
        Value.ipAnswer] at h ⊢
    intro H s
    refine ((Run.yes H).both ((Run.no H).both (hy.pull s))).congr fun u ↦ ?_
    rw [he]
    have h := u.property
    cases e : r u.val.val <;> simp [e,deletedColumns_aux_status,RowProgram.finish,
      Value.ipAnswer] at h ⊢
  intro F l
  refine ((Run.no F).both (Run.no F)).congr fun u ↦ ?_
  rw [Option.not_isSome_iff_eq_none.mp u.2];rfl

private theorem deletedColumns_aux_restrict
    (iso : ∀ u, (I u).L.G ≃+ (g u).G) (hm : ∀ u, AllMinors (I u).A (D u)) :
    ∃ out, RowProgram.uniform g (fun u ↦ .pair (RowProgram.pres (I u)).input
      (.idx (D u))) out ∧ ∀ u, Preprocessed (RowProgram.pres (I u)) (D u) (out u) := by
  obtain ⟨q,d,e,hq⟩ := RowProgram.preprocess
  let P := fun u ↦ RowProgram.pres (I u)
  let x := fun u ↦ Value.pair (P u).input (.idx (D u))
  have a : SP (RowProgram.env x) x := Run.arg _
  have hs : Time (fun u ↦ (x u).words) (fun u ↦ (P u).size+D u) :=
    ((a.fst.snd.snd.snd.snd.snd.fst.len.idx_time.add a.fst.snd.snd.fst.len.idx_time).add
      a.fst.snd.fst.fst.len.idx_time).add a.snd.idx_time
  refine RowProgram.invoke (q := q) hs fun t ↦ ?_
  obtain ⟨C,hC⟩ := hq t.G
  refine ⟨d (Fintype.card t.G),e (Fintype.card t.G),C,fun u eq ↦ ?_⟩
  subst t
  have m := Fintype.card_congr ((I u).L.e.trans (iso u).toEquiv)
  rw [Fintype.card_fin] at m
  rw [← m]
  exact hC (I u) (D u) (iso u) (hm u)

private def deletedColumns_aux_correct {p' n' : ℕ} (I : RowProgram.Data p' n') :=
  BoxOptimum I.L I.c I.A I.l I.u I.a I.b

private theorem deletedColumns_aux_bounded {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (hn : ∀ u, 0 < n u) (iso : ∀ u, (I u).L.G ≃+ (g u).G)
    (ha : ∀ u i j, ((I u).A i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hc : ∀ u, ∃ J R, CorrectPair (I u).A h k ω J R) :
    ∃ ans : ∀ u, Answer (n u),
      RowProgram.uniform g (fun u ↦ deletedColumns_aux_input (I u)) (fun u ↦ .ipAnswer (ans u)) ∧
      ∀ u, deletedColumns_aux_correct (I u) (ans u) := by
  let D := fun u ↦ deletedColumns_aux_D h k ω Φ (p u) (n u)
  have hm (u) : AllMinors (I u).A (D u) := by
    obtain ⟨J,R,he⟩ := hc u
    exact deletedColumns_aux_minors he ho (ha u)
  obtain ⟨out,code,good⟩ := deletedColumns_aux_restrict (I := I) (g := g) iso hm
  choose r lo hi eq ok preserved using good
  let B := fun u ↦ RowProgram.box (I u) (r u) (lo u) (hi u)
  obtain ⟨ans,main,optimal⟩ := deletedColumns_aux_bounded_box (A := fun u ↦ (I u).A)
    (B := B) (g := g) hh hk ho hp hn iso ha hc
    (fun u ↦ RowProgram.width (I u) (preserved u))
  refine ⟨fun u ↦ RowProgram.finish (r u) (ans u),?_,
    fun u ↦ RowProgram.finish_ok (I u) (ok u) (preserved u) (optimal u)⟩
  let x := fun u ↦ deletedColumns_aux_input (I u)
  have a : SP (RowProgram.env x) x := Run.arg _
  have hd := deletedColumns_aux_D_code h k ω Φ a.fst.snd.fst.len a.snd.fst.len
  have init := RowProgram.sp g ((deletedColumns_aux_pres_code a).both hd)
  rw [funext eq] at code
  have start := RowProgram.pair (RowProgram.pair (RowProgram.id g x)
    (RowProgram.sp g hd)) (RowProgram.comp init code)
  let y := fun u ↦ Value.pair (.pair (x u) (.idx (D u))) (.pair (r u).encode
    (.pair (.integerVector (lo u)) (.integerVector (hi u))))
  have f : SP (RowProgram.env y) y := Run.arg _
  have pack := deletedColumns_aux_pack_code (I := I) f.fst.fst f.fst.snd f.snd.fst f.snd.snd.fst f.snd.snd.snd
  have reply := RowProgram.pair (RowProgram.sp g f.snd.fst)
    (RowProgram.comp (RowProgram.sp g pack) main)
  refine RowProgram.comp start (RowProgram.comp reply (RowProgram.sp g ?_))
  have z := Run.arg (RowProgram.env (fun u ↦ Value.pair (r u).encode (RowProgram.ans (ans u))))
  exact deletedColumns_aux_finish_code (r := r) z.fst z.snd

end

private theorem deletedColumns_aux_start {Ω : Type 1} {E : Env Ω} {p : Ω → ℕ}
    {w : ∀ u, Fractions (p u)} (h : Act E E.src)
    (hw : Act E (fun u ↦ .fractions (w u))) (hp : ∀ u, 0 < p u) :
    Act E (fun u ↦ RowProgram.pad (E.src u)) := by
  obtain ⟨_,same⟩ := h
  obtain ⟨_,den⟩ := hw.snd
  have pad := same.pair (den.pair same)
  have first := pad.comp (Seed.Integral.start hp pad.out)
  have dk := first.comp first.out.first
  have unit := dk.comp dk.out.first
  let i := fun u ↦ (⟨0,hp u⟩ : Fin (p u))
  have z : Act E (fun _ ↦ .idx 0) :=
    ⟨_,(unit.pair unit).comp ((unit.pair unit).out.prim .sub .sub (fun _ ↦ rfl) (fun _ ↦ rfl))⟩
  have t : Act E (fun u ↦ .rat ((w u).den (i u))) :=
    (hw.snd.pair z).reg .get .get (fun u ↦ by simp [WithLiterals.Prim.eval,Value.rats,hp u,i])
      (fun u ↦ by simp [Prim.eval,Value.rats,hp u,i])
  have nz (u) : ((w u).den (i u) : ℚ) ≠ 0 := by exact_mod_cast ((w u).pos _).ne'
  have q : Act E (fun _ ↦ .rat 1) :=
    (t.pair t).reg .divQ .divQ (fun u ↦ by simp [WithLiterals.Prim.eval,nz u])
      (fun u ↦ by simp [Prim.eval,nz u])
  obtain ⟨_,one⟩ := q
  exact ⟨_,(unit.pair one).pair same⟩

private theorem deletedColumns_aux_cases {Ω : Type 1} {P : Ω → ℕ → Prop} {C : Ω → Prop} {N z : Ω → ℕ}
    (h : Small (fun u : {u // C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1))
    (k : Small (fun u : {u // ¬ C u} ↦ N u.1) (fun u ↦ P u.1) (fun u ↦ z u.1)) :
    Small N P z := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e, fun u B t ↦ ?_⟩
  by_cases hu : C u
  · exact (hd ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · exact (he ⟨u, hu⟩ B t).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

private theorem deletedColumns_aux_branch {Ω Γ : Type 1} {g : Ω → Γ} {x y : Ω → Value}
    {C : Ω → Prop} [DecidablePred C]
    (test : RowProgram.uniform g x (fun u ↦ .bit (decide (C u))))
    (yes : RowProgram.uniform (fun u : {u // C u} ↦ g u.val)
      (fun u ↦ x u.val) (fun u ↦ y u.val))
    (no : RowProgram.uniform (fun u : {u // ¬C u} ↦ g u.val)
      (fun u ↦ x u.val) (fun u ↦ y u.val)) :
    RowProgram.uniform g x y := by
  obtain ⟨p,test⟩ := test
  obtain ⟨q,yes⟩ := yes
  obtain ⟨r,no⟩ := no
  refine ⟨.branch p q r,?_⟩
  intro ι N P f a ha hx
  obtain ⟨s,he,ht,hw⟩ := test f a ha hx
  obtain ⟨b,hf,bt,bw⟩ := yes (fun i : {i // C (f i)} ↦ ⟨f i.val,i.property⟩)
    a (fun i ↦ ha i.val) ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
  obtain ⟨c,hg,ct,cw⟩ := no (fun i : {i // ¬C (f i)} ↦ ⟨f i.val,i.property⟩)
    a (fun i ↦ ha i.val) ⟨hx.1.pull Subtype.val,hx.2.pull Subtype.val⟩
  let d := fun u ↦ if t : C (f u) then b ⟨u, t⟩ else c ⟨u, t⟩
  have db : (fun u : {u // C (f u)} ↦ d u.1) = b := by
    funext u
    simp [d, u.2]
  have dc : (fun u : {u // ¬ C (f u)} ↦ d u.1) = c := by
    funext u
    simp [d, u.2]
  have td : Time N (fun u ↦ (d u).time) := by
    apply deletedColumns_aux_cases (C := fun i ↦ C (f i))
    · rw [← db] at bt; exact bt
    · rw [← dc] at ct; exact ct
  have wd : Small N P (fun u ↦ (d u).bits) := by
    apply deletedColumns_aux_cases (C := fun i ↦ C (f i))
    · rw [← db] at bw; exact bw
    · rw [← dc] at cw; exact cw
  refine ⟨fun u ↦ (s u).join (d u),?_,(ht.add td).add (.const 1),hw.max wd⟩
  intro u
  change IExec _ _ ((s u).join (d u)) _
  have hh := he u
  dsimp only [Function.comp_apply] at hh
  by_cases hu : C (f u)
  · simp only [decide_eq_true hu] at hh
    rw [show d u = _ from congrFun db ⟨u, hu⟩]
    exact .branchT hh (hf ⟨u, hu⟩)
  · simp only [decide_eq_false hu] at hh
    rw [show d u = _ from congrFun dc ⟨u, hu⟩]
    exact .branchF hh (hg ⟨u, hu⟩)

section
variable {Ω Γ : Type 1} {g : Ω → Γ} {x y : Ω → Value} {s : Ω → ℕ}

private theorem deletedColumns_aux_realize
    (hs : Time s (fun u ↦ (x u).words))
    (seed : Act (RowProgram.env x) (RowProgram.pad ∘ x))
    (prog : RowProgram.uniform g x y) :
    ∃ q, ∀ a, ∃ d e : ℕ, ∀ u, g u = a → ∃ t, IExec q (x u) t (y u) ∧
      t.time ≤ (s u + 2)^d ∧ t.bits ≤ (s u + (x u).width + 2)^e := by
  obtain ⟨p,t,he,ht,e,hw⟩ := seed
  obtain ⟨q,hq⟩ := prog
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨p.comp q,fun a ↦ ?_⟩
  let f := fun u : {u // g u = a} ↦ u.val
  let N := s ∘ f
  let P := fun i b ↦ (x (f i)).width ≤ b
  have fit : Seed.Integral.Fits N P (x ∘ f) := ⟨hs.pull f,Small.budget fun _ _ h ↦ h⟩
  have setup : Seed.Integral.Runs N P (x ∘ f) p (RowProgram.pad ∘ x ∘ f) :=
    ⟨t ∘ f,fun u ↦ he (f u),((fit.1.add (.const 2)).pow d).mono fun i ↦ hd (f i),
      (((fit.1.of_time.add fit.2).add (.const 2)).pow e).mono fun i ↦ hw (f i) _ le_rfl⟩
  obtain ⟨v,hv,ht,e',hw'⟩ := setup.comp (hq f a Subtype.property fit)
  obtain ⟨d',hd'⟩ := ht.bound
  exact ⟨d',e',fun u h ↦ ⟨_,hv ⟨u,h⟩,hd' ⟨u,h⟩,hw' ⟨u,h⟩ _ le_rfl⟩⟩

end

/-! ### Signed inequalities and the interval solver for the requests -/
section
variable {m h k ω : ℕ}

private def deletedColumns_aux_masked (l : Vec (Option ℤ) m) (H : Mat ℤ m n) : Mat ℤ m n :=
  Matrix.of fun i ↦ if (l i).isSome then H i else 0

private def deletedColumns_aux_signed (l u : Vec (Option ℤ) m) (H : Mat ℤ m n) :=
  stack (-deletedColumns_aux_masked l H) (deletedColumns_aux_masked u H)

private def deletedColumns_aux_rightside (l u : Vec (Option ℤ) m) :=
  Fin.append (fun i ↦ -((l i).getD 0)) (fun i ↦ (u i).getD 0)

private def deletedColumns_aux_extra (l u : Vec (Option ℤ) m) (d : Vec ℤ m) :=
  Fin.append (fun i ↦ if (l i).isSome then -d i else 0)
    (fun i ↦ if (u i).isSome then d i else 0)

private theorem deletedColumns_aux_stackL (A : Mat ℤ m n) (B : Mat ℤ p n) (i : Fin m) :
    stack A B (i.castAdd p) = A i := Fin.append_left A B i

private theorem deletedColumns_aux_stackR (A : Mat ℤ m n) (B : Mat ℤ p n) (i : Fin p) :
    stack A B (i.natAdd m) = B i := Fin.append_right A B i

private theorem deletedColumns_aux_neg_row (A : Mat ℤ m n) (i : Fin m) : (-A) i = -A i := rfl

private theorem deletedColumns_aux_mask_row (l : Vec (Option ℤ) m) (H : Mat ℤ m n) (i : Fin m) :
    deletedColumns_aux_masked l H i = if (l i).isSome then H i else 0 := rfl

private theorem deletedColumns_aux_signed_minors {D : ℕ} {H : Mat ℤ m n} (h : AllMinors H D)
    (l u : Vec (Option ℤ) m) : AllMinors (deletedColumns_aux_signed l u H) D := by
  let M := stack (deletedColumns_aux_masked l H) (deletedColumns_aux_masked u H)
  let s := Fin.append (fun _ : Fin m ↦ (-1 : ℤ)) (fun _ : Fin m ↦ (1 : ℤ))
  have hm : AllMinors M D := by
    apply Extra.with_zero_rows h
    intro i
    cases i using Fin.addCases <;> rename_i i
    · by_cases hi : (l i).isSome
      · exact Or.inl ⟨i,by simp only [M,deletedColumns_aux_stackL,deletedColumns_aux_mask_row];simp [hi]⟩
      exact Or.inr (by simp only [M,deletedColumns_aux_stackL,deletedColumns_aux_mask_row];simp [hi])
    by_cases hi : (u i).isSome
    · exact Or.inl ⟨i,by simp only [M,deletedColumns_aux_stackR,deletedColumns_aux_mask_row];simp [hi]⟩
    exact Or.inr (by simp only [M,deletedColumns_aux_stackR,deletedColumns_aux_mask_row];simp [hi])
  have eq : deletedColumns_aux_signed l u H = Matrix.of fun i j ↦ s i * M i j := by
    ext i j
    change stack _ _ i j = s i * stack _ _ i j
    cases i using Fin.addCases <;> simp only [s,deletedColumns_aux_stackL,deletedColumns_aux_stackR,
      Fin.append_left,Fin.append_right,deletedColumns_aux_neg_row] <;> simp
  rw [eq]
  exact Extra.signed hm s (by rw [Fin.forall_fin_add];simp only [s,Fin.append_left,Fin.append_right];simp)

private theorem deletedColumns_aux_signed_iff (H : Mat ℤ m n) (l u : Vec (Option ℤ) m)
    (d : Vec ℤ m) (x : Vec ℤ n) (t : ℤ) :
    let F := deletedColumns_aux_signed l u H
    let a := deletedColumns_aux_extra l u d
    let b := deletedColumns_aux_rightside l u
    ((∀ i, (F *ᵥ x) i + t * a i ≤ b i) ↔ Within l u (H *ᵥ x + t • d)) ∧
    ((∀ i, (F *ᵥ x) i + t * a i ≤ 0) ↔ Recedes l u (H *ᵥ x + t • d)) := by
  dsimp only
  simp only [Fin.forall_fin_add,Within,Recedes,deletedColumns_aux_signed,
    deletedColumns_aux_extra,deletedColumns_aux_rightside,mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.append_left,Fin.append_right,deletedColumns_aux_stackL,
    deletedColumns_aux_stackR,deletedColumns_aux_neg_row,deletedColumns_aux_mask_row]
  constructor <;> apply and_congr <;> apply forall_congr' <;> intro i
  all_goals cases l i <;> cases u i <;> simp [dotProduct,Finset.sum_neg_distrib] <;> omega

private theorem deletedColumns_aux_rank_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    {A B : Matrix ι κ ℤ} (h : ∀ i, B i = A i ∨ B i = 0) :
    (overQ B).rank ≤ (overQ A).rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases h i with e|e
  · exact Submodule.subset_span ⟨i,by ext j;simp [overQ,row,e]⟩
  rw [show (overQ B).row i = 0 from by ext j;simp [overQ,row,e]]
  exact Submodule.zero_mem _

private theorem deletedColumns_aux_mask_correct {A B : Mat ℤ p n}
    {J : Finset (Fin n)} {R : Finset (Fin p)} (hc : CorrectPair A h k ω J R)
    (mask : ∀ i, B i = A i ∨ B i = 0) : CorrectPair B h k ω J R := by
  have row (S : Finset (Fin p)) (i : S) :
      Near.restrict B S Jᶜ i = Near.restrict A S Jᶜ i ∨ Near.restrict B S Jᶜ i = 0 := by
    rcases mask i with he|he
    · exact Or.inl (by ext j;simp [Near.restrict,he])
    exact Or.inr (by ext j;simp [Near.restrict,he])
  have sub {D : ℕ} {S : Finset (Fin p)} (ha : AllMinors (Near.restrict A S Jᶜ) D) :
      AllMinors (Near.restrict B S Jᶜ) D :=
    Extra.with_zero_rows ha fun i ↦ (row S i).imp_left fun e ↦ ⟨i,e⟩
  refine ⟨⟨le_trans (deletedColumns_aux_rank_zero ?_) hc.1.1,
    le_trans (deletedColumns_aux_rank_zero (row R)) hc.1.2.1,?_⟩,fun i hi ↦ sub (hc.2 i hi)⟩
  · intro i
    rcases mask i with he|he
    · exact Or.inl (by ext j;simp [he])
    exact Or.inr (by ext j;simp [he])
  intro t f g _ _
  rw [sign_iff_abs_le,← Int.natCast_natAbs]
  exact_mod_cast sub (Extra.tu_all hc.1.2.2) t f g

private abbrev deletedColumns_aux_dim (p n : ℕ) := (n+p)+(n+p)

private def deletedColumns_aux_active (F : Mat ℤ m n) (b : Vec ℤ m) :=
  ∀ i, F i = 0 → 0 ≤ b i

private def deletedColumns_aux_recLo (F : Mat ℤ (m+m) n) (b : Vec ℤ (m+m)) (i : Fin m) :=
  if F (i.castAdd m) = 0 then none else some (-b (i.castAdd m))

private def deletedColumns_aux_recHi (F : Mat ℤ (m+m) n) (b : Vec ℤ (m+m)) (i : Fin m) :=
  if F (i.natAdd m) = 0 then none else some (b (i.natAdd m))

private def deletedColumns_aux_recA (F : Mat ℤ (deletedColumns_aux_dim p n) n) : Mat ℤ p n :=
  Matrix.of fun i ↦ let j := i.natAdd n
    if F (j.natAdd (n+p)) = 0 then -F (j.castAdd (n+p)) else F (j.natAdd (n+p))

private theorem deletedColumns_aux_rec_row (F : Mat ℤ (deletedColumns_aux_dim p n) n) (i : Fin p) :
    deletedColumns_aux_recA F i = let j := i.natAdd n
      if F (j.natAdd (n+p)) = 0 then -F (j.castAdd (n+p)) else F (j.natAdd (n+p)) := rfl

private def deletedColumns_aux_recover (L : Labelling.{0} n)
    (F : Mat ℤ (deletedColumns_aux_dim p n) n) (b : Vec ℤ (deletedColumns_aux_dim p n))
    (c : Fractions n) : RowProgram.Data p n :=
  ⟨L,c,deletedColumns_aux_recA F,deletedColumns_aux_recLo F b ∘ Fin.castAdd p,
    deletedColumns_aux_recHi F b ∘ Fin.castAdd p,
    deletedColumns_aux_recLo F b ∘ Fin.natAdd n,deletedColumns_aux_recHi F b ∘ Fin.natAdd n⟩

private theorem deletedColumns_aux_signed_rows (l u : Vec (Option ℤ) m) (H : Mat ℤ m n) (i : Fin m) :
    let F := deletedColumns_aux_signed l u H
    (F (i.castAdd m) = -H i ∨ F (i.castAdd m) = 0) ∧
    (F (i.natAdd m) = H i ∨ F (i.natAdd m) = 0) := by
  simp only [deletedColumns_aux_signed,deletedColumns_aux_stackL,deletedColumns_aux_stackR,
    deletedColumns_aux_neg_row,deletedColumns_aux_mask_row]
  cases l i <;> cases u i <;> simp

private theorem deletedColumns_aux_rec_rows {A : Mat ℤ p n}
    (l u : Vec (Option ℤ) (n+p)) :
    let F := deletedColumns_aux_signed l u (RowProgram.graph A)
    (∀ i, deletedColumns_aux_recA F i = A i ∨ deletedColumns_aux_recA F i = 0) ∧
    (∀ i : Fin (n+p), (F (i.castAdd (n+p)) = 0 ∨
      F (i.castAdd (n+p)) = -(RowProgram.graph (deletedColumns_aux_recA F) i)) ∧
      (F (i.natAdd (n+p)) = 0 ∨
        F (i.natAdd (n+p)) = RowProgram.graph (deletedColumns_aux_recA F) i)) := by
  intro F
  have spec (i : Fin p) :
      (F ((i.natAdd n).castAdd (n+p)) = -A i ∨ F ((i.natAdd n).castAdd (n+p)) = 0) ∧
      (F ((i.natAdd n).natAdd (n+p)) = A i ∨ F ((i.natAdd n).natAdd (n+p)) = 0) := by
    simpa only [F,RowProgram.graph,deletedColumns_aux_stackR] using
      deletedColumns_aux_signed_rows l u (RowProgram.graph A) (i.natAdd n)
  constructor
  · intro i
    simp only [deletedColumns_aux_rec_row]
    split
    · rcases (spec i).1 with e|e <;> simp [e]
    exact (spec i).2
  intro i
  cases i using Fin.addCases with
  | left j =>
    have t := deletedColumns_aux_signed_rows l u (RowProgram.graph A) (j.castAdd p)
    simpa only [F,RowProgram.graph,deletedColumns_aux_stackL,or_comm] using t
  | right i =>
    have t := spec i
    simp only [RowProgram.graph,deletedColumns_aux_stackR,deletedColumns_aux_rec_row]
    rcases t with ⟨a|a,b|b⟩ <;> rw [a,b] <;> simp

end

section
variable {m : ℕ}

private theorem deletedColumns_aux_rec_iff {F : Mat ℤ (m+m) n} {H : Mat ℤ m n}
    {b : Vec ℤ (m+m)} (ok : deletedColumns_aux_active F b)
    (rows : ∀ i : Fin m, (F (i.castAdd m) = 0 ∨ F (i.castAdd m) = -H i) ∧
      (F (i.natAdd m) = 0 ∨ F (i.natAdd m) = H i)) (x : Vec ℤ n) :
    (F *ᵥ x ≤ b ↔ Within (deletedColumns_aux_recLo F b) (deletedColumns_aux_recHi F b) (H *ᵥ x)) ∧
    (F *ᵥ x ≤ 0 ↔ Recedes (deletedColumns_aux_recLo F b) (deletedColumns_aux_recHi F b) (H *ᵥ x)) := by
  simp only [Pi.le_def,Fin.forall_fin_add,Within,Recedes,mulVec,Pi.zero_apply,
    deletedColumns_aux_recLo,deletedColumns_aux_recHi]
  constructor <;> apply and_congr <;> apply forall_congr' <;> intro i
  · by_cases hi : F (i.castAdd m) = 0
    · simp [hi,ok _ hi]
    rw [ite_eq_right hi,(rows i).1.resolve_left hi]
    simp [dotProduct,Finset.sum_neg_distrib];omega
  · by_cases hi : F (i.natAdd m) = 0
    · rw [ite_eq_left hi,hi];simpa using ok _ hi
    rw [ite_eq_right hi,(rows i).2.resolve_left hi]
    simp
  · by_cases hi : F (i.castAdd m) = 0
    · simp [hi]
    rw [ite_eq_right hi,(rows i).1.resolve_left hi]
    simp [dotProduct,Finset.sum_neg_distrib]
  by_cases hi : F (i.natAdd m) = 0
  · rw [ite_eq_left hi,hi];simp
  rw [ite_eq_right hi,(rows i).2.resolve_left hi]
  simp

private theorem deletedColumns_aux_graph_box (A : Mat ℤ p n) (l u : Vec (Option ℤ) (n+p))
    (x : Vec ℤ n) :
    (Within l u (RowProgram.graph A *ᵥ x) ↔
      Within (l ∘ Fin.natAdd n) (u ∘ Fin.natAdd n) (A *ᵥ x) ∧
      Within (l ∘ Fin.castAdd p) (u ∘ Fin.castAdd p) x) ∧
    (Recedes l u (RowProgram.graph A *ᵥ x) ↔
      Recedes (l ∘ Fin.natAdd n) (u ∘ Fin.natAdd n) (A *ᵥ x) ∧
      Recedes (l ∘ Fin.castAdd p) (u ∘ Fin.castAdd p) x) := by
  have eq : RowProgram.graph A *ᵥ x = Fin.append x (A *ᵥ x) := by
    ext i
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left,RowProgram.graph,mulVec,deletedColumns_aux_stackL]
      exact congrFun (one_mulVec x) j
    | right i => rw [Fin.append_right,RowProgram.graph,mulVec,deletedColumns_aux_stackR];rfl
  rw [eq]
  simp only [Within,Recedes,Fin.forall_fin_add,Function.comp_apply,Fin.append_left,Fin.append_right]
  tauto

private theorem deletedColumns_aux_rec_ok (L : Labelling.{0} n) (c : Fractions n)
    (A : Mat ℤ p n) (l u : Vec (Option ℤ) (n+p)) (b : Vec ℤ (deletedColumns_aux_dim p n))
    (ans : Answer n) :
    let F : Mat ℤ (deletedColumns_aux_dim p n) n := deletedColumns_aux_signed l u (RowProgram.graph A)
    deletedColumns_aux_correct (deletedColumns_aux_recover L F b c) ans →
      (ordinary L F b c).problem.Correct (if deletedColumns_aux_active F b then ans else .infeasible) := by
  intro F h
  by_cases ok : deletedColumns_aux_active F b
  · erw [ite_eq_left ok]
    have eq (x) := deletedColumns_aux_rec_iff ok (deletedColumns_aux_rec_rows (A := A) l u).2 x
    have rel (x) := deletedColumns_aux_graph_box (deletedColumns_aux_recA F)
      (deletedColumns_aux_recLo F b) (deletedColumns_aux_recHi F b) x
    let I := deletedColumns_aux_recover L F b c
    have feas (x) : (ordinary L F b c).problem.Feasible x ↔ RowProgram.feasible I x := by
      change (F *ᵥ x ≤ b ∧ (∀ i, false = true → _) ∧ Within (fun _ ↦ none) (fun _ ↦ none) x ∧
        evaluate L.γ x = L.r) ↔ _
      rw [(eq x).1,(rel x).1]
      simp [Within,RowProgram.feasible,I,deletedColumns_aux_recover]
      intros;rfl
    have ray (x) : (ordinary L F b c).problem.Direction x ↔
        (Recedes I.a I.b (I.A *ᵥ x) ∧ Recedes I.l I.u x) ∧ evaluate L.γ x = 0 := by
      change (F *ᵥ x ≤ 0 ∧ (∀ i, false = true → _) ∧ Recedes (fun _ ↦ none) (fun _ ↦ none) x ∧
        evaluate L.γ x = 0) ↔ _
      rw [(eq x).2,(rel x).2]
      simp [Recedes,I,deletedColumns_aux_recover]
    cases ans with
    | infeasible => exact fun x hx ↦ h x ((feas x).mp hx)
    | optimal x => exact ⟨(feas x).mpr h.1,fun y hy ↦ h.2 y ((feas y).mp hy)⟩
    | unbounded x z => exact ⟨(feas x).mpr h.1,(ray z).mpr h.2.1,h.2.2⟩
  erw [ite_eq_right ok]
  intro x hx
  apply ok
  intro i hi
  have t := hx.1 i
  change (F *ᵥ x) i ≤ b i at t
  simpa [mulVec,dotProduct,hi] using t

end

section
variable {Ω : Type 1} {E : Env Ω} {p n m : Ω → ℕ}

private theorem deletedColumns_aux_zero_test {v : ∀ u, Vec ℤ (n u)}
    (hv : SP E (fun u ↦ .integerVector (v u))) :
    SP E (fun u ↦ .bit (decide (v u = 0))) := by
  refine (hv.len.all (R := fun u i ↦ v u i = 0) ?_).iff fun _ ↦ funext_iff.symm
  intro D l hi
  exact (((hv.pull l).entry hi).eqQ (Run.zeroQ D)).iff fun _ ↦ by simp

private theorem deletedColumns_aux_active_code {F : ∀ u, Mat ℤ (m u) (n u)}
    {b : ∀ u, Vec ℤ (m u)} (hf : SP E (fun u ↦ .integerMatrix (F u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .bit (decide (deletedColumns_aux_active (F u) (b u)))) := by
  refine (hf.len.all (R := fun u i ↦ F u i = 0 → 0 ≤ b u i) ?_).iff fun _ ↦ Iff.rfl
  intro D l hi
  have h := deletedColumns_aux_zero_test ((hf.pull l).get (i := fun i ↦ i.2) hi)
  exact (h.imp ((Run.zeroQ D).leQ ((hb.pull l).entry hi))).congr fun _ ↦ by simp

private theorem deletedColumns_aux_half
    (h : SP E (fun u ↦ .idx (m u+m u))) : SP E (fun u ↦ .idx (m u)) := by
  let R := fun u (i : Fin (m u+m u+1)) ↦ i.val+i.val = m u+m u
  have e : ∀ u, ∃ i, R u i := fun u ↦ ⟨⟨m u,by omega⟩,rfl⟩
  refine ((h.add (Run.one E)).selectIndex (R := R) e fun _ l hi ↦
    (hi.add hi).eq (h.pull l)).congr fun u ↦ ?_
  have hh := pick_spec (e u)
  unfold R at hh
  congr;omega

private theorem deletedColumns_aux_rec_ends {F : ∀ u, Mat ℤ (m u+m u) (n u)}
    {b : ∀ u, Vec ℤ (m u+m u)} (hf : SP E (fun u ↦ .integerMatrix (F u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) :
    SP E (fun u ↦ .ends (deletedColumns_aux_recLo (F u) (b u))) ∧
    SP E (fun u ↦ .ends (deletedColumns_aux_recHi (F u) (b u))) := by
  have hm := deletedColumns_aux_half hf.len
  constructor
  · refine hm.vec fun D l hi ↦ ?_
    have z := deletedColumns_aux_zero_test
      ((hf.pull l).get (i := fun i ↦ i.2.castAdd _) hi)
    have v := (hb.pull l).entry (j := fun i ↦ i.2.castAdd _) hi
    refine (z.ite ((Run.no D).both (Run.zeroQ D)) ((Run.yes D).both v.negQ)).congr fun i ↦ ?_
    unfold deletedColumns_aux_recLo
    split <;> simp_all only [Value.endpoint,Option.isSome_none,Option.isSome_some,
      Option.getD_none,Option.getD_some,Int.cast_zero,Int.cast_neg]
  refine hm.vec fun D l hi ↦ ?_
  have j := (hm.pull l).add hi
  have z := deletedColumns_aux_zero_test
    ((hf.pull l).get (i := fun i ↦ i.2.natAdd (m i.1)) j)
  have v := (hb.pull l).entry (j := fun i ↦ i.2.natAdd (m i.1)) j
  refine (z.ite ((Run.no D).both (Run.zeroQ D)) ((Run.yes D).both v)).congr fun i ↦ ?_
  unfold deletedColumns_aux_recHi
  split <;> simp_all only [Value.endpoint,Option.isSome_none,Option.isSome_some,
    Option.getD_none,Option.getD_some,Int.cast_zero]

private theorem deletedColumns_aux_recover_code {F : ∀ u, Mat ℤ (deletedColumns_aux_dim (p u) (n u)) (n u)}
    {b : ∀ u, Vec ℤ (deletedColumns_aux_dim (p u) (n u))}
    {L : ∀ u, Labelling.{0} (n u)} {c : ∀ u, Fractions (n u)}
    (h : SP E (fun u ↦ (ordinary (L u) (F u) (b u) (c u)).input)) :
    SP E (fun u ↦ deletedColumns_aux_input (deletedColumns_aux_recover (L u) (F u) (b u) (c u))) := by
  have hf : SP E (fun u ↦ .integerMatrix (F u)) := h.snd.fst
  have hn : SP E (fun u ↦ .idx (n u)) := h.snd.snd.snd.fst.len
  have hm := deletedColumns_aux_half (m := fun u ↦ n u+p u) hf.len
  have hp : SP E (fun u ↦ .idx (p u)) := (hm.sub hn).congr fun u ↦ by simp
  have A : SP E (fun u ↦ .integerMatrix (deletedColumns_aux_recA (F u))) := by
    refine hp.vec fun D l hi ↦ ?_
    have j := (hn.pull l).add hi
    have a := (hf.pull l).get (i := fun i ↦ (i.2.natAdd (n i.1)).castAdd _) j
    have b := (hf.pull l).get (i := fun i ↦ (i.2.natAdd (n i.1)).natAdd (n i.1+p i.1)) ((hm.pull l).add j)
    refine ((deletedColumns_aux_zero_test b).ite (negProgram a) b).congr fun i ↦ ?_
    rw [deletedColumns_aux_rec_row]
    dsimp only
    split <;> rfl
  obtain ⟨lo,hi⟩ := deletedColumns_aux_rec_ends (m := fun u ↦ n u+p u) hf h.snd.snd.fst
  exact (h.fst.both (A.both ((hp.vec fun _ l t ↦
    (lo.pull l).get (i := fun i ↦ i.2.natAdd _) ((hn.pull l).add t)).both
    ((hp.vec fun _ l t ↦ (hi.pull l).get (i := fun i ↦ i.2.natAdd _) ((hn.pull l).add t)).both
      h.snd.snd.snd)))).both ((hn.vec fun _ l t ↦
    (lo.pull l).get (i := fun i ↦ i.2.castAdd _) t).both (hn.vec fun _ l t ↦
    (hi.pull l).get (i := fun i ↦ i.2.castAdd _) t))

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {g : Ω → deletedColumns_aux_Group}
    {A : ∀ u, Mat ℤ (p u) (n u)} {l r : ∀ u, Vec (Option ℤ) (n u+p u)}
    {L : ∀ u, Labelling.{0} (n u)} {c : ∀ u, Fractions (n u)}
    {b : ∀ u, Vec ℤ (deletedColumns_aux_dim (p u) (n u))}
    {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}

/-- A zero inequality with a negative right-hand side rules out all points.
Otherwise a nonzero side of a signed pair recovers the original row up to sign.
If both sides vanish, replacing the row by zero preserves the deletion promise. -/
private theorem deletedColumns_aux_request_solver
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (hn : ∀ u, 0 < n u) (iso : ∀ u, (L u).G ≃+ (g u).G)
    (ha : ∀ u i j, (A u i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat)
    (hc : ∀ u, ∃ J R, CorrectPair (A u) h k ω J R) :
    let S := fun u ↦ ordinary (L u)
      (deletedColumns_aux_signed (l u) (r u) (RowProgram.graph (A u))) (b u) (c u)
    ∃ (ans : ∀ u, Answer (n u)) (base : ICode) (d e : deletedColumns_aux_Group → ℕ),
      (∀ u, (S u).problem.Correct (ans u)) ∧
      ∀ u, ∃ t, IExec base (S u).input t (.ipAnswer (ans u)) ∧
        t.time ≤ ((S u).size + 2)^d (g u) ∧
        t.bits ≤ ((S u).size + (S u).input.width + 2)^e (g u) := by
  intro S
  let F := fun u ↦ deletedColumns_aux_signed (l u) (r u) (RowProgram.graph (A u))
  let I := fun u ↦ deletedColumns_aux_recover (L u) (F u) (b u) (c u)
  have mask := fun u ↦ (deletedColumns_aux_rec_rows (A := A u) (l u) (r u)).1
  have small (u) (i j) : ((I u).A i j).natAbs ≤ (columnBound Φ (p u) (n u)).toNat := by
    change (deletedColumns_aux_recA (F u) i j).natAbs ≤ _
    rcases mask u i with he|he
    · exact (congrArg Int.natAbs (congrFun he j)).trans_le (ha u i j)
    rw [show deletedColumns_aux_recA (F u) i = 0 from he]; simp
  have corr (u) : ∃ J R, CorrectPair (I u).A h k ω J R := by
    obtain ⟨J,R,hr⟩ := hc u
    exact ⟨J,R,deletedColumns_aux_mask_correct hr (mask u)⟩
  obtain ⟨ans,main,ok⟩ := deletedColumns_aux_bounded (I := I) (g := g) hh hk ho hp hn iso small corr
  let x := fun u ↦ (S u).input
  have a : SP (RowProgram.env x) x := Run.arg _
  have recov := deletedColumns_aux_recover_code (F := F) (b := b) (L := L) (c := c) a
  have response := RowProgram.comp (RowProgram.sp g recov) main
  let result := fun u ↦ if deletedColumns_aux_active (F u) (b u) then ans u else Answer.infeasible
  have prog : RowProgram.uniform g x (fun u ↦ .ipAnswer (result u)) := by
    have good := deletedColumns_aux_active_code (F := F) (b := b) a.snd.fst a.snd.snd.fst
    refine RowProgram.comp (RowProgram.pair (RowProgram.sp g good) response)
      (RowProgram.sp g ?_)
    have v := Run.arg (RowProgram.env (fun u ↦ Value.pair
      (.bit (decide (deletedColumns_aux_active (F u) (b u)))) (.ipAnswer (ans u))))
    refine (v.fst.ite v.snd ((Run.no _).both (Run.no _))).congr fun u ↦ ?_
    unfold result
    split <;> rfl
  have seed : Act (RowProgram.env x) (RowProgram.pad ∘ x) := by
    have hy : Act (RowProgram.env x) (fun u ↦ .pair (L u).input
        (.pair (.integerMatrix (F u)) (.pair (.integerVector (b u)) (.fractions (c u))))) :=
      Act.arg _ rfl
    exact deletedColumns_aux_start (E := RowProgram.env x) (w := c) hy hy.snd.snd.snd hn
  obtain ⟨base,code⟩ := deletedColumns_aux_realize (Rows.words.pull S) seed prog
  choose d e hrun using code
  refine ⟨result,base,d,e,fun u ↦ ?_,fun u ↦ hrun (g u) u rfl⟩
  exact deletedColumns_aux_rec_ok (L u) (c u) (A u) (l u) (r u) (b u) (ans u) (ok u)

end

section
variable (I : RowProgram.Data p n) (j : Fin n)

private def deletedColumns_aux_pin (v : Vec (Option ℤ) n) := Function.update v j (some 0)

private abbrev deletedColumns_aux_l := Fin.append (deletedColumns_aux_pin j I.l) I.a
private abbrev deletedColumns_aux_u := Fin.append (deletedColumns_aux_pin j I.u) I.b
private abbrev deletedColumns_aux_H := RowProgram.graph (deletedColumns_aux_omit I.A j)
private abbrev deletedColumns_aux_d := Fin.append (0 : Vec ℤ n) (I.A.col j)

private def deletedColumns_aux_last (c : Fractions n) (j : Fin n) : Fractions 1 :=
  ⟨fun _ ↦ c.num j,fun _ ↦ c.den j,fun _ ↦ c.pos j⟩

private abbrev deletedColumns_aux_adjoin (D : ℕ) : Column (deletedColumns_aux_dim p n) n :=
  let l := deletedColumns_aux_l I j
  let u := deletedColumns_aux_u I j
  ⟨I.L,deletedColumns_aux_signed l u (deletedColumns_aux_H I j),deletedColumns_aux_rightside l u,
    I.c,deletedColumns_aux_extra l u (deletedColumns_aux_d I j),I.L.γ j,
    deletedColumns_aux_last I.c j,I.l j,I.u j,D⟩

private def deletedColumns_aux_combine (y : Vec ℤ (n+1)) : Vec ℤ n :=
  (y ∘ Fin.castSucc) + Pi.single j (y (Fin.last n))

private def deletedColumns_aux_attach (x : Vec ℤ n) : Vec ℤ (n+1) :=
  Fin.snoc (α := fun _ ↦ ℤ) (Function.update x j 0) (x j)

private theorem deletedColumns_aux_attach_spec (x : Vec ℤ n) :
    deletedColumns_aux_attach j x j.castSucc = 0 ∧
    deletedColumns_aux_combine j (deletedColumns_aux_attach j x) = x := by
  constructor
  · simp [deletedColumns_aux_attach]
  ext i
  by_cases he : i = j <;> simp [deletedColumns_aux_combine,deletedColumns_aux_attach,
    he]

private theorem deletedColumns_aux_combine_cost {G : Type} [AddCommGroup G] (c : Vec G n)
    (y : Vec ℤ (n+1)) :
    evaluate c (deletedColumns_aux_combine j y) =
      evaluate c (y ∘ Fin.castSucc) + y (Fin.last n) • c j := by
  simp only [evaluate,deletedColumns_aux_combine,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  simp

private theorem deletedColumns_aux_combine_rows (x : Vec ℤ n) (t : ℤ) (hx : x j = 0) :
    deletedColumns_aux_H I j *ᵥ x + t • deletedColumns_aux_d I j =
      Fin.append x (I.A *ᵥ (x + Pi.single j t)) := by
  ext i
  cases i using Fin.addCases with
  | left i =>
    simp only [Pi.add_apply,Pi.smul_apply,deletedColumns_aux_H,RowProgram.graph,
      deletedColumns_aux_d,Fin.append_left,Pi.zero_apply,smul_zero,add_zero,mulVec,deletedColumns_aux_stackL]
    exact congrFun (one_mulVec x) i
  | right i =>
    have eq : deletedColumns_aux_omit I.A j *ᵥ x = I.A *ᵥ x := by
      ext a
      simp only [mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro b _
      by_cases he : b = j <;> simp [deletedColumns_aux_omit,he,hx]
    rw [Fin.append_right,Pi.add_apply,Pi.smul_apply,deletedColumns_aux_d,Fin.append_right,
      mulVec_add,mulVec_single,op_smul_eq_smul,← eq]
    simp only [deletedColumns_aux_H,RowProgram.graph,mulVec,deletedColumns_aux_stackR]
    rfl

private theorem deletedColumns_aux_pin_iff (v : Vec (Option ℤ) n) (x : Vec ℤ n) (t : ℤ)
    (f : ℤ → ℤ → Prop) (z : ℤ → ℤ) (hz : z 0 = 0) (hx : x j = 0) (hf : f 0 0) :
    ((∀ i b, deletedColumns_aux_pin j v i = some b → f (z b) (x i)) ∧
      (∀ b, v j = some b → f (z b) t)) ↔
    (∀ i b, v i = some b → f (z b) ((x + Pi.single j t : Vec ℤ n) i)) := by
  constructor
  · rintro ⟨h,k⟩ i b hi
    by_cases e : i = j
    · subst i;simpa [hx] using k _ hi
    simpa [Pi.single_apply,e] using h i b (by simpa [deletedColumns_aux_pin,e] using hi)
  intro h
  refine ⟨fun i b hi ↦ ?_,fun b hb ↦ by simpa [hx] using h j b hb⟩
  by_cases e : i = j
  · subst i
    simp [deletedColumns_aux_pin] at hi
    rw [← hi,hz,hx];exact hf
  simpa [Pi.single_apply,e] using h i b (by simpa [deletedColumns_aux_pin,e] using hi)

private theorem deletedColumns_aux_joint (x : Vec ℤ n) (t : ℤ) :
    let v := deletedColumns_aux_H I j *ᵥ x + t • deletedColumns_aux_d I j
    let l := deletedColumns_aux_l I j
    let u := deletedColumns_aux_u I j
    let y := x + Pi.single j t
    ((Within l u v ∧ (∀ b, I.l j = some b → b ≤ t) ∧ (∀ b, I.u j = some b → t ≤ b)) ↔
      x j = 0 ∧ Within I.a I.b (I.A *ᵥ y) ∧ Within I.l I.u y) ∧
    ((Recedes l u v ∧ (∀ b, I.l j = some b → 0 ≤ t) ∧ (∀ b, I.u j = some b → t ≤ 0)) ↔
      x j = 0 ∧ Recedes I.a I.b (I.A *ᵥ y) ∧ Recedes I.l I.u y) := by
  intro v l u y
  have hl : l (j.castAdd p) = some 0 := by simp [l,deletedColumns_aux_l,deletedColumns_aux_pin]
  have hu : u (j.castAdd p) = some 0 := by simp [u,deletedColumns_aux_u,deletedColumns_aux_pin]
  have hv : v (j.castAdd p) = x j := by
    simp only [v,Pi.add_apply,Pi.smul_apply,deletedColumns_aux_H,RowProgram.graph,
      deletedColumns_aux_d,Fin.append_left,Pi.zero_apply,smul_zero,add_zero,mulVec,deletedColumns_aux_stackL]
    exact congrFun (one_mulVec x) j
  by_cases hx : x j = 0
  · have eq : v = Fin.append x (I.A *ᵥ y) := deletedColumns_aux_combine_rows I j x t hx
    rw [eq]
    have a := deletedColumns_aux_pin_iff j I.l x t (· ≤ ·) id rfl hx le_rfl
    have b := deletedColumns_aux_pin_iff j I.u x t (fun a b ↦ b ≤ a) id rfl hx le_rfl
    have c := deletedColumns_aux_pin_iff j I.l x t (· ≤ ·) (fun _ ↦ 0) rfl hx le_rfl
    have d := deletedColumns_aux_pin_iff j I.u x t (fun a b ↦ b ≤ a) (fun _ ↦ 0) rfl hx le_rfl
    simp only [Within,Recedes,l,u,deletedColumns_aux_l,deletedColumns_aux_u,Fin.forall_fin_add,
      Fin.append_left,Fin.append_right,hx,true_and,y]
    simp only [id_eq] at a b
    constructor
    · rw [← a,← b]; apply Iff.of_eq; ac_rfl
    rw [← c,← d]; apply Iff.of_eq; ac_rfl
  have no : ¬ Within l u v := fun h ↦ hx (hv.symm.trans
    (le_antisymm (h.2 _ _ hu) (h.1 _ _ hl)))
  have no' : ¬ Recedes l u v := fun h ↦ hx (hv.symm.trans
    (le_antisymm (h.2 _ _ hu) (h.1 _ _ hl)))
  simp only [no,no',hx,false_and,and_self]

end

section
variable (I : RowProgram.Data p n) (j : Fin n)

private def deletedColumns_aux_map {m : ℕ} (f : Vec ℤ n → Vec ℤ m) : Answer n → Answer m
  | .infeasible => .infeasible
  | .optimal x => .optimal (f x)
  | .unbounded x d => .unbounded (f x) (f d)

private theorem deletedColumns_aux_adjoin_ok (D : ℕ) (ans : Answer (n+1))
    (ok : (deletedColumns_aux_adjoin I j D).Correct ans) :
    deletedColumns_aux_correct I (deletedColumns_aux_map (deletedColumns_aux_combine j) ans) := by
  let X := deletedColumns_aux_adjoin I j D
  let P := fun y : Vec ℤ (n+1) ↦
    let x := y ∘ Fin.castSucc
    let t := y (Fin.last n)
    (∀ i, (X.F *ᵥ x) i + t * X.Fₜ i ≤ X.b i) ∧
      (∀ b, I.l j = some b → b ≤ t) ∧ (∀ b, I.u j = some b → t ≤ b) ∧
      evaluate I.L.γ x + t • I.L.γ j = I.L.r
  let Q := fun y : Vec ℤ (n+1) ↦
    let x := y ∘ Fin.castSucc
    let t := y (Fin.last n)
    (∀ i, (X.F *ᵥ x) i + t * X.Fₜ i ≤ 0) ∧
      (∀ b, I.l j = some b → 0 ≤ t) ∧ (∀ b, I.u j = some b → t ≤ 0) ∧
      evaluate I.L.γ x + t • I.L.γ j = 0
  let cost := fun y : Vec ℤ (n+1) ↦ evaluate I.c.val (y ∘ Fin.castSucc) +
    y (Fin.last n) • I.c.val j
  change Outcome P Q cost ans at ok
  have eq (y : Vec ℤ (n+1)) : (P y ↔ y j.castSucc = 0 ∧
      RowProgram.feasible I (deletedColumns_aux_combine j y)) ∧
      (Q y ↔ y j.castSucc = 0 ∧ (Recedes I.a I.b (I.A *ᵥ deletedColumns_aux_combine j y) ∧
        Recedes I.l I.u (deletedColumns_aux_combine j y)) ∧
        evaluate I.L.γ (deletedColumns_aux_combine j y) = 0) := by
    have e := deletedColumns_aux_signed_iff (deletedColumns_aux_H I j) (deletedColumns_aux_l I j)
      (deletedColumns_aux_u I j) (deletedColumns_aux_d I j) (y ∘ Fin.castSucc) (y (Fin.last n))
    have f := deletedColumns_aux_joint I j (y ∘ Fin.castSucc) (y (Fin.last n))
    dsimp only [P,Q,X,deletedColumns_aux_adjoin,RowProgram.feasible]
    rw [e.1,e.2,deletedColumns_aux_combine_cost]
    simp only [deletedColumns_aux_combine,Function.comp_apply] at f ⊢
    have step {p q r s : Prop} : p ∧ q ∧ r ∧ s ↔ (p ∧ q ∧ r) ∧ s := by simp only [and_assoc]
    constructor
    · rw [step,f.1];simp only [and_assoc]
    rw [step,f.2];simp only [and_assoc]
  have lift (x : Vec ℤ n) (hx : RowProgram.feasible I x) :
      P (deletedColumns_aux_attach j x) :=
    (eq _).1.mpr ⟨(deletedColumns_aux_attach_spec j x).1,by
      rw [(deletedColumns_aux_attach_spec j x).2];exact hx⟩
  cases ans with
  | infeasible => exact fun x hx ↦ ok _ (lift x hx)
  | optimal x =>
    refine ⟨((eq x).1.mp ok.1).2,fun y hy ↦ ?_⟩
    have le := ok.2 _ (lift y hy)
    change evaluate I.c.val (deletedColumns_aux_combine j x) ≤ evaluate I.c.val y
    rw [deletedColumns_aux_combine_cost,← (deletedColumns_aux_attach_spec j y).2,
      deletedColumns_aux_combine_cost]
    exact le
  | unbounded x d =>
    refine ⟨((eq x).1.mp ok.1).2,((eq d).2.mp ok.2.1).2,?_⟩
    rw [deletedColumns_aux_combine_cost]
    exact ok.2.2

end

section
variable {Ω : Type 1} {E : Env Ω} {p n m D : Ω → ℕ}
    {I : ∀ u, RowProgram.Data (p u) (n u)} {j : ∀ u, Fin (n u)}
    {l r : ∀ u, Vec (Option ℤ) (m u)}

private theorem deletedColumns_aux_mask_code {H : ∀ u, Mat ℤ (m u) (n u)}
    (hl : SP E (fun u ↦ .ends (l u))) (ha : SP E (fun u ↦ .integerMatrix (H u))) :
    SP E (fun u ↦ .integerMatrix (deletedColumns_aux_masked (l u) (H u))) := by
  refine hl.len.vec fun D k hi ↦ ?_
  have x := (ha.pull k).get (i := fun i ↦ i.2) hi
  refine (((hl.pull k).get (i := fun i ↦ i.2) hi).fst.holds.ite x
    (zeroProgram x.len)).congr fun i ↦ ?_
  rw [deletedColumns_aux_mask_row]
  split <;> rfl

private theorem deletedColumns_aux_extra_code {d : ∀ u, Vec ℤ (m u)}
    (hl : SP E (fun u ↦ .ends (l u))) (hu : SP E (fun u ↦ .ends (r u)))
    (hd : SP E (fun u ↦ .integerVector (d u))) :
    SP E (fun u ↦ .integerVector (deletedColumns_aux_extra (l u) (r u) (d u))) ∧
    SP E (fun u ↦ .integerVector (deletedColumns_aux_rightside (l u) (r u))) := by
  constructor
  · refine appendProgram (b := fun u i ↦ if (l u i).isSome then -d u i else 0)
      (d := fun u i ↦ if (r u i).isSome then d u i else 0) ?_ ?_
    · refine hl.len.vec fun F k hi ↦ ?_
      exact (((hl.pull k).get (i := fun i ↦ i.2) hi).fst.holds.iteQ
        ((hd.pull k).entry hi).negQ (Run.zeroQ F)).congr fun i ↦ by cases e : l i.1 i.2 <;> simp [e]
    refine hu.len.vec fun F k hi ↦ ?_
    exact (((hu.pull k).get (i := fun i ↦ i.2) hi).fst.holds.iteQ
      ((hd.pull k).entry hi) (Run.zeroQ F)).congr fun i ↦ by cases e : r i.1 i.2 <;> simp [e]
  refine appendProgram (b := fun u i ↦ -((l u i).getD 0)) (d := fun u i ↦ (r u i).getD 0) ?_ ?_
  · refine hl.len.vec fun F k hi ↦ ?_
    exact (((hl.pull k).get (i := fun i ↦ i.2) hi).snd.negQ).congr fun _ ↦ by simp
  exact hu.len.vec fun F k hi ↦ ((hu.pull k).get (i := fun i ↦ i.2) hi).snd

private theorem deletedColumns_aux_pin_code {e : ∀ u, Vec (Option ℤ) (n u)}
    (hv : SP E (fun u ↦ .ends (e u))) (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .ends (deletedColumns_aux_pin (j u) (e u))) :=
  Run.update (U := fun _ ↦ Option ℤ) (v := e) (e := fun _ ↦ Value.endpoint)
    (a := fun _ ↦ some 0) hv hj (((Run.yes E).both (Run.zeroQ E)).congr fun _ ↦ by simp [Value.endpoint])

private theorem deletedColumns_aux_adjoin_code
    (h : SP E (fun u ↦ deletedColumns_aux_input (I u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) (hd : SP E (fun u ↦ .idx (D u))) :
    SP E (fun u ↦ (deletedColumns_aux_adjoin (I u) (j u) (D u)).input) := by
  have hn : SP E (fun u ↦ .idx (n u)) := h.snd.fst.len
  have a : SP E (fun u ↦ .mat (overQ (I u).A)) := h.fst.snd.fst
  have omitted : SP E (fun u ↦ .integerMatrix (deletedColumns_aux_omit (I u).A (j u))) := by
    refine a.len.vec fun F k hi ↦ (hn.pull k).vec fun G s ht ↦ ?_
    have x := ((a.pull k).line hi).pull s
    refine ((ht.eqFin (hj.pull (s.trans k))).iteQ (Run.zeroQ G) (x.entry ht)).congr fun i ↦ ?_
    simp [deletedColumns_aux_omit,overQ]
  have ident : SP E (fun u ↦ .integerMatrix (1 : Mat ℤ (n u) (n u))) :=
    hn.identityMatrix.congr fun u ↦ congrArg Value.mat (show _ = overQ (1 : Mat ℤ (n u) (n u)) by
      ext; simp [overQ,Matrix.one_apply])
  have H := stackProgram ident omitted
  have hl : SP E (fun u ↦ .ends (deletedColumns_aux_l (I u) (j u))) :=
    Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
      (x := fun u ↦ deletedColumns_aux_pin (j u) (I u).l) (y := fun u ↦ (I u).a)
      (deletedColumns_aux_pin_code h.snd.fst hj) h.fst.snd.snd.fst
  have hu : SP E (fun u ↦ .ends (deletedColumns_aux_u (I u) (j u))) :=
    Run.concat (U := fun _ ↦ Option ℤ) (encode := fun _ ↦ Value.endpoint)
      (x := fun u ↦ deletedColumns_aux_pin (j u) (I u).u) (y := fun u ↦ (I u).b)
      (deletedColumns_aux_pin_code h.snd.snd hj) h.fst.snd.snd.snd.fst
  have col : SP E (fun u ↦ .integerVector (deletedColumns_aux_d (I u) (j u))) :=
    appendProgram (d := fun u ↦ (I u).A.col (j u)) (zeroProgram hn) (a.matrixColumn hj)
  obtain ⟨ft,b⟩ := deletedColumns_aux_extra_code hl hu col
  have F := stackProgram (minus (deletedColumns_aux_mask_code hl H)) (deletedColumns_aux_mask_code hu H)
  have c := h.fst.snd.snd.snd.snd
  have ct : SP E (fun u ↦ .fractions (deletedColumns_aux_last (I u).c (j u))) :=
    ((Run.one E).vec fun _ k _ ↦ (c.fst.entry hj).pull k).both
      ((Run.one E).vec fun _ k _ ↦ (c.snd.entry hj).pull k)
  exact ((h.fst.fst.both (F.both (b.both c))).both
    (ft.both ((h.fst.fst.snd.fst.get hj).both (ct.both
      ((h.snd.fst.get hj).both (h.snd.snd.get hj)))))).both hd

private theorem deletedColumns_aux_combine_code {y : ∀ u, Vec ℤ (n u+1)}
    (hn : SP E (fun u ↦ .idx (n u))) (hj : SP E (fun u ↦ .idx (j u).val))
    (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .integerVector (deletedColumns_aux_combine (j u) (y u))) := by
  have ht := hy.entry (j := fun u ↦ Fin.last (n u)) hn
  refine hn.vec fun F k hi ↦ ?_
  have x := (hy.pull k).entry (j := fun i ↦ i.2.castSucc) hi
  refine (x.addQ ((hi.eqFin (hj.pull k)).iteQ (ht.pull k) (Run.zeroQ F))).congr fun i ↦ ?_
  by_cases h : i.2 = j i.1 <;> simp [deletedColumns_aux_combine,h]

private theorem deletedColumns_aux_expand_answer {ans : ∀ u, Answer (n u+1)}
    (hn : SP E (fun u ↦ .idx (n u))) (hj : SP E (fun u ↦ .idx (j u).val))
    (ha : SP E (fun u ↦ .ipAnswer (ans u))) :
    SP E (fun u ↦ .ipAnswer (deletedColumns_aux_map (deletedColumns_aux_combine (j u)) (ans u))) := by
  let flag := fun u ↦ match ans u with | .infeasible => false | _ => true
  let ray := fun u ↦ match ans u with | .unbounded _ _ => true | _ => false
  let x := fun u ↦ match ans u with | .infeasible => 0 | .optimal x | .unbounded x _ => x
  let y := fun u ↦ match ans u with | .unbounded _ d => d | _ => 0
  let pay := fun u ↦ if ray u then Value.pair (.integerVector (x u)) (.integerVector (y u))
    else Value.integerVector (x u)
  have v : SP E (fun u ↦ .pair (.bit (flag u))
      (if flag u then .pair (.bit (ray u)) (pay u) else .bit false)) :=
    ha.congr fun u ↦ by cases e : ans u <;> simp [e,flag,ray,pay,x,y,Value.ipAnswer]
  refine v.fst.holds.branchOn ?_ ?_
  · intro F k
    have b : SP F (fun u ↦ .pair (.bit (ray u.val)) (pay u.val)) :=
      (v.snd.pull k).congr fun u ↦ ite_eq_left u.property
    refine b.fst.holds.branchOn ?_ ?_
    · intro G s
      have t : SP G (fun u ↦ .pair (.integerVector (x u.val.val)) (.integerVector (y u.val.val))) :=
        (b.snd.pull s).congr fun u ↦ by unfold pay;rw [ite_eq_left u.property]
      have f := deletedColumns_aux_combine_code (hn.pull (s.trans k)) (hj.pull (s.trans k)) t.fst
      have d := deletedColumns_aux_combine_code (hn.pull (s.trans k)) (hj.pull (s.trans k)) t.snd
      refine ((Run.yes G).both ((Run.yes G).both (f.both d))).congr fun u ↦ ?_
      have h := u.property
      cases e : ans u.val.val <;> simp [e,ray,x,y,deletedColumns_aux_map,Value.ipAnswer] at h ⊢
    intro G s
    have t : SP G (fun u ↦ .integerVector (x u.val.val)) :=
      (b.snd.pull s).congr fun u ↦ by unfold pay;rw [ite_eq_right u.property]
    have f := deletedColumns_aux_combine_code (hn.pull (s.trans k)) (hj.pull (s.trans k)) t
    refine ((Run.yes G).both ((Run.no G).both f)).congr fun u ↦ ?_
    have h := u.property
    have a := u.val.property
    cases e : ans u.val.val <;> simp [e,ray,flag,x,deletedColumns_aux_map,Value.ipAnswer] at h a ⊢
  intro F k
  refine ((Run.no F).both (Run.no F)).congr fun u ↦ ?_
  have h := u.property
  cases e : ans u.val <;> simp [e,flag,deletedColumns_aux_map,Value.ipAnswer] at h ⊢

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {g : Ω → deletedColumns_aux_Group}
    {I : ∀ u, RowProgram.Data (p u) (n u)} {j : ∀ u, Fin (n u)}
    {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}

private theorem deletedColumns_aux_exception
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (iso : ∀ u, (I u).L.G ≃+ (g u).G)
    (promise : ∀ u, DeletedColumnPromise (I u).A h k ω (columnBound Φ (p u) (n u)).toNat)
    (large : ∀ u, ∃ i, (columnBound Φ (p u) (n u)).toNat < ((I u).A i (j u)).natAbs)
    (index : SP (RowProgram.env (fun u ↦ deletedColumns_aux_input (I u)))
      (fun u ↦ .idx (j u).val)) :
    ∃ ans : ∀ u, Answer (n u),
      RowProgram.uniform g (fun u ↦ deletedColumns_aux_input (I u)) (fun u ↦ .ipAnswer (ans u)) ∧
      ∀ u, deletedColumns_aux_correct (I u) (ans u) := by
  let D := fun u ↦ deletedColumns_aux_D h k ω Φ (p u) (n u)
  let X := fun u ↦ deletedColumns_aux_adjoin (I u) (j u) (D u)
  have spec := fun u ↦ deletedColumns_aux_large (promise u) ho
    (by have := hp (p u) (n u); omega) (j u) (large u)
  have hb (u) : (X u).Bounded := by
    have hm := deletedColumns_aux_signed_minors (RowProgram.graph_minors (spec u).2.2)
      (deletedColumns_aux_l (I u) (j u)) (deletedColumns_aux_u (I u) (j u))
    exact ⟨Extra.pos hm,fun r _ ↦ hm r⟩
  let Req := Σ u : Ω, Σ L : Labelling.{0} (n u),
    (L.G ≃+ (g u).G) × Vec ℤ (deletedColumns_aux_dim (p u) (n u)) × Fractions (n u)
  obtain ⟨a,base,d,e,ok,run⟩ := deletedColumns_aux_request_solver (Ω := Req)
    (p := fun v ↦ p v.1) (n := fun v ↦ n v.1) (g := fun v ↦ g v.1)
    (A := fun v ↦ deletedColumns_aux_omit (I v.1).A (j v.1))
    (l := fun v ↦ deletedColumns_aux_l (I v.1) (j v.1))
    (r := fun v ↦ deletedColumns_aux_u (I v.1) (j v.1)) (L := fun v ↦ v.2.1)
    (c := fun v ↦ v.2.2.2.2) (b := fun v ↦ v.2.2.2.1) hh hk ho hp (fun v ↦ (j v.1).pos)
    (fun v ↦ v.2.2.1) (fun v ↦ (spec v.1).1) (fun v ↦ (spec v.1).2.1)
  -- The program constructing D from the dimensions witnesses the required polynomial bound.
  let m := fun u ↦ deletedColumns_aux_dim (p u) (n u)
  let envSize := fun u ↦ m u + n u
  let pair := fun u ↦ Value.pair (.idx (p u)) (.idx (n u))
  have words : Time envSize (fun u ↦ (pair u).words) := by
    have t : Time envSize envSize := Small.base
    refine (t.add (.const 3)).mono fun u ↦ ?_
    simp only [envSize,m,deletedColumns_aux_dim,pair,Value.words]
    omega
  have arg : SP (make envSize pair words) pair := Run.arg _
  obtain ⟨l,hl⟩ := (deletedColumns_aux_D_code h k ω Φ arg.fst arg.snd).idx_time.bound
  obtain ⟨enlarged,hq⟩ := Column.extendSolver base
  let x := fun u ↦ (X u).input
  let s := fun u ↦ m u + n u + (I u).L.m
  have z : SP (RowProgram.env x) x := Run.arg _
  have time : Time (fun u ↦ (x u).words) s :=
    (z.fst.fst.snd.fst.len.idx_time.add z.fst.fst.snd.snd.snd.fst.len.idx_time).add
      z.fst.fst.fst.fst.len.idx_time
  have solve : ∀ t, ∃ f g' C, ∀ u, g u = t →
      Solves enlarged f g' (s u) (x u) (X u).Correct C := by
    intro t
    obtain ⟨f,g',call⟩ := hq t.G l (d t) (e t)
    refine ⟨f,g',1,?_⟩
    intro u hu
    subst t
    apply call (X u) (iso u) (hb u) (hl u)
    intro L equiv b c
    let v : Req := ⟨u,L,equiv,b,c⟩
    obtain ⟨cost,he,ht,hw⟩ := run v
    exact ⟨cost,_,he,(Seed.Integral.noCalls he).1,by rw [one_mul]; exact ht,
      by rw [one_mul]; exact hw,a v,rfl,ok v⟩
  obtain ⟨v,code,result⟩ := RowProgram.invoke (q := enlarged) (g := g)
    (accept := fun u y ↦ ∃ a, y = .ipAnswer a ∧ (X u).Correct a) time solve
  choose out enc result using result
  have code : RowProgram.uniform g x (fun u ↦ .ipAnswer (out u)) := funext enc ▸ code
  refine ⟨fun u ↦ deletedColumns_aux_map (deletedColumns_aux_combine (j u)) (out u),?_,
    fun u ↦ deletedColumns_aux_adjoin_ok (I u) (j u) (D u) _ (result u)⟩
  let x := fun u ↦ deletedColumns_aux_input (I u)
  have a : SP (RowProgram.env x) x := Run.arg _
  have hd := deletedColumns_aux_D_code h k ω Φ a.fst.snd.fst.len a.snd.fst.len
  have pre := RowProgram.sp g (deletedColumns_aux_adjoin_code a index hd)
  have both := RowProgram.pair (RowProgram.sp g (a.snd.fst.len.both index))
    (RowProgram.comp pre code)
  refine RowProgram.comp both (RowProgram.sp g ?_)
  have z := Run.arg (RowProgram.env (fun u ↦ Value.pair
    (.pair (.idx (n u)) (.idx (j u).val)) (.ipAnswer (out u))))
  exact deletedColumns_aux_expand_answer (j := j) z.fst.fst z.fst.snd z.snd

private theorem deletedColumns_aux_test {E : Env Ω} (Φ : MvPolynomial (Fin 2) ℤ)
    {A : ∀ u, Mat ℤ (p u) (n u)}
    (ha : SP E (fun u ↦ .integerMatrix (A u))) (hn : SP E (fun u ↦ .idx (n u)))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (∃ i, (columnBound Φ (p u) (n u)).toNat < (A u i (j u)).natAbs))) := by
  have bound := (deletedColumns_aux_poly Φ ha.len hn).castQ
  have a : SP E (fun u ↦ .mat (overQ (A u))) := ha
  refine ha.len.any fun F l hi ↦ ?_
  have v := ((a.pull l).line hi).entry (hj.pull l)
  have b := bound.pull l
  refine ((b.ltQ v).disj (b.ltQ v.negQ)).iff fun i ↦ ?_
  simp only [overQ,Matrix.map_apply]
  rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs,lt_abs]
  simp only [Int.coe_castRingHom]
  norm_cast

private theorem deletedColumns_aux_positive
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (hn : ∀ u, 0 < n u) (iso : ∀ u, (I u).L.G ≃+ (g u).G)
    (promise : ∀ u, DeletedColumnPromise (I u).A h k ω (columnBound Φ (p u) (n u)).toNat) :
    ∃ ans : ∀ u, Answer (n u),
      RowProgram.uniform g (fun u ↦ deletedColumns_aux_input (I u)) (fun u ↦ .ipAnswer (ans u)) ∧
      ∀ u, deletedColumns_aux_correct (I u) (ans u) := by
  let large := fun u j ↦ ∃ i, (columnBound Φ (p u) (n u)).toNat < ((I u).A i j).natAbs
  let C := fun u ↦ ∃ j, large u j
  let x := fun u ↦ deletedColumns_aux_input (I u)
  have a : SP (RowProgram.env x) x := Run.arg _
  have test : SP (RowProgram.env x) (fun u ↦ .bit (decide (C u))) :=
    a.snd.fst.len.any (R := large) fun _ l hi ↦
      deletedColumns_aux_test Φ (a.fst.snd.fst.pull l) (a.snd.fst.len.pull l) hi
  let j := fun u : {u // C u} ↦ pick (P := large u.val) u.property
  have z : SP (RowProgram.env (fun u : {u // C u} ↦ x u.val))
      (fun u ↦ x u.val) := Run.arg _
  have index : SP (RowProgram.env (fun u : {u // C u} ↦ x u.val)) (fun u ↦ .idx (j u).val) :=
    z.snd.fst.len.selectIndex (R := fun u ↦ large u.val) (fun u ↦ u.property) fun _ l hi ↦
      deletedColumns_aux_test Φ (z.fst.snd.fst.pull l) (z.snd.fst.len.pull l) hi
  obtain ⟨y,yes,hy⟩ := deletedColumns_aux_exception (Ω := {u // C u})
    (I := fun u ↦ I u.val) (j := j) (g := fun u ↦ g u.val) hh hk ho hp
    (fun u ↦ iso u.val) (fun u ↦ promise u.val) (fun u ↦ pick_spec (P := large u.val) u.property) index
  obtain ⟨v,no,hv⟩ := deletedColumns_aux_bounded (Ω := {u // ¬C u})
    (I := fun u ↦ I u.val) (g := fun u ↦ g u.val) hh hk ho hp (fun u ↦ hn u.val)
    (fun u ↦ iso u.val) (fun u i b ↦ le_of_not_gt fun h ↦ u.property ⟨b,i,h⟩) (fun u ↦ by
      obtain ⟨J,R,h,_⟩ := promise u.val
      exact ⟨J,R,h⟩)
  let ans : ∀ u, Answer (n u) := fun u ↦ if h : C u then y ⟨u,h⟩ else v ⟨u,h⟩
  refine ⟨ans,deletedColumns_aux_branch (C := C) (RowProgram.sp g test) ?_ ?_,fun u ↦ ?_⟩
  · have eq (u : {u // C u}) : ans u.val = y u := by simp [ans,u.property]
    simp only [eq];exact yes
  · have eq (u : {u // ¬C u}) : ans u.val = v u := by simp [ans,u.property]
    simp only [eq];exact no
  unfold ans
  split
  · exact hy ⟨u,by assumption⟩
  exact hv ⟨u,by assumption⟩

end

section
variable {Ω : Type 1} {p n : Ω → ℕ} {I : ∀ u, RowProgram.Data (p u) (n u)}

private theorem deletedColumns_aux_words (I : ∀ u, RowProgram.Data (p u) (n u)) :
    Time (fun u ↦ p u+n u+(I u).L.m) (fun u ↦ (deletedColumns_aux_input (I u)).words) := by
  let s := fun u ↦ p u+n u+(I u).L.m
  have hp : Time s p := Small.base.mono fun u ↦ by unfold s;omega
  have hn : Time s n := Small.base.mono fun u ↦ by unfold s;omega
  have hm : Time s (fun u ↦ (I u).L.m) := Small.base.mono fun u ↦ by unfold s;omega
  have v := (hn.add hn).add (.const 1)
  have mat := ((hp.mul v).add hp).add (.const 1)
  have pair := fun {x y : Ω → ℕ} (a : Time s x) (b : Time s y) ↦ (a.add b).add (.const 1)
  have grid := ((hm.mul (((hm.mul hm).add hm).add (.const 1))).add hm).add (.const 1)
  have lab := pair grid (pair (((hn.mul hm).add hn).add (.const 1)) hm)
  have e := ((hp.mul (.const 3)).add hp).add (.const 1)
  have f := ((hn.mul (.const 3)).add hn).add (.const 1)
  refine (pair (pair lab (pair mat (pair e (pair e (pair v v))))) (pair f f)).mono fun u ↦ ?_
  have eq (m : ℕ) (x : Vec (Option ℤ) m) : (Value.ends x).words = m * 3 + m + 1 := by
    simp [Value.ends,Value.words,Value.endpoint]
  have ma : (Value.integerMatrix (I u).A).words = p u * (n u + n u + 1) + p u + 1 :=
    Value.mat_words (overQ (I u).A)
  simp only [deletedColumns_aux_input,boxInput,rowInput,Value.fractions,Value.integerVector,
    Value.words,eq,ma,Value.rats_words]
  have := labelWords (I u).L
  omega

private def deletedColumns_aux_empty_ok {p' n' : ℕ} (I : RowProgram.Data p' n') :=
  (∀ i, (I.a i).getD 0 ≤ 0) ∧ (∀ i, 0 ≤ (I.b i).getD 0) ∧ I.L.r = 0

private def deletedColumns_aux_empty_ans {p' n' : ℕ} (I : RowProgram.Data p' n') : Answer n' :=
  if deletedColumns_aux_empty_ok I then .optimal 0 else .infeasible

private theorem deletedColumns_aux_empty_correct {p' n' : ℕ} (I : RowProgram.Data p' n') (hn : n' = 0) :
    deletedColumns_aux_correct I (deletedColumns_aux_empty_ans I) := by
  have zero (x : Vec ℤ n') : x = 0 := by ext i; have := i.isLt;omega
  have low (e : Option ℤ) : (∀ b, e = some b → b ≤ 0) ↔ e.getD 0 ≤ 0 := by cases e <;> simp
  have high (e : Option ℤ) : (∀ b, e = some b → 0 ≤ b) ↔ 0 ≤ e.getD 0 := by cases e <;> simp
  have iff : RowProgram.feasible I 0 ↔ deletedColumns_aux_empty_ok I := by
    have hx : Within I.l I.u 0 := by
      constructor <;> intro i <;> have := i.isLt <;> omega
    rw [RowProgram.feasible,and_iff_left hx]
    simp only [mulVec_zero,Within,Pi.zero_apply,
      low,high,deletedColumns_aux_empty_ok,evaluate,zero_smul,Finset.sum_const_zero,and_assoc]
    rw [eq_comm (a := (0 : I.L.G))]
  unfold deletedColumns_aux_empty_ans
  split <;> rename_i h
  · exact ⟨iff.mpr h,fun y _ ↦ by rw [zero y]⟩
  exact fun x hx ↦ h (iff.mp (by rw [← zero x];exact hx))

/-- With no variables the unique point is zero. Compare each endpoint with
its difference from itself and find the identity in the addition table. -/
private theorem deletedColumns_aux_empty_program (hn : ∀ u, n u = 0) :
    let x := fun u ↦ deletedColumns_aux_input (I u)
    let E := make (fun u ↦ p u + n u + (I u).L.m) x (deletedColumns_aux_words I)
    Act E (fun u ↦ .ipAnswer (deletedColumns_aux_empty_ans (I u))) := by
  intro x E
  have a : Seed.SP E x := Seed.Run.arg _
  have ok : Seed.SP E (fun u ↦ .bit (decide (deletedColumns_aux_empty_ok (I u)))) := by
    have b := a.fst.snd.snd
    have lo := b.fst.len.all (R := fun u i ↦ ((I u).a i).getD 0 ≤ 0) fun D l hi ↦ by
      have v := ((b.fst.pull l).get (i := fun i ↦ i.2) hi).snd
      exact (v.leQ (v.subQ v)).congr fun _ ↦ by simp
    have up := b.snd.fst.len.all (R := fun u i ↦ 0 ≤ ((I u).b i).getD 0) fun D l hi ↦ by
      have v := ((b.snd.fst.pull l).get (i := fun i ↦ i.2) hi).snd
      exact ((v.subQ v).leQ v).congr fun _ ↦ by simp
    have r := a.fst.fst.snd.snd.eq (Seed.labellingGroup a.fst.fst).fst
    refine (lo.conj (up.conj r)).iff fun u ↦ ?_
    simp [deletedColumns_aux_empty_ok,← Fin.ext_iff]
  have point : Seed.SP E (fun u ↦ .integerVector (0 : Vec ℤ (n u))) := by
    refine a.snd.fst.congr fun u ↦ Value.vec_eq rfl fun i _ _ ↦ ?_
    have := i.isLt;have := hn u;omega
  have y : Seed.SP E (fun u ↦ .ipAnswer (deletedColumns_aux_empty_ans (I u))) := by
    refine (ok.ite ((Seed.Run.yes E).both ((Seed.Run.no E).both point))
      ((Seed.Run.no E).both (Seed.Run.no E))).congr fun u ↦ ?_
    unfold deletedColumns_aux_empty_ans
    split <;> rfl
  have src : Act E (fun u ↦ .pair (rowInput (I u).L (I u).c (I u).A (I u).a (I u).b)
      (.pair (.ends (I u).l) (.ends (I u).u))) := Act.arg _ rfl
  obtain ⟨_,same⟩ := src
  have table := (same.comp same.out.first)
  have L := table.comp table.out.first
  have pad := same.pair ((L.comp L.out.first).pair same)
  have st := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  obtain ⟨_,code⟩ := Seed.Integral.discrete (fun _ ↦ rfl) y
  exact ⟨_,((st.comp st.out.first).pair same).comp code⟩

end

private theorem deletedColumns_aux_budget {x y s d e : ℕ}
    (hx : x ≤ (s+2)^d) (hy : y ≤ (s+2)^e) :
    x+y+1 ≤ (s+2)^(max d e + 2) := by
  let m := max d e
  have a : x ≤ (s+2)^m := hx.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have b : y ≤ (s+2)^m := hy.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have c : 0 < (s+2)^m := pow_pos (by omega) _
  rw [pow_add]
  exact le_trans (show x+y+1 ≤ (s+2)^m * 2^2 by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

section
variable {Ω : Type 1} {p n : Ω → ℕ} {g : Ω → deletedColumns_aux_Group}
    {I : ∀ u, RowProgram.Data (p u) (n u)}
    {h k ω : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}

private theorem deletedColumns_aux_solve
    (hh : 0 < h) (hk : 0 < k) (ho : 1 ≤ ω) (hp : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n)
    (iso : ∀ u, (I u).L.G ≃+ (g u).G)
    (promise : ∀ u, DeletedColumnPromise (I u).A h k ω (columnBound Φ (p u) (n u)).toNat) :
    ∃ q : ICode, ∀ t, ∃ d e : ℕ, ∀ u, g u = t →
      Solves q d e (p u+n u+(I u).L.m) (deletedColumns_aux_input (I u))
        (deletedColumns_aux_correct (I u)) := by
  let Z := {u // n u = 0}
  let P := {u // n u ≠ 0}
  let x := fun u ↦ deletedColumns_aux_input (I u)
  let s := fun u ↦ p u+n u+(I u).L.m
  let E := make s x (deletedColumns_aux_words I)
  have arg : Act E (fun u ↦ .pair (rowInput (I u).L (I u).c (I u).A (I u).a (I u).b)
      (.pair (.ends (I u).l) (.ends (I u).u))) := Act.arg _ rfl
  obtain ⟨test,d₀,e₀,ht⟩ := Act.finish
    (accept := fun u v ↦ v = .bit (decide (n u = 0))) arg.snd.fst.len.empty (fun _ ↦ rfl)
  obtain ⟨empty,d₁,e₁,hz⟩ := Act.finish
    (accept := fun u : Z ↦ fun v ↦ v = .ipAnswer (deletedColumns_aux_empty_ans (I u.val)))
    (deletedColumns_aux_empty_program (I := fun u : Z ↦ I u.val) (fun u ↦ u.property)) (fun _ ↦ rfl)
  obtain ⟨ans,prog,ok⟩ := deletedColumns_aux_positive (I := fun u : P ↦ I u.val)
    (g := fun u ↦ g u.val) hh hk ho hp (fun u ↦ Nat.pos_of_ne_zero u.property)
    (fun u ↦ iso u.val) (fun u ↦ promise u.val)
  let E' := RowProgram.env (fun u : P ↦ x u.val)
  have src : Act E' (fun u ↦ .pair (rowInput (I u.val).L (I u.val).c (I u.val).A (I u.val).a
      (I u.val).b) (.pair (.ends (I u.val).l) (.ends (I u.val).u))) := Act.arg _ rfl
  have seed := deletedColumns_aux_start (w := fun u : P ↦ (I u.val).c) (E := E') src
    src.fst.snd.snd.snd.snd (fun u ↦ Nat.pos_of_ne_zero u.property)
  obtain ⟨main,hm⟩ := deletedColumns_aux_realize
    (deletedColumns_aux_words (fun u : P ↦ I u.val)) seed prog
  refine ⟨.branch test empty main,fun t ↦ ?_⟩
  obtain ⟨d₂,e₂,hr⟩ := hm t
  refine ⟨max d₀ (max d₁ d₂) + 2,max e₀ (max e₁ e₂),fun u hu ↦ ?_⟩
  obtain ⟨a,_,he,ha,ta,ba,rfl⟩ := ht u
  rw [one_mul] at ta ba
  have cap := ba.trans (Nat.pow_le_pow_right (by omega) (le_max_left e₀ (max e₁ e₂)))
  by_cases h : n u = 0
  · obtain ⟨b,_,hf,hb,tb,bb,rfl⟩ := hz ⟨u,h⟩
    rw [one_mul] at tb bb
    rw [decide_eq_true h] at he
    have run := IExec.branchT (r := main) he hf
    refine ⟨_,_,run,(Seed.Integral.noCalls run).1,?_,?_,_,rfl,
      deletedColumns_aux_empty_correct (I u) h⟩
    · rw [one_mul]
      exact deletedColumns_aux_budget ta (tb.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    rw [one_mul]
    exact max_le cap (bb.trans (Nat.pow_le_pow_right (by omega)
      ((le_max_left _ _).trans (le_max_right _ _))))
  obtain ⟨b,hf,tb,bb⟩ := hr ⟨u,h⟩ hu
  rw [decide_eq_false h] at he
  have run := IExec.branchF (q := empty) he hf
  refine ⟨_,_,run,(Seed.Integral.noCalls run).1,?_,?_,_,rfl,ok ⟨u,h⟩⟩
  · rw [one_mul]
    exact deletedColumns_aux_budget ta (tb.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  rw [one_mul]
  exact max_le cap (bb.trans (Nat.pow_le_pow_right (by omega)
    ((le_max_right _ _).trans (le_max_right _ _))))

end

private structure deletedColumns_aux_Problem (h k ω : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) where
  group : deletedColumns_aux_Group
  p : ℕ
  n : ℕ
  data : RowProgram.Data p n
  iso : data.L.G ≃+ group.G
  promise : DeletedColumnPromise data.A h k ω (columnBound Φ p n).toNat

/-- Proposition 15.2 (Unknown deleted columns).
For fixed G, positive h, k, ω and polynomial Φ ≥ ω, optimize the labelled problem with intervals
on x and Ax in deterministic strongly polynomial time under the three deletion promises. Neither J
nor R is given. All three outcomes of Theorem 1.1 are required. -/
theorem deletedColumns
    (h k ω : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (hω : 1 ≤ ω)
    (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : ∀ p n, (ω : ℤ) ≤ columnBound Φ p n) :
    ∃ q : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ d e : ℕ, ∀ {p n : ℕ} (L : Labelling.{0} n) (c : Fractions n)
        (A : Matrix (Fin p) (Fin n) ℤ) (l u : Fin n → Option ℤ) (l' u' : Fin p → Option ℤ),
        (L.G ≃+ G) → DeletedColumnPromise A h k ω (columnBound Φ p n).toNat →
        Solves q d e (p + n + L.m) (boxInput L c A l u l' u')
          (BoxOptimum L c A l u l' u') := by
  let Ω := deletedColumns_aux_Problem h k ω Φ
  obtain ⟨q,run⟩ := deletedColumns_aux_solve (Ω := Ω)
    (p := fun u ↦ u.p) (n := fun u ↦ u.n) (I := fun u ↦ u.data) (g := fun u ↦ u.group)
    hh hk hω hΦ (fun u ↦ u.iso) (fun u ↦ u.promise)
  refine ⟨q,fun G add fin ↦ ?_⟩
  obtain ⟨d,e,solve⟩ := run ⟨G,add,fin⟩
  refine ⟨d,e,?_⟩
  intro p n L c A l u l' u' iso promise
  exact solve ⟨⟨G,add,fin⟩,p,n,⟨L,c,A,l,u,l',u'⟩,iso,promise⟩ rfl

end GroupConstrainedIP
end GroupOptimization
