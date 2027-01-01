import GeneralDeltaIP.Paper6.SignedMinimum

/-! # Ordinary basis exchanges interpolate every binary corank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Cap Finset Function Module
open scoped Classical

variable {t m : ℕ} {A : Mat ℤ m t} {B R : Mat ℤ t t}

def missing (A : Mat ℤ m t) (B : Mat ℤ t t) :=
  univ.filter fun j ↦ B j ∉ Set.range A

theorem inside_of_empty (h : missing A B = ∅) :
    ∃ J : Fin t → Fin m, A.submatrix J id = B := by
  have e (j : Fin t) : B j ∈ Set.range A := by
    by_contra hj
    have hm : j ∈ missing A B := mem_filter.mpr ⟨mem_univ _,hj⟩
    simp [h] at hm
  choose J hJ using e
  exact ⟨J,by ext i k; exact congrFun (hJ i) k⟩

theorem missing_drop {j : Fin t} (hj : j ∈ missing A B) (i : Fin m) :
    (missing A (B.updateRow j (A i))).card < (missing A B).card := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨_,h⟩ := mem_filter.mp hk
    by_cases e : k = j
    · subst k
      exact (h ⟨i,updateRow_self.symm⟩).elim
    rw [updateRow_ne e] at h
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  intro bad
  exact (mem_filter.mp (bad hj)).2 ⟨i,updateRow_self.symm⟩

theorem adj (B : Mat ℤ t t) (j k : Fin t) :
    B k ⬝ᵥ B.adjugate.col j = if k = j then B.det else 0 := by
  change (B * B.adjugate) k j = _
  rw [mul_adjugate, Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

theorem det_update (B : Mat ℤ t t) (j : Fin t) (v : Vec ℤ t) :
    (B.updateRow j v).det = v ⬝ᵥ B.adjugate.col j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    dotProduct_comm]
  rfl

theorem replace (h : LinearIndependent ℚ (overQ A).col) (nz : B.det ≠ 0)
    (j : Fin t) : ∃ i, (B.updateRow j (A i)).det ≠ 0 := by
  by_contra! bad
  let w := B.adjugate.col j
  have a : A *ᵥ w = 0 := funext fun i ↦ (det_update B j _).symm.trans (bad i)
  have b : overQ A *ᵥ intVec ℚ w = 0 := by
    ext i
    have u : A i ⬝ᵥ w = 0 := congrFun a i
    simp only [overQ,Matrix.mulVec, Matrix.map_apply,dotProduct,Int.coe_castRingHom,
      intVec,Pi.zero_apply]
    exact_mod_cast u
  have c := (Matrix.mulVec_injective_iff.mpr h) (b.trans (mulVec_zero _).symm)
  have e : w = 0 := funext fun i ↦ Int.cast_eq_zero.mp (congrFun c i)
  have p := adj B j j
  rw [ite_eq_left rfl, show B.adjugate.col j = 0 from e,dotProduct_zero] at p
  exact nz p.symm

theorem loss_update (B : Mat ℤ t t) (j : Fin t) (v : Vec ℤ t) :
    loss (B.updateRow j v) ≤ loss B + 1 := by
  let U := Binary.rowSpace (B.updateRow j v)
  let V := Submodule.span (ZMod 2) ({(binary B).row j} : Set (Vec (ZMod 2) t))
  have sub : Binary.rowSpace B ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i = j
    · subst i
      exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span (Set.mem_singleton _))
    apply (le_sup_left : U ≤ U ⊔ V)
    apply Submodule.subset_span
    exact ⟨i,by ext k; simp [h]⟩
  have b : finrank (ZMod 2) V ≤ 1 := by
    unfold V
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have r : (binary B).rank ≤ (binary (B.updateRow j v)).rank + 1 := by
    rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono sub).trans ?_
    exact le_trans ((Nat.le_add_right _ _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq U V)) (Nat.add_le_add_left b _)
  unfold binary at r
  unfold loss
  omega

theorem between {B : Mat ℤ t t} (left : B.det ≠ 0) (right : R.det ≠ 0) (u : Set (Vec ℤ t))
    (l : ∀ i, B i ∈ u) (r : ∀ i, R i ∈ u)
    (p : ℕ) (lo : loss B ≤ p) (hi : p ≤ loss R) :
    ∃ X : Mat ℤ t t, X.det ≠ 0 ∧ (∀ i, X i ∈ u) ∧ loss X = p := by
  by_cases hit : loss B = p
  · exact ⟨B,left,l,hit⟩
  have ne : (missing R B).Nonempty := by
    by_contra! h
    obtain ⟨J,e⟩ := inside_of_empty h
    have le : loss R ≤ loss B := (loss_le J).trans_eq (congrArg loss e)
    omega
  obtain ⟨j,hj⟩ := ne
  obtain ⟨i,hn⟩ := replace (A := R)
    (by rw [linearIndependent_col_iff_isUnit,← linearIndependent_row_iff_isUnit]
        exact (full_det _).mpr right) left j
  have next (k : Fin t) : B.updateRow j (R i) k ∈ u := by
    by_cases h : k = j
    · subst k; rw [updateRow_self]; exact r _
    rw [updateRow_ne h]
    exact l _
  exact between hn right u next r p ((loss_update B j (R i)).trans (by omega)) hi
termination_by (missing R B).card
decreasing_by exact missing_drop hj i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
