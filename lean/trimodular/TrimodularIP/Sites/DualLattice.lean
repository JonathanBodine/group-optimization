import TrimodularIP.Positive.Physical

/-! # The physical dual lattice (§5, choosing a global minimum)

In any physical chart the position slopes span an index-three sublattice.
Each loose slope generates the quotient. Consequently any nonintegral
feasible point has a reading strictly between its bounds.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive.Physical

open Matrix Circuits Finset

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ r : Fin n → ℤ} {B : Matrix (Fin n) (Fin n) ℤ} {X : UnitBox (ι ⊕ κ) n}

def positionLattice (X : UnitBox (ι ⊕ κ) n) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range fun i : ι ↦ X.Q (.inl i))

variable (p : Physical D F γ X B r) (hm : MassRows D F γ)
include p hm

omit hm in
theorem position_eq (i : ι) : X.Q (.inl i) = Bᵀ *ᵥ D i := by
  ext j
  apply Int.cast_injective (α := ℝ)
  change realMat X.Q (.inl i) j = realVec (Bᵀ *ᵥ D i) j
  rw [p.slopes,realVec_mulVec]
  change (realVec (D i) ⬝ᵥ (realMat B).col j) =
    (realMat B).col j ⬝ᵥ realVec (D i)
  rw [dotProduct_comm]

/-- The identity rows of D ensure that the position slopes and the rows
of B generate exactly the same integer submodule. -/
theorem position_range : positionLattice X = LinearMap.range Bᵀ.mulVecLin := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨D i,(p.position_eq i).symm⟩
  rw [range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := hm.identityRows j
  have e : D i = Pi.single j 1 := by
    ext k
    have h := hi (Pi.single k 1)
    rw [mulVec_single_one] at h
    apply Int.cast_injective (α := ℝ)
    simpa [realMat,Pi.single_apply,eq_comm] using h
  apply Submodule.subset_span
  exact ⟨i,by change X.Q (.inl i) = _; rw [p.position_eq,e,mulVec_single_one]⟩

theorem position_index : (positionLattice X).toAddSubgroup.index = 3 := by
  have he : Bᵀ.det = 3 := by rw [det_transpose,p.det]
  have h := (Polyhedra.latticeIndex n Bᵀ (by rw [he]; norm_num)).2
  rw [p.position_range hm,AddSubgroup.index_eq_card]
  exact h.trans (by rw [he]; norm_num)

/-- An integral expression in position slopes would make this original
loose row integral, contradicting the common nonzero residue. -/
theorem loose_outside (j : κ) : X.Q (.inr j) ∉ positionLattice X := by
  rw [p.position_range hm]
  rintro ⟨u,hu⟩
  change Bᵀ *ᵥ u = X.Q (.inr j) at hu
  have he : realVec u = F j := by
    apply Matrix.mulVec_injective_of_det_ne_zero
      (show (realMat Bᵀ).det ≠ 0 from det_isUnit
        (show Bᵀ.det ≠ 0 by rw [det_transpose,p.det]; norm_num) |>.ne_zero)
    rw [← realVec_mulVec,hu]
    ext k
    change realMat X.Q (.inr j) k = (realMat B).col k ⬝ᵥ F j
    rw [p.slopes,dotProduct_comm]
    rfl
  obtain ⟨i,hi⟩ := hm.nonzero
  obtain ⟨t,ht⟩ := hm.residue j i
  rw [← he,realVec_apply] at ht
  have h : 3 * u i = γ i + 3 * t := by exact_mod_cast ht
  exact hi ⟨u i - t,by omega⟩

theorem adjoin_loose (j : κ) :
    positionLattice X ⊔ Submodule.span ℤ {X.Q (.inr j)} = ⊤ := by
  have hmax := AddSubgroup.isCoatom_of_index_prime
    (show Nat.Prime (positionLattice X).toAddSubgroup.index by rw [p.position_index hm]; decide)
  apply Submodule.toAddSubgroup_injective
  apply hmax.2
  refine lt_of_le_not_ge (show positionLattice X ≤ _ from le_sup_left) ?_
  intro h
  exact p.loose_outside hm j (h (Submodule.mem_sup_right (Submodule.subset_span rfl)))

/-- All physical slopes together generate the full dual lattice. -/
theorem dual_lattice : Submodule.span ℤ (Set.range X.Q) = ⊤ := by
  obtain ⟨j⟩ := hm.loose
  apply top_unique
  rw [← p.adjoin_loose hm j]
  apply sup_le
  · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨.inl i,rfl⟩)
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨.inr j,rfl⟩)

/-- All integer-valued physical readings force the point to be integral. -/
theorem integral_of_readings {x : Fin n → ℝ}
    (hx : ∀ i, ∃ a : ℤ, X.slack x i = a) : IntegralPoint x := by
  have he (w : Fin n → ℤ) : ∃ a : ℤ, realVec w ⬝ᵥ x = a := by
    have hw : w ∈ Submodule.span ℤ (Set.range X.Q) := by rw [p.dual_lattice hm]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      obtain ⟨a,ha⟩ := hx i
      refine ⟨a - X.a i,?_⟩
      change (realMat X.Q *ᵥ x) i = _
      rw [Int.cast_sub,← ha,UnitBox.slack,add_sub_cancel_left]
    | zero => exact ⟨0,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨a+b,by rw [realVecAdd,add_dotProduct,ha,hb,Int.cast_add]⟩
    | smul t u _ hu =>
      obtain ⟨a,ha⟩ := hu
      have e : realVec (t • u) = (t:ℝ) • realVec u := by ext; simp
      exact ⟨t*a,by rw [e,smul_dotProduct,smul_eq_mul,ha,Int.cast_mul]⟩
  choose a ha using fun i ↦ he (Pi.single i 1)
  refine ⟨a,?_⟩
  ext i
  rw [realVec_apply,← ha,show realVec (Pi.single i 1 : Fin n → ℤ) = Pi.single i 1 by
    ext k; simp [Pi.single_apply],single_dotProduct,one_mul]

theorem loose_of_nonintegral {x : Fin n → ℝ} (hx : X.Feasible x)
    (hn : ¬ IntegralPoint x) : Nonempty (X.Loose x) := by
  by_contra he
  apply hn
  apply p.integral_of_readings hm
  intro i
  obtain ⟨h₀,h₁⟩ := hx.1 i
  rcases h₀.eq_or_lt with h|h
  · exact ⟨0,by rw [← h,Int.cast_zero]⟩
  rcases h₁.eq_or_lt with e|e
  · exact ⟨1,by rw [e,Int.cast_one]⟩
  exact (he ⟨i,h,e⟩).elim

theorem loose_at_thirds {x : Fin n → ℝ} (hx : X.Vertex x)
    (hd : LeastDenominator x 3) : Nonempty (X.Loose x) := by
  apply p.loose_of_nonintegral hm hx.1
  intro h
  have h₁ := hd.2.2 1 (by simpa using h)
  omega

end GroupOptimization.TrimodularIP.Positive.Physical
