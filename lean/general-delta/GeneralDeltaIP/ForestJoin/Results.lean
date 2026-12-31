import GeneralDeltaChallenges.ForestJoin
import GeneralDeltaIP.ForestRegions.Results
import GeneralDeltaIP.ForestVote.Results

/-! # Joining the three charts by controlling their column errors -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Module
open scoped Classical

variable {V E : Type} {T : Tree V}

private noncomputable def charged (C : Charts T E) (B : E → V → ℚ) (i : View) :=
  colSpan (fun e ↦ if C.R e i then C.old i e - B e else 0)

private theorem old_mem (C : Charts T E) (B : E → V → ℚ) (e : E) (i : View) (hi : C.R e i) :
    C.old i e - B e ∈ charged C B i :=
  Submodule.subset_span ⟨e,ite_eq_left hi⟩

private theorem sup_cost [Fintype V] (U W : Submodule ℚ (V → ℚ)) :
    finrank ℚ ↥(U ⊔ W) ≤ finrank ℚ U + finrank ℚ W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

theorem control : Control := by
  intro V E _ _ d T C B cost i j
  have sub : Submodule.span ℚ (Set.range (C.gap i j)) ≤ charged C B i ⊔ charged C B j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [Charts.gap,delta]
    split
    · rename_i h
      change C.old i e - C.old j e ∈ _
      rw [← sub_sub_sub_cancel_right (C.old i e) (C.old j e) (B e)]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (old_mem C B e i h.1))
        (Submodule.mem_sup_right (old_mem C B e j h.2))
    exact Submodule.zero_mem _
  rw [two_mul]
  exact (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans (Nat.add_le_add (cost i) (cost j)))

private theorem correction_cost [Fintype V] (T : Tree V) (H : Finset V) (a : V → ℚ) :
    finrank ℚ (correction T H a) ≤ H.card := by
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
  rw [Set.ncard_coe_finset]

/-- Any set of endpoint signs passing the correction tests suffices. -/
theorem joint_bound [Fintype V] {d : ℕ} (C : Charts T E) (B : E → V → ℚ)
    (cost : Charges C B d) (K : Finset V) (bound : K.card ≤ 4 * codeCount (2*d) + 1)
    (a : V → ℚ) (x y : E → ℚ) (err : ∀ e i, C.R e i →
      C.fresh a x y e - C.old i e ∈ correction T K a ⊔ correction T K (C.A i)) :
    finrank ℚ (colSpan (C.fresh a x y - B)) ≤ joinBound d := by
  let U (i : View) := (correction T K a ⊔ correction T K (C.A i)) ⊔ charged C B i
  have costU (i : View) : finrank ℚ (U i) ≤ 2 * (4 * codeCount (2*d) + 1) + d := by
    rw [two_mul]
    refine (sup_cost _ _).trans (Nat.add_le_add ((sup_cost _ _).trans ?_) (cost i))
    exact Nat.add_le_add ((correction_cost T K a).trans bound)
      ((correction_cost T K (C.A i)).trans bound)
  have inc (e : E) (i : View) (hi : C.R e i) : (C.fresh a x y - B) e ∈ U i := by
    change C.fresh a x y e - B e ∈ _
    rw [← sub_add_sub_cancel _ (C.old i e) _]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (err e i hi))
      (Submodule.mem_sup_right (old_mem C B e i hi))
  -- Any two views together cover every column.
  have sub : colSpan (C.fresh a x y - B) ≤ U 0 ⊔ U 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rcases C.seen e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
    · exact Submodule.mem_sup_left (inc e 0 h)
    · exact Submodule.mem_sup_left (inc e 0 h)
    exact Submodule.mem_sup_right (inc e 1 h)
  refine (Submodule.finrank_mono sub).trans ((sup_cost _ _).trans ?_)
  refine (Nat.add_le_add (costU 0) (costU 1)).trans ?_
  rw [← two_mul,joinBound]
  exact Nat.mul_le_mul_right _ (by decide)

theorem joint_of (classifySets : Screen) (matchSigns : Align)
    (expand : ∀ {V : Type} {T : Tree V} {H K : Finset V} {A : View → V → ℚ}
      {R : View → Prop} {u v : V} {b₁ b₂ : View → ℚ},
      H ⊆ K → cleanColumn T H A R u v b₁ b₂ → cleanColumn T K A R u v b₁ b₂) :
    Joint := by
  rintro V E _ _ d T C B ⟨o,ho⟩ cost
  obtain ⟨H,size,clean⟩ := classifySets T C (control T C B cost)
  let K := insert o H
  have bound : K.card ≤ 4 * codeCount (2*d) + 1 :=
    (Finset.card_insert_le o H).trans (Nat.add_le_add_right size _)
  obtain ⟨f,hf⟩ := regions T K ⟨o,Finset.mem_insert_self ..,ho⟩
  have fit (e : E) := matchSigns T K C.A f (C.R e) (C.u e) (C.v e) (C.a e) (C.b e)
    hf C.signed (C.seen e) (C.left e) (C.right e) (expand (Finset.subset_insert _ _) (clean e))
  unfold Fits at fit
  choose x y hx hy err using fit
  let a := chooseRow C.A f
  refine ⟨a,x,y,(voteWorks C.A f C.signed).1,hx,hy,?_⟩
  exact joint_bound C B cost K bound a x y err

end GroupOptimization.GeneralDeltaIP.ForestLift
