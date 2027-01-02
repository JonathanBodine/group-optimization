import TrimodularIP.Positive.Patch

/-!
# Integral generators of a third-step patch (§10, sampling)

Both chart denominators divide six. Clearing the additional third in
the step therefore takes a factor of eighteen. The two scaled points
generate exactly the position support used by the vertex and direction.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v d : Fin n → ℝ} {p : ℤ} {q : ι ⊕ κ → ℤ}
  {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {ℓ : ι → ℝ}
  {S : Set ι} {I U : Finset ι} {δ : ℝ}

variable [Fintype ι] [Fintype κ]

theorem Chart.third_grid (h : Chart D F γ v p) (hd : LatticeStep (T D F v d)) (i : ι) :
    ∃ a b : ℤ, 18 * (realMat D *ᵥ v) i = a ∧
      6 * (realMat D *ᵥ d) i = b ∧
      18 * (realMat D *ᵥ (v + (1/3:ℝ) • d)) i = ((a+b : ℤ) : ℝ) := by
  obtain ⟨a,ha⟩ := h.grid (.inl i)
  rw [read_old] at ha
  obtain ⟨b,hb⟩ := h.steps d hd (.inl i)
  change (p:ℝ) * (realMat D *ᵥ d) i = b at hb
  obtain ⟨m,hm⟩ : ∃ m : ℤ, (m:ℝ) * p = 6 := by
    rcases h.prime with rfl|rfl
    · exact ⟨3,by norm_num⟩
    exact ⟨2,by norm_num⟩
  have ea : 18 * (realMat D *ᵥ v) i = ((3*m*a : ℤ) : ℝ) := by
    push_cast
    rw [← ha]
    linear_combination -3 * (realMat D *ᵥ v) i * hm
  have eb : 6 * (realMat D *ᵥ d) i = ((m*b : ℤ) : ℝ) := by
    push_cast
    rw [← hb,← mul_assoc,hm]
  refine ⟨_,_,ea,eb,?_⟩
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,← ea,← eb]
  ring

theorem Chart.third_integral (h : Chart D F γ v p) (hr : MassRows D F γ)
    (hd : LatticeStep (T D F v d)) :
    ∃ a b : Fin n → ℤ, realVec a = (18:ℝ) • v ∧ realVec b = (6:ℝ) • d ∧
      realVec (a+b) = (18:ℝ) • (v + (1/3:ℝ) • d) := by
  choose row he using hr.identityRows
  choose a b ha hb hc using fun k ↦ h.third_grid hd (row k)
  refine ⟨a,b,?_,?_,?_⟩
  · ext k
    rw [realVec_apply,← ha,he,Pi.smul_apply,smul_eq_mul]
  · ext k
    rw [realVec_apply,← hb,he,Pi.smul_apply,smul_eq_mul]
  · ext k
    rw [realVec_apply,Pi.add_apply,← hc,he,Pi.smul_apply,smul_eq_mul]

omit [Fintype ι] [Fintype κ] in
theorem third_support (D : Matrix ι (Fin n) ℤ) (v d : Fin n → ℝ) :
    supp D ((18:ℝ) • v) ∪ supp D ((18:ℝ) • (v + (1/3:ℝ) • d)) =
      supp D v ∪ supp D d := by
  ext i
  simp only [Set.mem_union,supp,mem_support,mulVec_smul,mulVec_add,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul]
  by_cases hv : (realMat D *ᵥ v) i = 0 <;> simp [hv]

theorem Chart.third_price (h : Chart D F γ v p) (hl : Loss D L ℓ)
    (hq : Circuit (T D F v).range q) (hd : T D F v d = realVec q) :
    L ((18:ℝ) • v) + L ((18:ℝ) • (v + (1/3:ℝ) • d)) ≤
      54 * L v + 6 * (oldLoss D κ v ℓ ⬝ᵥ T D F v d) := by
  have he := h.derivative hq hd hl.nonneg
  rw [hl.eval,hl.eval] at he
  simp only [map_smul,map_add,smul_eq_mul]
  linarith

/-- The listed units contribute at most one δ per site in U. -/
theorem Context.third_generators (c : Context D F γ j S I L ℓ δ)
    (h : Chart D F γ v p) (hq : Circuit (T D F v).range q)
    (hd : T D F v d = realVec q) (hn : 0 ≤ q) (hu : U ⊆ I) :
    InQ3 D F (v + (1/3:ℝ) • d) ∧
    ∃ (a b : Fin n → ℤ) (u : ι → Fin n → ℤ),
      realVec a = (18:ℝ) • v ∧ realVec b = (18:ℝ) • (v + (1/3:ℝ) • d) ∧
      (∀ i ∈ U, Lift D S I i (u i)) ∧
      supp D (realVec a) ∪ supp D (realVec b) = supp D v ∪ supp D d ∧
      L (realVec a) + L (realVec b) + ∑ i ∈ U, L (realVec (u i)) ≤
        54 * L v + 6 * (oldLoss D κ v ℓ ⬝ᵥ T D F v d) + U.card * δ := by
  obtain ⟨a,b,ha,_,hb⟩ := h.third_integral c.data.rows (d := d) ⟨q,hd.symm⟩
  choose! u he hl using c.cheap
  refine ⟨h.third hq hd hn,a,a+b,u,ha,hb,fun i hi ↦ he i (hu hi),?_,?_⟩
  · rw [ha,hb,third_support]
  rw [ha,hb]
  refine add_le_add (h.third_price c.loss hq hd) ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul U (fun i ↦ L (realVec (u i))) δ
    (fun i hi ↦ hl i (hu hi))

/-- On the patch obtained by adjoining the units, the original vertex
and direction both remain visible. For the support fee alone we can
charge just the positive positions at v and the old zeros used by d. -/
theorem Context.third_patch (c : Context D F γ j S I L ℓ δ)
    (h : Chart D F γ v p) (hq : Circuit (T D F v).range q)
    (hd : T D F v d = realVec q) (hn : 0 ≤ q) (hu : U ⊆ I)
    (hw : Within (supp D v ∪ supp D d) S I U)
    (hc : 3 * L v + oldLoss D κ v ℓ ⬝ᵥ T D F v d + U.card * δ < 1/12) :
    ∃ P, Patch D F γ j P U ∧ Within P S I U ∧ On D P v ∧ On D P d ∧
      On D P (v + (1/3:ℝ) • d) ∧ InQ3 D F (v + (1/3:ℝ) • d) ∧
      fee ℓ P ≤ 3 * L v + oldLoss D κ v ℓ ⬝ᵥ T D F v d + U.card * δ := by
  have hf : fee ℓ (supp D v ∪ supp D d) ≤ 3 * L v + oldLoss D κ v ℓ ⬝ᵥ T D F v d := by
    refine le_trans (fee_mono c.loss.nonneg ?_) ((fee_union c.loss.nonneg _ _).trans
      (add_le_add (c.loss.vertex h) (c.loss.direction hn hd)))
    intro i hi
    by_cases he : i ∈ supp D v
    · exact Or.inl he
    exact Or.inr ⟨hi.resolve_left he,he⟩
  have hb := add_le_add hf (le_refl ((U.card:ℝ) * δ))
  obtain ⟨P,hp,hw',hf',hpatch⟩ := c.patch hu hw (hb.trans_lt hc)
  have hv : On D P v := fun _ hi ↦ hp (Or.inl hi)
  have hy : On D P d := fun _ hi ↦ hp (Or.inr hi)
  refine ⟨P,hpatch,hw',hv,hy,?_,h.third hq hd hn,hf'.trans hb⟩
  intro i hi
  by_contra hn'
  exact hi (by simp [mulVec_add,mulVec_smul,hv.off hn',hy.off hn'])

end GroupOptimization.TrimodularIP.Positive
