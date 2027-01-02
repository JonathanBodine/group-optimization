import TrimodularIP.Positive.ChangeBasis

/-!
# Localized patches at price below one (§10)

The price test excludes target points even when no site occurs. A site
is needed for the restricted character to be nonzero modulo three.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {j : κ}
  {L : (Fin n → ℝ) →ₗ[ℝ] ℝ} {ℓ : ι → ℝ} {S Q : Set ι} {I U : Finset ι}

/-- A single positive scale works on all readings, even for the zero vector. -/
theorem scale_support {x : Fin n → ℝ} (hx : 0 ≤ realMat D *ᵥ x) :
    ∃ a : ℝ, 0 < a ∧ supp D (a • x) = supp D x ∧
      ∀ i ∈ supp D x, 1 ≤ (realMat D *ᵥ (a • x)) i := by
  let d := realMat D *ᵥ x
  let a := 1 + ∑ i, (d i)⁻¹
  have hn (i) : 0 ≤ (d i)⁻¹ := inv_nonneg.mpr (hx i)
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ ↦ hn i)
  refine ⟨a,ha,?_,?_⟩
  · ext i
    simp [supp,mem_support,mulVec_smul,ha.ne']
  intro i hi
  have hp : 0 < d i := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hb : (d i)⁻¹ ≤ a :=
    (single_le_sum (f := fun k ↦ (d k)⁻¹) (fun k _ ↦ hn k) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact (inv_mul_cancel₀ hp.ne').symm.le.trans (mul_le_mul_of_nonneg_right hb hp.le)

omit [Fintype ι] in
/-- Every slab reading on the patch is bounded by the reading of the
sum of the scaled witnesses. -/
theorem scaled_domination {A : Finset τ} {x : τ → Fin n → ℝ} {w : Fin n → ℝ}
    (hx : ∀ t ∈ A, ∀ i ∈ supp D (x t), 1 ≤ (realMat D *ᵥ x t) i)
    (hw : On D (⋃ t ∈ A, supp D (x t)) w) (hb : InQ3 D F w) :
    realMat D *ᵥ w ≤ realMat D *ᵥ (∑ t ∈ A, x t) := by
  intro i
  rw [mulVec_sum,Finset.sum_apply]
  have hn (t) (ht : t ∈ A) : 0 ≤ (realMat D *ᵥ x t) i := by
    by_cases he : (realMat D *ᵥ x t) i = 0
    · exact he.ge
    exact zero_le_one.trans (hx t ht i he)
  by_cases hi : i ∈ ⋃ t ∈ A, supp D (x t)
  · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hi
    obtain ⟨ht,he⟩ := Set.mem_iUnion.mp ht
    exact ((hb.1 i).2.trans (hx t ht i he)).trans
      (single_le_sum (f := fun k ↦ (realMat D *ᵥ x k) i) hn ht)
  rw [hw.off hi]
  exact sum_nonneg hn

/-- The family may include its chosen unit lifts. Every nonzero reading
of every scaled witness must be at least one. -/
theorem Loss.scaled_family (h : Loss D L ℓ) {A : Finset τ} {x : τ → Fin n → ℝ}
    (hx : ∀ t ∈ A, ∀ i ∈ supp D (x t), 1 ≤ (realMat D *ᵥ x t) i) :
    fee ℓ (⋃ t ∈ A, supp D (x t)) ≤ ∑ t ∈ A, L (x t) := by
  apply (fee_iUnion h.nonneg A (fun t ↦ supp D (x t))).trans
  apply sum_le_sum
  intro t ht
  rw [← h.eval,fee,dotProduct]
  apply sum_le_sum
  intro i _
  split
  · next hi =>
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hx t ht i hi) (show 0 ≤ ℓ i from h.nonneg i)
  · next hi =>
    have hz : (realMat D *ᵥ x t) i = 0 := not_ne_iff.mp hi
    simp [hz]

/-- The fee bound suffices on any support, including a site-free one. -/
theorem Loss.exclude_patch (h : Loss D L ℓ) (hn : NoCheapTarget D F γ L)
    (hc : fee ℓ Q < 1) (w : Fin n → ℤ) (hw : On D Q (realVec w))
    (hb : InQ3 D F (realVec w)) : ¬ TargetResidue γ w :=
  fun ht ↦ (hn w hb ht).not_ge ((h.price hw hb).trans hc.le)

/-- The parent site equation restricts to the sites used on the patch.
The supplied lifts need only be supported there. -/
theorem Local.on_patch (h : Local D F γ j S I) (hu : U ⊆ I)
    (hw : Within Q S I U) (hl : ∀ i ∈ U, ∃ r, Lift D Q I i r) :
    Local D F γ j Q U := by
  refine ⟨h.rows,?_,fun x hx ↦ (h.eq x (hx.mono hw.1)).trans (hw.sum hu hx).symm⟩
  intro i hi
  obtain ⟨r,hr,ho,he⟩ := hl i hi
  exact ⟨r,hr,ho,fun k hk ↦ he k (hu hk)⟩

/-- H1 and H2 in the actual support chart at price below one.
For scaled witnesses the fee hypothesis follows from Loss.scaled_family. -/
theorem Local.price_restriction [Fintype κ] (h : Local D F γ j Q U) (hu : U.Nonempty)
    (hl : Loss D L ℓ) (hn : NoCheapTarget D F γ L) (hc : fee ℓ Q < 1) :
    ∃ (s : ℕ) (P : Matrix (Fin n) (Fin s) ℤ) (u : Fin s → Q),
      Restriction D F γ Q U P u ∧ Projection.Excludes (D * P) (F * realMat P) (γ ᵥ* P) := by
  obtain ⟨s,P,u,c⟩ := h.restriction hu
  refine ⟨s,P,u,c,?_⟩
  intro r hr ht
  apply hl.exclude_patch hn hc (P *ᵥ r)
  · rw [realVec_mulVec]
    exact c.chart.supported _
  · rw [realVec_mulVec]
    exact (restrict_slab D F P _).mp hr
  unfold TargetResidue at *
  rwa [dotProduct_mulVec]

/-- With no sites the parent equation forces every restricted coefficient
to vanish modulo three, so no chart of this face can satisfy H1. -/
theorem Local.empty_character (h : Local D F γ j Q ∅) {s : ℕ}
    {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → Q} (c : Face.Chart D Q P u) :
    (∀ i, (3 : ℤ) ∣ (γ ᵥ* P) i) ∧
      ¬ Projection.LocalData (D * P) (F * realMat P) (γ ᵥ* P) ∅ := by
  have hz (i) : (3 : ℤ) ∣ (γ ᵥ* P) i := by
    simpa only [sum_empty,zero_sub,dotProduct_single_one,dvd_neg] using
      h.restrict_eq c (Pi.single i 1)
  refine ⟨hz,fun hd ↦ ?_⟩
  obtain ⟨i,hi⟩ := hd.rows.nonzero
  exact hi (hz i)

end GroupOptimization.TrimodularIP.Positive
