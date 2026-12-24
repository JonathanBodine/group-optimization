import TrimodularIP.Sites.Normal

/-! # Projected directions and their lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def Over (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (v : Fin n → ℝ) (u : ι → ℝ) :=
  ∀ i ∈ I, (realMat D *ᵥ v) i = u i

def Admitted (h : LocalData D F γ I) (u w : ι → ℝ) :=
  ∀ q, Cancellation D F I q → normal h q ⬝ᵥ u = beta q → normal h q ⬝ᵥ w ≤ 0

theorem over_dot (h : LocalData D F γ I) (hv : Over D I v u) (q : Index ι κ → ℤ) :
    normal h q ⬝ᵥ (realMat D *ᵥ v) = normal h q ⬝ᵥ u := by
  rw [normal_eval,normal_eval]
  exact congrArg _ (funext fun i ↦ hv _ i.property)

omit [Fintype ι] in
theorem over_wt (hv : Over D I v u) : wt D I v = ∑ i ∈ I, u i := by
  rw [wt_eval]
  exact sum_congr rfl hv

omit [Fintype κ] in
theorem project_vertex (h : LocalData D F γ I) (hu : Feasible D F I u)
    (hp : ProjectedVertex D F Set.univ I u) : ∃ v, Vertex D F v ∧ Over D I v u := by
  obtain ⟨y,hy,he⟩ := hu
  have hf : Fiber D F Set.univ I u y := ⟨Set.subset_univ _,hy,he⟩
  obtain ⟨v,hv,_⟩ := hf.corner h.rows 0
  exact ⟨v,hv.vertex (Set.subset_univ _) hp Subset.rfl (fun _ hi hn ↦ (hn hi).elim),hv.1.readings⟩

theorem short {α : Type} {L : Set α} (fin : L.Finite) (f d : α → ℝ)
    (hf : ∀ i ∈ L, 0 ≤ f i) (hd : ∀ i ∈ L, f i = 0 → d i ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ L, t * d i ≤ f i := by
  induction L,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨t,ht,he⟩ := ih (fun i hi ↦ hf i (.inr hi)) (fun i hi ↦ hd i (.inr hi))
    by_cases ha : d a ≤ 0
    · refine ⟨t,ht,?_⟩
      rintro i (rfl|hi)
      · exact (mul_nonpos_of_nonneg_of_nonpos ht.le ha).trans (hf _ (.inl rfl))
      exact he i hi
    have hp : 0 < f a := lt_of_le_of_ne (hf a (.inl rfl))
      (fun h ↦ ha (hd a (.inl rfl) h.symm))
    have ha' := lt_of_not_ge ha
    refine ⟨min t (f a / d a),lt_min ht (div_pos hp ha'),?_⟩
    rintro i (rfl|hi)
    · exact (le_div_iff₀ ha').mp (min_le_right _ _)
    rcases le_total 0 (d i) with h|h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h).trans (he i hi)
    exact (mul_nonpos_of_nonneg_of_nonpos (le_min ht.le (div_pos hp ha').le) h).trans
      (hf i (.inr hi))

theorem finite_cancellations (h : LocalData D F γ I) :
    Set.Finite {q | Cancellation D F I q} := by
  apply (Set.finite_Icc (0 : Index ι κ → ℤ) 1).subset
  intro q hq
  exact ⟨hq.2,fun i ↦ by change q i ≤ 1;rcases binary h hq i with e|e <;> omega⟩

theorem admitted_step (h : LocalData D F γ I) (hu : Feasible D F I u) (hw : Admitted h u w) :
    ∃ t : ℝ, 0 < t ∧ Feasible D F I (u + t • w) := by
  obtain ⟨t,ht,he⟩ := short (finite_cancellations h)
    (fun q ↦ beta q - normal h q ⬝ᵥ u) (fun q ↦ normal h q ⬝ᵥ w)
    (fun q hq ↦ sub_nonneg.mpr ((feasible_iff h u).mp hu q hq))
    (fun q hq he ↦ hw q hq (sub_eq_zero.mp he).symm)
  refine ⟨t,ht,(feasible_iff h _).mpr fun q hq ↦ ?_⟩
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  linarith [he q hq]

theorem lift_direction (h : LocalData D F γ I) (hv : InQ3 D F v) (he : Over D I v u)
    (hw : Admitted h u w) : ∃ d, 0 ≤ T D F v d ∧ Over D I d w := by
  obtain ⟨t,ht,y,hy,hy'⟩ := admitted_step h ⟨v,hv,he⟩ hw
  refine ⟨t⁻¹ • (y-v),?_,fun i hi ↦ ?_⟩
  · rw [map_smul]
    exact smul_nonneg (inv_pos.mpr ht).le (T_slab hy)
  simp [mulVec_smul,mulVec_sub,hy' i hi,he i hi,ht.ne']

theorem tight_direction (h : LocalData D F γ I) {m : ℤ} (hc : Chart D F γ v m)
    (he : Over D I v u) (hz : Circuit (T D F v).range z)
    (hd : T D F v d = realVec z) (hn : 0 ≤ z) :
    Admitted h u (realMat D *ᵥ d) := by
  intro q hq ht
  have hs := hc.third hz hd hn
  have hl := (feasible_iff h (realMat D *ᵥ (v + (1/3:ℝ) • d))).mp ⟨_,hs,fun _ _ ↦ rfl⟩ q hq
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,over_dot h he] at hl
  linarith

end Projection
end GroupOptimization.TrimodularIP.Sites
