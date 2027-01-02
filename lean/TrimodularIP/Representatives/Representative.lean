import TrimodularIP.Representatives.Pull

/-! # Signed-split representatives, Proposition 4.1 and Theorem 1.2 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule ℝ (ι → ℝ)}
  {F : κ → ι → ℤ} {h k r q : ι → ℤ} {p : ℕ} {D : Set ι}
  {x b : ι → ℝ} {δ β : ℝ}
  {y z a : ι → ℝ}

theorem signedCopies (r : ι → ℤ) (D : Set ι) (x : ι → ℝ)
    (hpos : ∀ i ∈ D, r i ≠ 0 → 0 < (r i : ℝ) * x i) :
    ∃ (κ : Type) (_ : Fintype κ) (F : κ → ι → ℤ), Copies F ∧
      (∀ j, 0 < realVec (F j) ⬝ᵥ x) ∧
      ∀ v : ι → ℤ, (∑ j, F j ⬝ᵥ v) + r ⬝ᵥ hide D v = r ⬝ᵥ v := by
  let n := fun i ↦ if i ∈ D then (r i).natAbs else 0
  let σ := fun i ↦ if 0 < r i then (1 : ℤ) else -1
  let F : (Σ i, Fin (n i)) → ι → ℤ := fun j ↦ Pi.single j.1 (σ j.1)
  refine ⟨_,inferInstance,F,fun j ↦ .inr ⟨j.1,σ j.1,by unfold σ; split <;> decide,rfl⟩,?_,?_⟩
  · rintro ⟨i,j⟩
    have hj := j.isLt
    have hi : i ∈ D := by by_contra he; simp [n,he] at hj
    have hn : r i ≠ 0 := by intro he; simp [n,he] at hj
    have hh := hpos i hi hn
    have hf : realVec (F ⟨i,j⟩) = Pi.single i (σ i : ℝ) := by
      ext k
      by_cases hk : k = i <;> simp [F,hk]
    rw [hf,single_dotProduct]
    rcases lt_or_gt_of_ne hn with h|h
    · have hh' : x i < 0 := neg_of_mul_pos_right hh (by exact_mod_cast h.le)
      simp [σ,not_lt.mpr h.le,hh']
    · have hh' : 0 < x i := pos_of_mul_pos_right hh (by exact_mod_cast h.le)
      simp [σ,h,hh']
  · intro v
    rw [Fintype.sum_sigma,dotProduct,dotProduct,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ D
    · simp only [F,single_dotProduct,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        hide_of_mem _ hi,mul_zero,add_zero,n,ite_eq_left hi,← mul_assoc]
      have hs : ((r i).natAbs : ℤ) * σ i = r i := by
        unfold σ
        split
        · next h => simp [abs_of_pos h]
        · next h => simp [abs_of_nonpos (le_of_not_gt h)]
      rw [hs]
    · simp [n,hi]

theorem signedPositive (hs : SignedSplit V (realVec h) x y z a b)
    (hc : Conforms (realVec r) a) (i : ι) (hi : i ∈ support y ∪ support z) (hn : r i ≠ 0) :
    0 < (r i : ℝ) * (y-z) i := by
  have hne : realVec r i ≠ 0 := by simpa using hn
  have ha : a i ≠ 0 := fun hh ↦ hne ((hc i).1 hh)
  have hm := hc.strict hne
  rw [mul_comm] at hm
  have hb : 0 ≤ b i := hs.b_nonneg i
  have hy : 0 ≤ y i := hs.y_nonneg i
  have hz : 0 ≤ z i := hs.z_nonneg i
  rw [Pi.sub_apply]
  rcases hi with hi|hi
  · have he := hs.pos i hi
    have hz' : z i = 0 := by by_contra! h'; have := hs.neg i h'; apply ha; linarith
    rw [hz',sub_zero]
    exact mul_pos (pos_of_mul_pos_left hm (by linarith)) (lt_of_le_of_ne hy (Ne.symm hi))
  · have he := hs.neg i hi
    have hy' : y i = 0 := by by_contra! h'; have := hs.pos i h'; apply ha; linarith
    rw [hy',zero_sub]
    exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hm (by linarith))
      (neg_neg_of_pos (lt_of_le_of_ne hz (Ne.symm hi)))

/-- Solve on the retained exterior coordinates, then extend the integral
row by zero. The omitted indices are exactly those used by the projection. -/
theorem Expansion.projectedRepresentative (e : Expansion V D F p h k r) (hb : 0 ≤ b)
    (hc : Covers (project V D) p k b 18) (hx : x ∈ V) (hn : 0 ≤ x) :
    ∃ (T : Set (ι ⊕ κ)) (g : ι ⊕ κ → ℤ) (a : ι → ℤ),
      T ⊆ (support (pad κ r))ᶜ ∧ Disjoint T (internal ι κ : Set (ι ⊕ κ)) ∧
      ColoringProblem (project (expanded V D F) T) (internal ι κ) p (pad κ r) g
        (support (pad κ r))ᶜ (row (pad κ b)) (1/12) 18 ∧
      (∀ i ∈ omittedPositions D T, a i = 0) ∧
      (∀ v : ι → ℤ, realVec v ∈ V → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      cost (realVec a) x ≤ 3 * cost (realVec r) (hide D x) + 36 * (b ⬝ᵥ hide D x) := by
  obtain ⟨T,g,u,hs,hi,P,hzero,hu,hub⟩ := e.projectedBox hb hc hx hn
  let U := omittedPositions D T
  obtain ⟨w,a,hw,hl,hr,ha,_,hcost,_⟩ :=
    integralBoxDuality (unit_project e.unit U) (integral_row _ u) hn
  refine ⟨T,g,hide U a,hs,hi,P,fun _ hi ↦ hide_of_mem _ hi,?_,?_⟩
  · intro v hm
    have hm' : realVec (hide U v) ∈ project V U := by
      rw [← hide_realVec]
      exact hide_mem _ hm
    have he : a ⬝ᵥ hide U v = u ⬝ᵥ hide U v := by
      apply Int.cast_injective (α := ℝ)
      rw [← realVec_dot,← realVec_dot,ha _ hm']
    rw [hide_dot,he,dot_hide hzero]
    exact hu _ hm
  apply le_trans _ (hcost.trans_le (hub w hw hl hr))
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hn i)
  by_cases hi : i ∈ U <;> simp [hide,hi]

theorem representativeFromSplit : RepresentativeFromSplit := by
  intro ι _ V p h x y z a b W hv hp hb hx hn hs hc hcost
  let D := support y ∪ support z
  obtain ⟨_,k,_,hd,hext⟩ := exteriorDescent hv (by omega : 0 < p) hb hs hc
  have hprice : b ⬝ᵥ hide D x ≤ 30 * W := by
    apply le_trans _ hcost
    apply le_of_eq
    unfold exteriorCost
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : y i = 0 <;> by_cases hj : z i = 0 <;> simp [hide,D,hi,hj]
  have hi : IntegralOn V a := by
    intro q hq
    exact ⟨_,(hs.represents _ hq).trans (realVec_dot _ _)⟩
  obtain ⟨r,hcon,he,_,hmin⟩ := integralSignedMinimum hv hi (hide_nonneg D hn)
  have heq (v : ι → ℤ) (hm : realVec v ∈ V) : r ⬝ᵥ v = h ⬝ᵥ v := by
    apply Int.cast_injective (α := ℝ)
    rw [← realVec_dot,← realVec_dot,he _ hm,hs.represents _ hm]
  have hbound : cost (realVec r) (hide D x) ≤ 30 * W := by
    apply le_trans (hmin a (Conforms.refl a) (fun _ _ ↦ rfl))
    exact le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hs.dominates i)
      (hide_nonneg D hn i)) hprice
  obtain ⟨κ,inst,F,hf,hpos,hval⟩ := signedCopies r D (y-z) (signedPositive hs hcon)
  have hys : support (y-z) ⊆ D := by
    intro i hi
    by_contra h
    simp only [D,Set.mem_union,mem_support,not_or,not_not] at h
    exact hi (by simp [h.1,h.2])
  have e : Expansion V D F p h k r :=
    ⟨hv,hp,hf,hb,hd,⟨y-z,V.sub_mem hs.y_mem hs.z_mem,hys,hpos⟩,
      fun v hm ↦ (hval v).trans (heq v hm)⟩
  obtain ⟨_,_,g,_,_,_,_,hg,hg'⟩ := e.projectedRepresentative hs.b_nonneg hext hx hn
  exact ⟨g,hg,by linarith only [hg',hbound,hprice]⟩

/-- Theorem 1.2, mathematical existence on an arbitrary TU kernel. -/
theorem representingCongruence {T : Matrix κ ι ℤ} (ht : T.IsTotallyUnimodular)
    (hp : p = 2 ∨ p = 3) (hb : ∀ q, Circuit (null T) q → |h ⬝ᵥ q| ≤ 3)
    (hx : x ∈ null T) (hn : 0 ≤ x) (hc : 0 ≤ b) (hcover : Covers (null T) p h b 1) :
    ∃ a : ι → ℤ, (∀ v : ι → ℤ, realVec v ∈ null T → a ⬝ᵥ v ≡ h ⬝ᵥ v [ZMOD p]) ∧
      cost (realVec a) x ≤ 1170 * (b ⬝ᵥ x) :=
  congruenceRepresentative representativeFromSplit (.of_null ht) hp hb hx hn hc hcover

end GroupOptimization.TrimodularIP.Representatives
