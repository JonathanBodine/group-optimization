import TrimodularIP.Sites.Local

/-! # Free centered rows and hit inequalities -/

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

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

theorem single_hit (h : LocalData D F γ I) (hs : S ⊆ I) (hm : NoMulti D I S)
    (hp : Single D F I S) : Hit h S := by
  obtain ⟨j,hf,hu⟩ := hp
  let a := fun _ : ι ↦ (2/3:ℝ)
  have hl (i) (hi : i ∈ S) : Lower D I (centered F j) i (a i) :=
    ((universal_iff h (hs hi) hf).mp (hu i hi)).1
  have hi (r : Fin n → ℤ) (hr : footprint D I r ⊆ S) :
      ∃ z : ℤ, centered F j (realVec r) - charge D S a (realVec r) = (z:ℝ) := by
    obtain ⟨z,hz⟩ := center_residue h j r
    have he : ∑ i ∈ S, ((D *ᵥ r) i : ℝ) = ∑ i ∈ I, ((D *ᵥ r) i : ℝ) := by
      apply sum_subset hs
      intro i hi hn
      exact Int.cast_eq_zero.mpr (not_ne_iff.mp fun h ↦ hn (hr (mem_footprint.mpr ⟨hi,h⟩)))
    refine ⟨z,?_⟩
    rw [hz,charge_eval,← realVec_mulVec,← he,mul_sum]
    change _ + _ - (∑ i ∈ S, (2/3:ℝ) * ((D *ᵥ r) i : ℝ)) = _
    ring
  obtain ⟨q,hq,hb,ho,he⟩ := realize_on h hs hm (center_realized D F j) hf a hl hi
  obtain ⟨t,ht,ht',hd⟩ := minimal_hit h hq hb ho
  refine ⟨hs,t,ht,ht',fun i hi ↦ ?_⟩
  have hl : 2/3 ≤ coeff h t i := (he i hi).symm.trans_le (hd i)
  exact (hit_values h ht ht' i).resolve_right (by intro e;linarith)

theorem hit_iff (h : LocalData D F γ I) (hs : S ⊆ I)
    (hn : NoTwo D I) (hc : S.card ≤ 3) (hu : ¬ Marked D I S) :
    Hit h S ↔ Single D F I S :=
  ⟨hit_single h,single_hit h hs (small hn hc hu)⟩

theorem marked_not_hit (h : LocalData D F γ I) (hm : Marked D I S) : ¬ Hit h S := by
  rintro ⟨hs,q,hq,hb,he⟩
  obtain ⟨hc,r,hr,hf⟩ := hm
  obtain ⟨j,hj⟩ := one_upper D F hq.2 hb
  let u := fun i : S ↦ realVec (lift h ⟨i.val,hs i.property⟩)
  have hx (i) (hi : i ∈ I) : (realMat D *ᵥ realVec r) i =
      (realMat D *ᵥ (∑ l : S, u l)) i := by
    rw [reading_bit h hr hi,hf,mulVec_sum,Finset.sum_apply]
    by_cases hs' : i ∈ S
    · rw [sum_eq_single (⟨i,hs'⟩ : S)]
      · simp [u,(unit_eval h _).2 i hi,bit,hs']
      · intro l _ hl
        have hn : i ≠ l.val := fun e ↦ hl (Subtype.ext e.symm)
        simp [u,(unit_eval h _).2 i hi,hn]
      simp
    rw [show bit S i = 0 from ite_eq_right hs']
    symm
    apply sum_eq_zero
    intro l _
    have hn : i ≠ l.val := fun e ↦ hs' (e ▸ l.property)
    simp [u,(unit_eval h _).2 i hi,hn]
  have hval : reading D F q (realVec r) = 2 := by
    rw [same hq hx,reading,mulVec_sum,dotProduct_sum,
      sum_congr rfl (fun l _ ↦ he ⟨l.val,hs l.property⟩ l.property)]
    simp [hc];norm_num
  have hl : reading D F q (realVec r) ≤ -(F *ᵥ realVec r) j := hj _ hr.nonneg
  linarith [(abs_le.mp (h.rows.loose_le hr j)).1]

end Projection
end GroupOptimization.TrimodularIP.Sites
