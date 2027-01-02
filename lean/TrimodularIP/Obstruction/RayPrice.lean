import TrimodularIP.Obstruction.FreeSystem
import TrimodularIP.Sites.AnchorGrid

/-! # A lower estimate for the free-row price using only real combinations -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

def Clear (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) :=
  ∀ T ⊆ S, ¬ Marked D I T

/-- The argument of Admissible.dominant with only the needed local
no-multisite condition. This works after contraction without H2. -/
theorem dominate_small (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k)) (hs : S ⊆ I) (hu : ∀ i ∈ S, Universal D I (centered F k) i)
    (hc : S.card ≤ 3) (he : ¬ Marked D I S) : Dominant D I (centered F k) S := by
  obtain ⟨y,T,hnn,ho,ht,hd,hy⟩ := dominant h hf (a := bit S)
    (fun i _ ↦ by simp [bit];split <;> norm_num)
  obtain ⟨v,hv,u,hu',rfl⟩ := (minkowski h hs (small hn hc he)).mp ⟨hnn,ho⟩
  have hmin (i) (hi : i ∈ S) : 2/3 ≤ centered F k (u i) :=
    ((universal_iff h (hs hi) hf).mp (hu i hi)).1 _ (hull_subset h i (hu' i hi))
  have hle := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul] at hle
  rw [map_add,map_sum,score_bit hs] at hy
  have hcard : S.card ≤ (T ∩ S).card := by
    exact_mod_cast (show (S.card:ℝ) ≤ ((T ∩ S).card:ℝ) by linarith [hf _ hv])
  have hs' : S ⊆ T := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hcard)
  intro z hz
  apply le_trans _ (hd z hz)
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg hs' (fun i _ _ ↦ hz i)) le_rfl

variable {ρ : ℝ} {a : ι → ℝ}

def Rate (D : Matrix ι (Fin n) ℤ) (I S : Finset ι) (ρ : ℝ) :=
  ∀ r, PositionRay D r → footprint D I r ⊆ S →
    ∃ T ⊆ footprint D I r, T.card ≤ 3 ∧ ¬ Marked D I T ∧
      ρ * ((footprint D I r).card : ℝ) ≤ T.card

theorem Rate.ray (hr : Rate D I S ρ) (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k)) (hs : S ⊆ I)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i)
    (hp : PositionRay D r) (ht : footprint D I r ⊆ S) :
    (ρ - 1/3) * wt D I (realVec r) ≤ centered F k (realVec r) := by
  obtain ⟨T,hT,hc,he,hρ⟩ := hr _ hp ht
  have hh := dominate_small h hn hf ((hT.trans ht).trans hs) (fun i hi ↦ hu i (ht (hT hi)))
    hc he _ hp.nonneg
  rw [score_over ((ray_fiber h hp (ht.trans hs)).mpr rfl).2 ((hT.trans ht).trans hs),
    score_bit (ht.trans hs),inter_eq_left.mpr hT] at hh
  rw [wt_int,Projection.height h hp,Int.cast_natCast]
  linarith


theorem Rate.select (hr : Rate D I S ρ) (h : LocalData D F γ I) (hn : NoTwo D I)
    (hf : Free D I (centered F k)) (hs : S ⊆ I)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hz : ∀ i ∉ S, a i = 0) :
    ∃ W ⊆ S, Clear D I W ∧ ρ * (∑ i ∈ I, a i) ≤ ∑ i ∈ W, a i := by
  obtain ⟨y,T,hy,ho,ht,hd,he⟩ := dominant h hf ha
  have hc := hd.admissible h ht
  refine ⟨T ∩ S,inter_subset_right,fun U hh ↦ hc.2.2 U (hh.trans inter_subset_left),?_⟩
  have hv : wt D I y = ∑ i ∈ I, a i := by
    rw [wt_eval]
    exact sum_congr rfl ho
  have hb : (ρ - 1/3) * wt D I y ≤ centered F k y := by
    obtain ⟨m,r,w,_,hp,hy'⟩ := decomposePositionReal h.rows.rounding hy
    have ht' (j) : footprint D I (r j) ⊆ S := by
      intro i hi
      by_contra hh
      have hv := ho i (mem_footprint.mp hi).1
      rw [← hy',mulVec_sum,Finset.sum_apply,hz _ hh] at hv
      have hle := single_le_sum (f := fun l ↦ (realMat D *ᵥ (w l • realVec (r l))) i)
        (fun l _ ↦ by rw [mulVec_smul];exact smul_nonneg (hp l).2.le (hp l).1.nonneg i)
        (mem_univ j)
      rw [mulVec_smul,Pi.smul_apply,reading_bit h (hp j).1 (mem_footprint.mp hi).1,
        bit,ite_eq_left hi,smul_eq_mul,mul_one,hv] at hle
      exact (hp j).2.not_ge hle
    rw [← hy',map_sum,map_sum,mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.ray h hn hf hs hu (hp j).1 (ht' j)) (hp j).2.le
  rw [hv,he,score] at hb
  rw [sum_subset inter_subset_left (fun i hi hnot ↦ hz i (fun hin ↦ hnot (mem_inter.mpr ⟨hi,hin⟩)))]
  linarith

end GroupOptimization.TrimodularIP.Obstruction
