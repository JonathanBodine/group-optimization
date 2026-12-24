import TrimodularIP.Sites.Tangent

/-! # Lemma 5.8(a), one and two anchors

Writing the unhit case as a repeated anchor makes the projected point
and the tangent direction formulas uniform.
-/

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

structure Anchors (h : LocalData D F γ I) (p l : ι) : Prop where
  left : p ∈ I
  right : l ∈ I
  unlinked : ¬ Hit h {p,l}
  hit : p ≠ l → Hit h {p}

theorem one_anchor (hp : p ∈ I) (hn : ¬ Hit h {p}) : Anchors h p p :=
  ⟨hp,hp,by simpa using hn,fun h ↦ (h rfl).elim⟩

omit [Fintype ι] in
theorem point_self (p : ι) : Positive.pair p p = Positive.single p := by
  ext i;unfold Positive.pair;ring

omit [Fintype ι] in
theorem point_at (p l : ι) (hi : i ≠ p) (hi' : i ≠ l) : Positive.pair p l i = 0 := by
  simp [Positive.pair,Positive.single,hi,hi']

theorem dot_point (u : ι → ℝ) (p l : ι) :
    u ⬝ᵥ Positive.pair p l = (2/3:ℝ) * u p + (1/3:ℝ) * u l := by
  have hs (a : ι) : Positive.single a = Pi.single a (1:ℝ) := by
    ext i;simp [Positive.single,Pi.single_apply,eq_comm]
  change u ⬝ᵥ ((2/3:ℝ) • Positive.single p + (1/3:ℝ) • Positive.single l) = _
  simp [dotProduct_add,dotProduct_smul,hs]

omit [Fintype ι] in
theorem weight_point (hp : p ∈ I) (hl : l ∈ I) :
    ∑ i ∈ I, Positive.pair p l i = 1 := by
  simp [Positive.pair,Positive.single,mul_ite,sum_add_distrib,hp,hl]
  norm_num

variable (A : Anchors h p l)
include A

theorem Anchors.hit_miss (hq : Cancellation D F I q) (hb : beta q = 1/3)
    (hp : normal h q p = 2/3) : normal h q l = -1/3 := by
  refine (normal_hit h hq hb A.right).resolve_left fun hl ↦ A.unlinked ?_
  exact both_hit h (i := ⟨p,A.left⟩) (j := ⟨l,A.right⟩) hq hb
    ((normal_in _ _ A.left).symm.trans hp) ((normal_in _ _ A.right).symm.trans hl)

theorem Anchors.feasible : Feasible D F I (Positive.pair p l) := by
  rw [feasible_iff h]
  intro q hq
  rw [dot_point]
  rcases levels h hq ⟨p,A.left⟩ with hb|hb|hb|hb
  · linarith [normal_zero h hq hb p,normal_zero h hq hb l]
  · rcases normal_hit h hq hb A.left with e|e
    · linarith [A.hit_miss hq hb e]
    linarith [(abs_le.mp (normal_bound h hq l)).2]
  · have e (i) (hi : i ∈ I) : normal h q i ≤ 1/3 := by
      rw [normal_in _ _ hi];exact two_thirds h hq hb _
    linarith [e _ A.left,e _ A.right]
  linarith [(abs_le.mp (normal_bound h hq l)).2,(abs_le.mp (normal_bound h hq p)).2]

theorem Anchors.tight (hq : Cancellation D F I q)
    (ht : normal h q ⬝ᵥ Positive.pair p l = beta q) :
    (beta q = 0 ∧ normal h q p = 0 ∧ normal h q l = 0) ∨
    (beta q = 1/3 ∧ normal h q p = 2/3 ∧ normal h q l = -1/3) ∨
    (beta q = 1 ∧ normal h q p = 1 ∧ normal h q l = 1) := by
  rw [dot_point] at ht
  have hl := (abs_le.mp (normal_bound h hq l)).2
  have hp := (abs_le.mp (normal_bound h hq p)).2
  rcases levels h hq ⟨p,A.left⟩ with hb|hb|hb|hb
  · left
    have hl := normal_zero h hq hb l
    have hp := normal_zero h hq hb p
    exact ⟨hb,by linarith,by linarith⟩
  · rcases normal_hit h hq hb A.left with e|e
    · exact .inr (.inl ⟨hb,e,A.hit_miss hq hb e⟩)
    linarith
  · have e (i) (hi : i ∈ I) : normal h q i ≤ 1/3 := by
      rw [normal_in _ _ hi];exact two_thirds h hq hb _
    linarith [e _ A.left,e _ A.right]
  exact .inr (.inr ⟨by linarith,by linarith,by linarith⟩)

theorem Anchors.cover (hex : Excludes D F γ) : Covered h {p,l} := by
  by_cases hn : p = l
  · subst l
    let q : Index ι κ → ℤ := atom (.inl p,true)
    have he : realVec q ∈ orth (freeSpace D F I) := by
      rintro _ ⟨y,hy,rfl⟩
      change reading D F q y = 0
      rw [show q = atom (.inl p,true) from rfl,atom_read]
      exact mem_kernel.mp hy _ A.left
    have hv : coeff h q ⟨p,A.left⟩ = 1 := by
      rw [coeff,show q = atom (.inl p,true) from rfl,atom_read]
      exact ((unit_eval h _).2 p A.left).trans (ite_eq_left rfl)
    obtain ⟨t,ht,hb,hg⟩ := minimal_cover h (atom_nn _) (atom_beta _) he hv.ge hv.ge A.unlinked
    have h1 : normal h t p = 1 := by
      rw [normal_in h t A.left]
      exact le_antisymm (abs_le.mp (coeff_abs h ht _)).2 (hv.ge.trans (hg _))
    rw [insert_eq_of_mem (mem_singleton_self p),covered_def]
    exact ⟨singleton_subset_iff.mpr A.left,t,ht,hb,by simpa using h1⟩
  exact (hit_or_cover h hex A.left A.right hn).resolve_left A.unlinked

theorem Anchors.projected (hex : Excludes D F γ) :
    ProjectedVertex D F Set.univ I (Positive.pair p l) := by
  by_cases hn : p = l
  · subst l
    rw [point_self]
    exact single_extreme _
  obtain ⟨_,t,ht,hb,ht'⟩ := (covered_def _ _).mp (A.cover hex)
  obtain ⟨_,q,hq,hb',hq'⟩ := (hit_def _ _).mp (A.hit hn)
  have hq1 := hq' p (mem_singleton_self p)
  have hq2 := A.hit_miss hq hb' hq1
  have ht1 := ht' p (by simp)
  have ht2 := ht' l (by simp)
  intro x y hx hy _ _ he
  have hz (i) (hi : i ∈ I) (hp : i ≠ p) (hl : i ≠ l) :
      (realMat D *ᵥ x) i = 0 ∧ (realMat D *ᵥ y) i = 0 := by
    have e := he i hi
    rw [point_at _ _ hp hl] at e
    constructor <;> linarith [(hx.1 i).1,(hy.1 i).1]
  have tight_eq (r : Index ι κ → ℤ) (hr : Cancellation D F I r)
      (ht : (2/3:ℝ) * normal h r p + (1/3:ℝ) * normal h r l = beta r) :
      normal h r p * (realMat D *ᵥ x) p + normal h r l * (realMat D *ᵥ x) l = beta r := by
    have calc_eq (w : Fin n → ℝ) (hw : InQ3 D F w)
        (hz' : ∀ i ∈ I, i ≠ p → i ≠ l → (realMat D *ᵥ w) i = 0) :
        normal h r p * (realMat D *ᵥ w) p + normal h r l * (realMat D *ᵥ w) l ≤ beta r := by
      have hv := (feasible_iff h _).mp
        (show Feasible D F I (realMat D *ᵥ w) from ⟨_,hw,fun _ _ ↦ rfl⟩) r hr
      rw [← sum_pair (f := fun i ↦ normal h r i * (realMat D *ᵥ w) i) hn]
      refine Eq.trans_le (sum_subset (subset_univ _) ?_) hv
      intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      by_cases hI : i ∈ I
      · rw [hz' _ hI hi.1 hi.2,mul_zero]
      simp [normal,hI]
    have h1 := calc_eq x hx (fun i hi hp hl ↦ (hz i hi hp hl).1)
    have h2 := calc_eq y hy (fun i hi hp hl ↦ (hz i hi hp hl).2)
    have h3 := he _ A.left
    have h4 := he _ A.right
    norm_num [Positive.pair,Positive.single,hn,Ne.symm hn] at h3 h4
    linarith [congrArg (normal h r p * ·) h3,congrArg (normal h r l * ·) h4]
  have e := tight_eq t ht (by rw [ht1,ht2,hb];norm_num)
  have f := tight_eq q hq (by rw [hq1,hq2,hb'];norm_num)
  rw [ht1,ht2,hb] at e
  rw [hq1,hq2,hb'] at f
  intro i hi
  by_cases hp : i = p
  · subst i;norm_num [Positive.pair,Positive.single,hn];linarith
  by_cases hl : i = l
  · subst i;norm_num [Positive.pair,Positive.single,Ne.symm hn];linarith
  exact (hz _ hi hp hl).1.trans (point_at _ _ hp hl).symm

end Projection
end GroupOptimization.TrimodularIP.Sites
