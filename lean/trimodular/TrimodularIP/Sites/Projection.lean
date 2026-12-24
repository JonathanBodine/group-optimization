import TrimodularIP.Sites.Coefficient

/-! # Lemma 5.7, site projection, hits and unit covers -/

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

def lift (h : LocalData D F γ I) (i : I) := (h.lifts i i.property).choose

theorem unit_eval (h : LocalData D F γ I) (i : I) :
    PositionRay D (lift h i) ∧ ∀ j ∈ I,
      (realMat D *ᵥ realVec (lift h i)) j = if j = i.val then 1 else 0 := by
  obtain ⟨hr,he,ho⟩ := (h.lifts i i.property).choose_spec
  refine ⟨hr,fun j hj ↦ ?_⟩
  rw [← realVec_mulVec]
  by_cases hn : j = i.val
  · subst j;simpa [lift] using he
  simp [lift,hn,ho _ hj hn]

variable [Fintype κ] {q : Index ι κ → ℤ}

def coeff (h : LocalData D F γ I) (q : Index ι κ → ℤ) (i : I) :=
  reading D F q (realVec (lift h i))

theorem projection (h : LocalData D F γ I) (x : ι → ℝ) :
    Feasible D F I x ↔ ∀ q, Cancellation D F I q → coeff h q ⬝ᵥ (fun i : I ↦ x i) ≤ beta q := by
  let y := ∑ i : I, x i.val • realVec (lift h i)
  have hy (i) (hi : i ∈ I) : (realMat D *ᵥ y) i = x i := by
    unfold y
    rw [mulVec_sum,Finset.sum_apply,sum_eq_single (⟨i,hi⟩ : I)]
    · rw [mulVec_smul,Pi.smul_apply,(unit_eval h _).2 i hi]
      simp
    · intro j _ hn
      have hn' : i ≠ j.val := fun e ↦ hn (Subtype.ext e.symm)
      simp [mulVec_smul,(unit_eval h j).2 i hi,hn']
    simp
  have he : Feasible D F I x ↔ Feasible D F I (realMat D *ᵥ y) :=
    ⟨fun ⟨z,hz,hs⟩ ↦ ⟨z,hz,fun i hi ↦ (hs i hi).trans (hy i hi).symm⟩,
     fun ⟨z,hz,hs⟩ ↦ ⟨z,hz,fun i hi ↦ (hs i hi).trans (hy i hi)⟩⟩
  rw [he,projection_iff h]
  have hr (q) : reading D F q y = coeff h q ⬝ᵥ (fun i : I ↦ x i) := by
    unfold reading y
    rw [mulVec_sum,dotProduct_sum]
    exact sum_congr rfl fun i _ ↦ by rw [mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm];rfl
  simp only [hr]

theorem integral_gap (h : LocalData D F γ I) (q : Index ι κ → ℤ)
    {r : Fin n → ℤ} (hr : TargetResidue γ r) :
    ∃ z : ℤ, beta q - reading D F q (realVec r) = (z : ℝ) := by
  choose t ht using integral_slack h hr
  refine ⟨q ⬝ᵥ t,?_⟩
  rw [beta,reading,← dotProduct_sub,← realVec_dot]
  exact congrArg _ (show rhs - rows D F *ᵥ realVec r = realVec t from funext ht)

theorem thirds (h : LocalData D F γ I) (hq : Cancellation D F I q) (i : I) :
    ∃ a b : ℤ, 3 * coeff h q i = (a : ℝ) ∧ 3 * beta q = (b : ℝ) ∧
      (3:ℤ) ∣ b - 2*a ∧ -3 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ (b = 0 → a ≤ 0) := by
  let r := lift h i
  obtain ⟨hr,he,ho⟩ := (h.lifts i i.property).choose_spec
  have h1 : ∑ j ∈ I, (D *ᵥ r) j = 1 := by
    rw [sum_eq_single_of_mem i.val i.property]
    · exact he
    exact ho
  have hc := h.character r
  rw [h1] at hc
  have h2 : TargetResidue γ (r+r) := by unfold TargetResidue;rw [dotProduct_add];omega
  have h3 : TargetResidue γ (-r) := by unfold TargetResidue;rw [dotProduct_neg];omega
  obtain ⟨t,ht⟩ := integral_gap h q h2
  obtain ⟨u,hu⟩ := integral_gap h q h3
  rw [realVecAdd,reading,mulVec_add,dotProduct_add] at ht
  rw [show realVec (-r) = -realVec r by ext;simp,reading,mulVec_neg,dotProduct_neg] at hu
  change beta q - (coeff h q i + coeff h q i) = _ at ht
  change beta q - -coeff h q i = _ at hu
  have ha : 3 * coeff h q i = ((u-t:ℤ):ℝ) := by push_cast;linarith
  have hb : 3 * beta q = ((2*u+t:ℤ):ℝ) := by push_cast;linarith
  have hn : 0 ≤ beta q := sum_nonneg fun j _ ↦
    mul_nonneg (show 0 ≤ realVec q j by simpa using (show 0 ≤ q j from hq.2 j)) (rhs_nonneg _)
  have hl : |coeff h q i| ≤ 1 := coefficient h hq i.property (unit_eval h i).2
  refine ⟨_,_,ha,hb,by omega,?_,?_,?_,?_⟩
  · exact_mod_cast (show (-3:ℝ) ≤ ((u-t:ℤ):ℝ) by linarith [(abs_le.mp hl).1])
  · exact_mod_cast (show ((u-t:ℤ):ℝ) ≤ (3:ℝ) by linarith [(abs_le.mp hl).2])
  · exact_mod_cast (show (0:ℝ) ≤ ((2*u+t:ℤ):ℝ) by linarith)
  intro hz
  rw [hz,Int.cast_zero] at hb
  have hp : 0 ≤ realMat D *ᵥ realVec r := by
    rw [← realVec_mulVec]
    exact fun j ↦ by simpa using (show 0 ≤ (D *ᵥ r) j from hr.2 j)
  have hl' : coeff h q i ≤ 0 := zero_beta hq (by linarith) _ hp
  exact_mod_cast (show ((u-t:ℤ):ℝ) ≤ 0 by linarith)

theorem pair (h : LocalData D F γ I) (hex : Excludes D F γ)
    (i j : I) (hne : i ≠ j) :
    ∃ q, Cancellation D F I q ∧
      ((beta q = 1/3 ∧ coeff h q i = 2/3 ∧ coeff h q j = 2/3) ∨
       (beta q = 1 ∧ coeff h q i = 1 ∧ coeff h q j = 1)) := by
  have hne' : i.val ≠ j.val := fun e ↦ hne (Subtype.ext e)
  have hs : ({i.val,j.val} : Finset ι) ⊆ I := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact i.property
    exact j.property
  have hv := indicator_excluded h hex hs (by simp [hne'])
  rw [projection h] at hv
  push Not at hv
  obtain ⟨q,hq,hlt⟩ := hv
  refine ⟨q,hq,?_⟩
  have he : (fun k : I ↦ bit {i.val,j.val} k.val) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases hi : k = i
    · subst k;simp [bit,hne]
    by_cases hj : k = j
    · subst k;simp [bit,hi]
    simp [bit,hi,hj]
  rw [he,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one] at hlt
  obtain ⟨a,b,ha,hb,hab,_,ha',hb',hz⟩ := thirds h hq i
  obtain ⟨c,d,hc,hd,hcd,_,hc',_,hz'⟩ := thirds h hq j
  have e : d = b := Int.cast_injective (α := ℝ) (hd.symm.trans hb)
  subst d
  have lt : b < a+c := by
    have : (b:ℝ) < (a:ℝ) + (c:ℝ) := by linarith
    exact_mod_cast this
  have : (b = 1 ∧ a = 2 ∧ c = 2) ∨ (b = 3 ∧ a = 3 ∧ c = 3) := by omega
  rcases this with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left;norm_num at ha hb hc;exact ⟨by linarith,by linarith,by linarith⟩
  right;norm_num at ha hb hc;exact ⟨by linarith,by linarith,by linarith⟩

/-- A nonzero cancellation with inclusion-minimal support among the
nonnegative ones has a single positive multiplier on that support. -/
theorem normalize (h : LocalData D F γ I) (x : Index ι κ → ℝ)
    (hx : x ∈ orth (freeSpace D F I)) (hn : 0 ≤ x) (hne : x ≠ 0)
    (hmin : ∀ y ∈ orth (freeSpace D F I), 0 ≤ y → y ≠ 0 →
      support y ⊆ support x → support y = support x) :
    ∃ q, Cancellation D F I q ∧ (∀ j, q j = 0 ∨ q j = 1) ∧
      ∃ t : ℝ, 0 < t ∧ x = t • realVec q := by
  obtain ⟨t,i,ht,hc,hf,_,hi,hr,hg⟩ := peel (free_unit h).stable.orth hx hne
  have pos {z} (hz : Conforms z x) : 0 ≤ z := by
    intro j
    rcases (show 0 ≤ x j from hn j).eq_or_lt with e | e
    · exact ((hz j).1 e.symm).ge
    exact nonneg_of_mul_nonneg_left (hz j).2 e
  have hq : Cancellation D F I t.dir := ⟨hc,fun j ↦ by
    simpa using (show 0 ≤ realVec t.dir j from pos hf j)⟩
  have he : x - t.value = 0 := by
    by_contra he
    have hs := hmin _ (mem_slice.mp hr).1 (pos hg) he hg.subset
    apply (show i ∈ support (x - t.value) from hs.symm ▸ (show i ∈ support x from hi))
    exact (mem_slice.mp hr).2
  exact ⟨t.dir,hq,binary h hq,t.weight,ht,sub_eq_zero.mp he⟩

theorem common_fraction (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (i j : I) : ∃ t : ℤ, coeff h q i - coeff h q j = (t : ℝ) := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := thirds h hq i
  obtain ⟨c,d,hc,hd,hcd,_⟩ := thirds h hq j
  have e : d = b := Int.cast_injective (α := ℝ) (hd.symm.trans hb)
  subst d
  obtain ⟨t,ht⟩ : (3:ℤ) ∣ a - c := by omega
  have he : (a:ℝ) - c = 3 * (t:ℝ) := by exact_mod_cast ht
  exact ⟨t,by linarith⟩

end Projection
end GroupOptimization.TrimodularIP.Sites
