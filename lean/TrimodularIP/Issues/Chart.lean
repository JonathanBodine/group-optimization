import TrimodularIP.Sites.Shift
import TrimodularIP.Sites.CommonPoint
import TrimodularIP.Linkage.Incident
import TrimodularIP.Structure.Minors

/-! # Lift sets at a change of chart in §5

At the origin the first coordinate has only one lift. At another vertex
on the same zero-height face it has two distinct lifts. The site and the
minimum at the common point are preserved.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.Chart

open Circuits Sites.Projection Matrix Finset Function
open scoped Classical

def I : Finset (Fin 3) := {0}

def D : Matrix (Fin 3) (Fin 3) ℤ := 1

def F : Matrix (Fin 2) (Fin 3) ℝ := !![-2/3,-1,0; 1/3,-1,-1]

def γ : Fin 3 → ℤ := ![1,0,0]

def d : Fin 3 → ℤ := ![0,1,0]

def μ := initial (n := 3) 1

theorem real_D : realMat D = 1 := by
  ext i j
  simp [D,realMat,Matrix.one_apply]

set_option maxHeartbeats 6000000 in
theorem fullMinors : FullMinorBound (stacked D F) 1 := by
  intro f
  have cases₅ (i : Fin 3 ⊕ Fin 2) :
      i = .inl 0 ∨ i = .inl 1 ∨ i = .inl 2 ∨ i = .inr 0 ∨ i = .inr 1 := by
    rcases i with i|j
    · fin_cases i <;> simp
    · fin_cases j <;> simp
  rw [Matrix.det_fin_three]
  simp only [submatrix_apply,id_eq,stacked,real_D]
  rcases cases₅ (f 0) with h|h|h|h|h <;> rcases cases₅ (f 1) with g|g|g|g|g <;>
    rcases cases₅ (f 2) with k|k|k|k|k <;>
    norm_num [h,g,k,Matrix.one_apply,F,abs_le]

theorem massRows : MassRows D F γ := by
  refine ⟨inferInstance,fun j ↦ ⟨j,fun y ↦ by rw [real_D,one_mulVec]⟩,
    fullMinors.complete zero_le_one ?_,?_,⟨0,by norm_num [γ]⟩⟩
  · exact fun j ↦ ⟨.inl j,fun k ↦ by simp [stacked,real_D,Matrix.one_apply]⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    (first | refine ⟨0,?_⟩; norm_num [F,γ]; done | refine ⟨-1,?_⟩; norm_num [F,γ])

theorem axis (r : Fin 3 → ℤ) (i : Fin 3) (hr : r i = 1)
    (hz : ∀ j, j ≠ i → r j = 0) (hu : (univ.gcd fun j ↦ (r j).natAbs) = 1) :
    PositionRay D r := by
  unfold PositionRay
  rw [D,one_mulVec]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro h
    simpa [hr] using congrFun h i
  · refine ⟨realVec r,?_⟩
    change realMat (1 : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ realVec r = realVec r
    rw [← D,real_D,one_mulVec]
  · intro y _ hy hs
    apply Set.Subset.antisymm hs
    intro j hj he
    apply hy
    funext k
    by_cases hk : k = j
    · exact hk.symm ▸ he
    have e : j = i := by by_contra h; exact hj (by simp [hz _ h])
    by_contra ht
    exact hs (show k ∈ support y from ht) (by simp [hz _ (show k ≠ i by rwa [← e])])
  · exact hu
  intro j
  by_cases h : j = i
  · simp [h,hr]
  simp [hz j h]

theorem ray : PositionRay D d :=
  axis d 1 rfl (by decide) (by decide)

theorem h1 : LocalData D F γ I := by
  refine ⟨massRows,?_,?_⟩
  · intro i hi
    have ei : i = 0 := by simpa [I] using hi
    exact ⟨γ,axis γ 0 rfl (by decide) (by decide),by simp [D,ei,γ],
      fun j hj ne ↦ (ne (by simpa [I,ei] using hj)).elim⟩
  intro r
  simp [I,D,γ,dotProduct,Fin.sum_univ_three]

theorem h2 : Excludes D F γ := by
  intro r h hr
  have hb := h.1 0
  rw [real_D,one_mulVec] at hb
  simp only [realVec_apply] at hb
  have hb' : 0 ≤ r 0 ∧ r 0 ≤ 1 := by exact_mod_cast hb
  simp [TargetResidue,γ,dotProduct,Fin.sum_univ_three] at hr
  omega

theorem h3 : Global h1 μ := by
  have c : CommonPoint D F μ := by
    apply initial_common massRows
    · simp [D]
    intro j
    fin_cases j <;> norm_num [mulVec,dotProduct,Fin.sum_univ_three,F,abs_le]
  refine ⟨h2,c.interior,by simpa only [Grid,Int.cast_ofNat] using c.grid,?_⟩
  intro v q hq
  have ne : ∃ i, q i ≠ 0 := by
    by_contra! hz
    obtain ⟨k,hk⟩ := hq.target ![2,0,0] (by norm_num [TargetResidue,γ,dotProduct,Fin.sum_univ_three])
    rw [slack_sum] at hk
    simp [hz] at hk
    have he : (0:ℤ) = 2 + 3*k := by exact_mod_cast hk
    omega
  obtain ⟨i,hi⟩ := ne
  have qi : 0 ≤ q i := hq.nonneg i
  have ge : 1 ≤ realVec q i := by
    rw [realVec_apply]
    exact_mod_cast (show 1 ≤ q i by omega)
  have hn (j) : 0 ≤ realVec q j * slack D F (atom j) μ :=
    mul_nonneg (by simpa using (show 0 ≤ q j from hq.nonneg j))
      (le_trans (by norm_num) (c.interior j))
  rw [slack_sum]
  apply le_trans _ (single_le_sum (f := fun j ↦ realVec q j * slack D F (atom j) μ)
    (fun j _ ↦ hn j) (mem_univ i))
  rw [wt_eval,real_D,one_mulVec]
  have hw : ∑ j ∈ I, μ j = 1/78 := by norm_num [I,μ,initial]
  rw [hw]
  exact (c.interior i).trans (le_mul_of_one_le_left
    (le_trans (by norm_num) (c.interior i)) ge)

open Linkage

def site : I := ⟨0, by simp [I]⟩

theorem old_lifts : Lifts D I 0 = {realVec γ} := by
  ext x
  constructor
  · intro hx
    have p := pivot_lift h1 (by simp [I]) hx
    have hx₀ := p.1
    rw [position_apply,real_D,one_mulVec] at hx₀
    apply Set.mem_singleton_iff.mpr
    apply sub_eq_zero.mp
    apply p.2
    · intro i hi
      rw [position_apply,real_D,one_mulVec] at hi ⊢
      fin_cases i <;> simp [γ,hi] at hi ⊢
      exact one_ne_zero (hx₀.symm.trans hi)
    rw [position_apply,real_D,one_mulVec]
    simp [γ,hx₀]
  rintro (rfl : x = realVec γ)
  exact ⟨γ,⟨axis γ 0 rfl (by decide) (by decide),by simp [footprint,I,D,γ]⟩,rfl⟩

theorem hit (j : Fin 2) : centered F j (realVec d) = 1 := by
  change -(F *ᵥ realVec d) j = 1
  fin_cases j <;> norm_num [F,d,mulVec,dotProduct,Fin.sum_univ_three]

def dir (z : ℝ) : Fin 3 → ℝ := ![1,-2/3,z]

theorem segment {z : ℝ} (hz : z = 0 ∨ z = 1) :
    InQ3 D F (thirdStep d + (1/3:ℝ) • dir z) := by
  constructor
  · intro i
    rw [real_D,one_mulVec]
    rcases hz with rfl|rfl <;> fin_cases i <;> norm_num [thirdStep,d,dir]
  intro j
  rcases hz with rfl|rfl <;> fin_cases j <;>
    norm_num [thirdStep,d,dir,F,mulVec,dotProduct,Fin.sum_univ_three]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι (Fin 3) ℤ}
  {B : Matrix κ (Fin 3) ℝ} {δ : Fin 3 → ℤ} {J : Finset ι}

theorem shifted (s : SitesMap D F A B (thirdStep d) I J)
    (h : LocalData A B δ J) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    s.L.symm (dir z) ∈ Lifts A J (s.e site).val := by
  let x := s.L.symm (dir z)
  have ex : s.L x = dir z := s.L.apply_symm_apply _
  have hq : InQ3 A B ((1/3:ℝ) • x) := (s.box _).mpr (by
    rw [Change.point,map_smul,ex]
    exact segment hz)
  have hi (y) : position A (s.e site).val y = (s.L y) 0 := by
    rw [position_apply,s.coordinate,real_D,one_mulVec]
    rfl
  have he : position A (s.e site).val x = 1 := by rw [hi,ex];rfl
  apply Pivot.lift h (s.e site).property
  · refine ⟨he,?_⟩
    intro y hy h₀
    rw [hi] at h₀
    obtain ⟨a,ha⟩ := (s.shift_centered 0).1 (hit _)
    obtain ⟨b,hb⟩ := (s.shift_centered 1).1 (hit _)
    obtain ⟨c,hc⟩ := (s.shift_position 2).1 (by simp [position_apply,real_D,d])
    have h₁ := hy a (by
      rw [ha,ex]
      change - -(F *ᵥ dir z) 0 = 0
      norm_num [F,dir,mulVec,dotProduct,Fin.sum_univ_three])
    rw [ha] at h₁
    change - -(F *ᵥ s.L y) 0 = 0 at h₁
    norm_num [F,mulVec,dotProduct,Fin.sum_univ_three,h₀] at h₁
    have h₂ : s.L y 2 = 0 := by
      rcases hz with rfl|rfl
      · have h₂ := hy c (by rw [hc,ex,position_apply,real_D,one_mulVec];rfl)
        rwa [hc,position_apply,real_D,one_mulVec] at h₂
      have h₂ := hy b (by
        rw [hb,ex]
        change - -(F *ᵥ dir 1) 1 = 0
        norm_num [F,dir,mulVec,dotProduct,Fin.sum_univ_three])
      rw [hb] at h₂
      change - -(F *ᵥ s.L y) 1 = 0 at h₂
      norm_num [F,mulVec,dotProduct,Fin.sum_univ_three,h₀,h₁] at h₂
      exact h₂
    apply s.L.injective
    rw [map_zero]
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂]
  constructor
  · intro i
    have hn := (hq.1 i).1
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hn
    change 0 ≤ (realMat A *ᵥ x) i
    linarith
  intro j hj
  obtain ⟨i,hi'⟩ := s.e.surjective (⟨j,hj⟩ : J)
  have eq : i = site := Subtype.ext (by simpa [I,site] using i.property)
  have ej : j = (s.e site).val := by rw [← eq,hi']
  rw [ej]
  simpa [bit,position_apply,x] using he

/-- Both charts realize the same global minimum on the same site.
The lift set was a singleton and now contains two different vectors. -/
theorem counterexample :
    Global h1 μ ∧ Lifts D I 0 = {realVec γ} ∧
    Positive.Vertex D F (thirdStep d) ∧ wt D I (thirdStep d) = 0 ∧
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : Fintype κ')
      (D' : Matrix ι' (Fin 3) ℤ) (F' : Matrix κ' (Fin 3) ℝ)
      (γ' : Fin 3 → ℤ) (I' : Finset ι') (s : SitesMap D F D' F' (thirdStep d) I I')
      (h' : LocalData D' F' γ' I') (x : Fin 3 → ℝ),
      s.point x = μ ∧ Global h' x ∧ wt D' I' x = wt D I μ ∧
      ¬ (Lifts D' I' (s.e site).val).Subsingleton := by
  have hd : realVec d ∈ kernel D I := mem_kernel.mpr (by simp [I,real_D,d])
  obtain ⟨hv,hw,ι',κ',fi,fk,D',F',γ',I',s,h',_,hh⟩ := shift h1 h2 ray hd (hit 0)
  obtain ⟨x,hx,hg,he⟩ := hh μ h3
  refine ⟨h3,old_lifts,hv,hw,ι',κ',fi,fk,D',F',γ',I',s,h',x,hx,hg,he,?_⟩
  intro hs
  have eq := s.L.symm.injective (hs (shifted s h' (.inl rfl)) (shifted s h' (.inr rfl)))
  exact zero_ne_one (congrFun eq 2 : (0 : ℝ) = 1)

end GroupOptimization.TrimodularIP.Issues.Chart
