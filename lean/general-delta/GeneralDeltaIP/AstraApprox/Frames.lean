import GeneralDeltaIP.AstraApprox.Residual

/-! # The terminal condition gives unit circuit pieces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortSign PortMinor Binary Function Module
open Paper.S4

variable {E : Type} [Fintype E] {K R : Submodule ℚ (E → ℚ)}
  {v x y z d : E → ℚ} {f g : Form E} {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ}


open private mem_append from GeneralDeltaIP.PortTriangle.Results
open private slack mem_slack from GeneralDeltaIP.PortTU.Results
open private cap_pair linked_of_chart from GeneralDeltaIP.Paper4.Ports
open private uniform_of_cap from GeneralDeltaIP.PortTU.Results

def extra (T : Matrix (Fin m) E ℤ) (a b : E → ℤ) (i : Fin 3) :=
  (layout T a b).submatrix id (Sum.map id (fun _ : Unit ↦ i))

theorem mem_extra (i : Fin 3) (t : ℚ) :
    Plus x t ∈ dual (Cap.rowSpace (extra T a b i)) ↔
      x ∈ dual (Cap.rowSpace T) ∧
      observe a x + (portColumns m 0 i : ℚ)*t = 0 ∧
      observe b x + (portColumns m 1 i : ℚ)*t = 0 := by
  simp only [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have split (j : Fin (m+2)) : (rat (extra T a b i) *ᵥ Plus x t) j =
      (rat (twin T a b) *ᵥ x) j + (portColumns m j i : ℚ) * t := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,extra,layout,Plus,rat]
  have rest (j : Fin m) : (rat (extra T a b i) *ᵥ Plus x t) j.succ.succ =
      (rat T *ᵥ x) j := by
    rw [split,show portColumns m j.succ.succ i = 0 from rfl,Int.cast_zero,zero_mul,add_zero]
    rfl
  constructor
  · intro e
    exact ⟨funext fun j ↦ (rest j).symm.trans (congrFun e _),
      (split 0).symm.trans (congrFun e _),(split 1).symm.trans (congrFun e _)⟩
  rintro ⟨h,k,l⟩
  funext j
  cases j using Fin.cases with
  | zero => exact (split 0).trans k
  | succ j =>
    cases j using Fin.cases with
    | zero => exact (split 1).trans l
    | succ j => exact (rest j).trans (congrFun h j)

theorem pair_frames (tu : (layout T a b).IsTotallyUnimodular) :
    Frames (dual (Cap.rowSpace T)) (dual (Cap.rowSpace (twin T a b))) := by
  intro x hx n j hj
  rw [readPair] at n
  simp only [PortSign.silent,Submodule.mem_inf,LinearMap.mem_ker,hx.1,true_and] at n
  obtain ⟨p,q,r⟩ := readTriangle T a b tu
  have u := p _ hx j hj
  have w := q _ hx j hj
  have v := r _ hx j hj
  rw [LinearMap.sub_apply] at v
  suffices ∃ i : Fin 3, ∃ t : ℚ, |t| = |x j| ∧
      observe a x + (portColumns m 0 i : ℚ)*t = 0 ∧
      observe b x + (portColumns m 1 i : ℚ)*t = 0 by
    obtain ⟨i,t,e,f,g⟩ := this
    refine ⟨t,e,_,uniformTU (extra T a b i) (tu.submatrix _ _),
      (mem_extra i t).mpr ⟨hx.1,f,g⟩,fun y ↦ ?_⟩
    rw [readPair]
    simp [mem_extra,PortSign.silent]
  by_cases z : observe a x = 0
  · have r := w.resolve_left (fun e ↦ n ⟨z,e⟩)
    refine ⟨1,-observe b x,by rwa [abs_neg],?_⟩
    rw [show portColumns m 0 1 = 0 from rfl,show portColumns m 1 1 = 1 from rfl]
    simp [z]
  by_cases t : observe b x = 0
  · refine ⟨0,-observe a x,by rw [abs_neg,u.resolve_left z],?_⟩
    rw [show portColumns m 0 0 = 1 from rfl,show portColumns m 1 0 = 0 from rfl]
    simp [t]
  have e := u.resolve_left z
  have g := w.resolve_left t
  have eq : observe a x = observe b x := by
    have := abs_pos.mpr hj
    grind [abs_eq_max_neg]
  refine ⟨2,-observe b x,by rwa [abs_neg],?_⟩
  rw [show portColumns m 0 2 = 1 from rfl,show portColumns m 1 2 = 1 from rfl]
  simp [eq]

theorem frames {t : ℕ} {u w : Fin t → ℚ} (g : Given T a b u w) :
    Frames (dual (Cap.rowSpace T)) (dual (Cap.rowSpace (twin T a b))) := by
  cases g with
  | none tu full =>
    intro x hx no
    exact (no (by simp [twin,mem_append,hx.1,observe,dotProduct])).elim
  | edge a _ tu full =>
    intro x hx no j hj
    have h : observe a x ≠ 0 := fun e ↦ no (by
      simp only [twin,mem_append,hx.1,e]
      simp [observe,dotProduct])
    refine ⟨-observe a x,(abs_neg _).trans ((channelTU T a tu _ hx j hj).resolve_left h),
      _,uniformTU (slack T a) (tu.fromCols_one.submatrix _ _),
      (mem_slack ..).mpr ⟨hx.1,rfl⟩,fun y ↦ ?_⟩
    rw [mem_slack]
    change (y ∈ _ ∧ 0 = -observe a y) ↔ _
    simp only [twin,mem_append,eq_neg_iff_add_eq_zero,zero_add]
    simp [observe,dotProduct]
  | pair a b _ _ tu _ => exact pair_frames tu

theorem diagonal_dual (h : ∀ x ∈ K, d * x ∈ R) :
    ∀ y ∈ dual R, d * y ∈ dual K := by
  intro y hy x hx
  change x ⬝ᵥ (d * y) = 0
  rw [show x ⬝ᵥ (d*y) = (d*x) ⬝ᵥ y by
    unfold dotProduct
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_assoc,mul_left_comm]]
  exact hy _ (h _ hx)

theorem diagonalInvariant : DiagonalInvariant := by
  intro E _ m T a b g con d h
  have lk := linked_of_chart con
  have tri : triangle (dual (Cap.rowSpace T)) (observe a) (observe b) := by
    rw [Cap.dual_rowSpace]
    exact (integral g lk).tri
  have unit {r : ℕ} {M : Matrix (Fin r) E ℤ} (p : Cap.rho (Cap.rowSpace M) = 1) :
      uniform (dual (Cap.rowSpace M)) :=
    uniform_of_cap (Cap.atMost_dual_iff.mpr (Cap.rho_le_iff.mp p.le))
  have pc : ∀ v, atom (dual (Cap.rowSpace (twin T a b))) v →
      Pieces (dual (Cap.rowSpace T)) v :=
    fun _ ↦ make_pieces (unit (cap_pair g).1) (unit (cap_pair g).2) (frames g)
  have u := diagonal_dual h
  rw [readPair] at u pc
  have hh := diagonal_dual (diagonal_kernel lk tri pc u)
  rw [← readPair,dual_dual] at hh
  exact hh

theorem substituted : Substituted := by
  refine ⟨substitution,?_⟩
  intro I Y _ _ _ E _ p t P C charts z hz i hi
  have good (i) : (P i).Good := ⟨(charts i).1,linked_of_chart (charts i).2⟩
  exact localExport P C good z hz (.inl i) hi

end GroupOptimization.GeneralDeltaIP.Astra.Approx
