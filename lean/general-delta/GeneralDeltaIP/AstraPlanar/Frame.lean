import GeneralDeltaIP.AstraPlanar.Fans

/-! # The enclosing triangle with a bent third side -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}

variable {R : ℝ}

def leg (x r : ℝ) : Set Point := {z | z.1 = x ∧ 0 < z.2 ∧ z.2 < r}
def row (x y r : ℝ) : Set Point := {z | x < z.1 ∧ z.1 < y ∧ z.2 = r}

theorem leg_track (x) (h : 0 < R) : Track (x,0) (x,R) (leg x R) := by
  have e : leg x R = span (x,0) (x,R) := by
    ext z
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨z.2/R,⟨div_pos b h,(div_lt_one h).mpr c⟩,?_⟩
      simp [blend,between,div_mul_cancel₀ _ h.ne',← a]
    · rintro ⟨t,⟨b,c⟩,rfl⟩
      simp [blend,between,leg,mul_pos b h,mul_lt_of_lt_one_left h c]
  rw [e]
  exact span_track (by simp [h.ne])

theorem row_track {x y : ℝ} (r) (h : x < y) : Track (x,r) (y,r) (row x y r) := by
  have e : row x y r = span (x,r) (y,r) := by
    ext z
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨(z.1-x)/(y-x),⟨div_pos (sub_pos.mpr a) (sub_pos.mpr h),
        (div_lt_one (sub_pos.mpr h)).mpr (by linarith)⟩,?_⟩
      simp [blend,between,div_mul_cancel₀ _ (sub_pos.mpr h).ne',← c]
    · rintro ⟨t,⟨b,c⟩,rfl⟩
      simp [row,blend,between,mul_pos b (sub_pos.mpr h)]
      nlinarith [mul_pos (sub_pos.mpr c) (sub_pos.mpr h)]
  rw [e]
  exact span_track (by simp [h.ne])

def arch (R : ℝ) := leg R R ∪ {(R,R)} ∪ row (-R) R R ∪ {(-R,R)} ∪ leg (-R) R

def frame (R : ℝ) : Fin 3 → Set Point := ![row (-R) 0 0,row 0 R 0,arch R]

theorem arch_track (h : 0 < R) : Track (R,0) (-R,0) (arch R) := by
  have ne : R ≠ -R := by linarith
  have t := (leg_track R h).glue (row_track R (show -R < R by linarith)).symm
    (by simp [ne]) (by simp [row]) (by simp [leg,ne.symm]) (by
      rw [Set.disjoint_left]
      rintro z ⟨_,_,c⟩ ⟨_,_,d⟩
      exact c.ne d)
  refine t.glue (leg_track (-R) h).symm (by simp [ne]) (by simp [leg]) ?_ ?_
  · simp [leg,row,ne.symm]
  · rw [Set.disjoint_left]
    rintro z (h|h) ⟨x,_,y⟩
    · rcases h with ⟨a,_⟩|h
      · exact ne (a.symm.trans x)
      · rw [mem_singleton_iff] at h
        subst z
        exact ne x
    · exact y.ne h.2.2

theorem frame_track (h : 0 < R) (i : Fin 3) :
    Track (stair R i,0) (stair R (i+1),0) (frame R i) := by
  fin_cases i
  · exact row_track _ (neg_neg_of_pos h)
  · exact row_track _ h
  · exact arch_track h

theorem arch_shape (h : 0 < R) (a : z ∈ arch R) :
    0 < z.2 ∧ (z.1 = -R ∨ z.1 = R ∨ z.2 = R) := by
  simp only [arch,leg,row,mem_ofPred,mem_union,mem_singleton_iff,Prod.ext_iff] at a
  rcases a with (((⟨x,y,_⟩|⟨_,y⟩)|⟨_,_,y⟩)|⟨_,y⟩)|⟨x,y,_⟩ <;>
    first | exact ⟨y,by tauto⟩ | exact ⟨y.symm ▸ h,Or.inr (Or.inr y)⟩

theorem frame_shape (h : 0 < R) {i} (a : z ∈ frame R i) :
    z.2 = 0 ∨ 0 < z.2 ∧ (z.1 = -R ∨ z.1 = R ∨ z.2 = R) := by
  fin_cases i
  · exact Or.inl (show z ∈ row (-R) 0 0 from a).2.2
  · exact Or.inl (show z ∈ row 0 R 0 from a).2.2
  · exact Or.inr (arch_shape h a)

theorem frame_unique (h : 0 < R) {i j} (a : z ∈ frame R i) (b : z ∈ frame R j) : i = j := by
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp [frame,row] at a b
    first | have := (arch_shape h a).1; linarith [b.2.2]
          | have := (arch_shape h b).1; linarith [a.2.2]
          | linarith [a.1,a.2.1,b.1,b.2.1]

theorem frame_port (h : 0 < R) (i j) : (stair R i,0) ∉ frame R j := by
  intro a
  fin_cases j
  · fin_cases i <;> simp [frame,row,stair] at a
    linarith
  · fin_cases i <;> simp [frame,row,stair] at a
    linarith
  · exact lt_irrefl _ (arch_shape h a).1

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
