import GeneralDeltaIP.Paper1.Readings
import GeneralDeltaIP.Paper1.Modulus
import GeneralDeltaIP.DisplayTransfer.Build

/-! # Signed comparison, complementary rows and retained branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

structure Layout (n : ℕ) where
  h : ℕ
  j : ℕ
  r : ℕ
  T : Mat ℤ h n
  P : Mat ℤ j n
  W : Mat ℤ r n
  z : Value

namespace Layout

variable {n D g C R L Z B K : ℕ} {S : Source n} {A : Layout n}

def panel (S : Source n) (A : Layout n) : Gain.Panel :=
  ⟨⟨n,A.h,A.r,S.L,A.T,A.W,0,0,0,A.z⟩,S.p,A.j,S.H,S.b,A.P⟩

def input (A : Layout n) : Value :=
  .pair (.pair (.integerMatrix A.T) A.z) (.pair (.integerMatrix A.P) (.integerMatrix A.W))

structure Good (S : Source n) (A : Layout n) (K R L Z B : ℕ) : Prop where
  valid : (panel S A).Valid R L
  rank : A.r ≤ R
  entry : ∀ i j, |A.W i j| ≤ (L : ℤ)
  full : LinearIndependent ℚ (overQ A.T).row
  cap : Cap.AtMost (Cap.rowSpace A.T) K
  split : Gain.Splits A.T A.W B
  near : Binary.distance (Cap.rowSpace S.H) (Cap.rowSpace A.T) ≤ R
  signed : Terminals.Witness Z n (Cap.rowSpace A.T) A.z

def bound (L C n : ℕ) := Slice.radius (L*C) n

theorem price_bound {m : ℕ} {W : Mat ℤ m n}
    (v : S.Valid D g C) (hw : ∀ i j, |W i j| ≤ (L : ℤ))
    {y : Vec ℤ n} (hy : y ∈ Set.Icc 0 S.u) (i) : |(W *ᵥ y) i| ≤ (bound L C n : ℤ) := by
  change |∑ j, W i j * y j| ≤ _
  have pt (j : Fin n) : |W i j * y j| ≤ (L : ℤ) * ((C * (n+1) : ℕ) : ℤ) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ y j from hy.1 j)]
    exact mul_le_mul (hw _ _) ((hy.2 j).trans (v.small j)) (hy.1 j) (by simp)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ ↦ pt j).trans ?_)
  simp only [bound,Slice.radius,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [show (L : ℤ) * C * (n+1) * (n+1) = (n+1) * (L * (C * (n+1))) by ring]
  gcongr
  omega

namespace Good

variable (a : Good S A K R L Z B) (s : Vec ℤ A.j)

def f := Gain.Panel.PivotRead.recover a.valid s A.T
def t := Gain.Panel.PivotRead.recover a.valid s A.W
def keep (C : ℕ) : Prop :=
  Pivot.integral a.valid s A.T ∧ Pivot.integral a.valid s A.W ∧
    ∀ i, |a.t s i| ≤ (bound L C n : ℤ)

def request := S.slice A.T A.W (a.f s) (a.t s)

theorem radix : (a.request s).radix S.c ↔ 2 ≤ S.Q ∧ ∀ j, S.u j < (S.Q : ℤ) :=
  ⟨fun h ↦ ⟨h.1,h.2.1⟩, fun h ↦ ⟨h.1,h.2,rfl,rfl⟩⟩

theorem accepted (v : S.Valid D g C) (p : a.keep s C) :
    (a.request s).Admissible K g (L*C) R B :=
  ⟨a.rank, v.order, a.full, a.cap, ⟨fun y hy ↦ price_bound v a.entry hy.1,p.2.2⟩,
    v.nonneg, ⟨S.c,(a.radix s).mpr ⟨v.base,v.width⟩⟩,a.split⟩

theorem include_point (v : S.Valid D g C) {y : Vec ℤ n}
    (hy : S.feasible y) (e : A.P *ᵥ y = s) :
    a.keep s C ∧ (a.request s).exact y := by
  obtain ⟨ef,ht⟩ := Pivot.realized a.valid hy.2.1 e A.T fun z hz ↦ ((a.valid.same _).mp hz).1
  obtain ⟨et,hw⟩ := Pivot.realized a.valid hy.2.1 e A.W fun z hz ↦ ((a.valid.same _).mp hz).2
  exact ⟨⟨ef,et,by rw [t,← hw]; exact price_bound v a.entry hy.1⟩,⟨hy.1,ht,hy.2.2⟩,hw⟩

theorem report (v : S.Valid D g C) {M} {out : Value}
    (h : out = noResult ∧ ¬ a.keep s C ∨
      ∃ y, out = withResult (.pair (a.request s).input y) ∧ a.keep s C ∧ (a.request s).correct M y) :
    S.record A.T A.P A.W M s out := by
  rcases h with ⟨e,h⟩|⟨y,e,p,ok⟩
  · exact .inl ⟨e,fun ⟨x,hx,he⟩ ↦ h (a.include_point s v hx he).1⟩
  refine .inr ⟨_,_,y,e,?_,?_,Slice.refine_radix ((a.radix s).mpr ⟨v.base,v.width⟩),ok⟩
  · have h₀ := Pivot.orig a.valid s
    exact ⟨_,Pivot.project a.valid S.H S.b h₀.1,Pivot.project a.valid A.P s h₀.2,
      Pivot.project a.valid A.T (a.f s) ((Pivot.times a.valid s A.T).trans p.1.symm),
      Pivot.project a.valid A.W (a.t s) ((Pivot.times a.valid s A.W).trans p.2.1.symm)⟩
  intro y
  constructor
  · intro h
    have hr := Pivot.reverse a.valid p.1 p.2.1 h.1.2.1 h.2
    exact ⟨⟨h.1.1,hr.1,h.1.2.2⟩,hr.2⟩
  exact fun h ↦ (a.include_point s v h.1 h.2).2

end Good
end Layout

end GroupOptimization.GeneralDeltaIP.Paper.S1
