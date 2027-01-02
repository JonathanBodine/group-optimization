import TrimodularIP.Linkage.DeletionBasis

/-! # Shared hits and the dimension of the kernel at a sum of lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

inductive Reading (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) : Form n → Prop
  | pos (i : ι) : Reading D F (position D i)
  | hit (j : κ) : Reading D F (centered F j)

omit [Fintype ι] in
theorem Reading.bound (hr : Reading D F P) (hb : Bounded D F x) : |P x| ≤ 1 := by
  cases hr with
  | pos i => exact hb.pos i
  | hit j => exact hb.hit j

theorem Reading.integral (hr : Reading D F P) (h : LocalData D F γ I)
    (hd : d ∈ kernel D I) (hp : Pivot D d i) : ∃ z : ℤ, P d = (z:ℝ) := by
  obtain ⟨r,rfl⟩ := hp.integral h.rows
  cases hr with
  | pos i =>
    refine ⟨(D *ᵥ r) i,?_⟩
    rw [position_apply,← realVec_mulVec,realVec_apply]
  | hit j =>
    obtain ⟨z,hz⟩ := loose_integral h r hd j
    refine ⟨-z,?_⟩
    change -(F *ᵥ realVec r) j = _
    rw [hz,Int.cast_neg]

theorem Reading.forced (hr : Reading D F P) (h : LocalData D F γ I)
    (hd : d ∈ kernel D I) (hp : Pivot D d i)
    (hu : 1 < P x) (hb : Bounded D F (d - x)) : P d = 1 := by
  obtain ⟨k,hk⟩ := hr.integral h hd hp
  have ha := abs_le.mp (hr.bound hb)
  rw [map_sub] at ha
  have hle := abs_le.mp (hr.bound (hp.bound h.rows))
  have hpos : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by linarith)
  have h1 : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith)
  rw [hk,show k = 1 by omega,Int.cast_one]

theorem DeletionBasis.small (h : DeletionBasis D c p u s B w)
    (hm : MassRows D F γ) (hr : Reading D F P) (hs : P (u s) < 1)
    (hw : ∀ j, P (w j) = 1) : Subsingleton B := by
  have hu := abs_le.mp (hr.bound (h.residual.bound hm))
  simp only [map_sub,map_sum,hw,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  have hc : Fintype.card B < 2 := by
    exact_mod_cast (show (Fintype.card B : ℝ) < 2 by linarith)
  exact Fintype.card_le_one_iff_subsingleton.mp (by omega)

def Touches (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) (d : Fin n → ℝ) (t : τ) :=
  ∃ i, Exclusive D u t i ∧ position D i d = 1

omit [Fintype ι] in
theorem Touches.drop (h : Touches D u d t) (ht : t ≠ s) :
    Touches D (dropSite s u) d ⟨t,ht⟩ := by
  obtain ⟨i,he,hi⟩ := h
  exact ⟨i,he.drop ht,hi⟩

variable [Fintype τ] {l : τ}

theorem Edge.pair (h : Edge D p u d) (hm : LocalData D F γ I)
    (hd : d ∈ Projection.kernel D I) (hr : Reading D F P)
    (hs : Touches D u d s) (ht : Touches D u d t)
    (hne : s ≠ t) (hp : 1 < P (u s) + P (u t)) : P d = 1 := by
  have he : ∀ j ∈ ({s,t} : Finset τ), Touches D u d j := by
    intro j hj
    simp at hj
    rcases hj with rfl|rfl <;> assumption
  obtain ⟨i,_,hi⟩ := hs
  refine hr.forced hm hd (h.pivot hi) ?_ (h.bordered hm.rows (by simp) he (Subset.refl _))
  simpa [hne] using hp

theorem Edge.no_three (h : Edge D p u d) (hm : MassRows D F γ)
    (hs : Touches D u d s) (ht : Touches D u d t) (hl : Touches D u d l)
    (hst : s ≠ t) (hsl : s ≠ l) (htl : t ≠ l)
    (h₁ : position D i (u s) = 1) (h₂ : position D i (u t) = 1)
    (h₃ : position D i (u l) = 1) : False := by
  have he : ∀ j ∈ ({s,t,l} : Finset τ), Touches D u d j := by
    intro j hj
    simp at hj
    rcases hj with rfl|rfl|rfl <;> assumption
  have hb := abs_le.mp ((h.bordered hm (by simp) he (Subset.refl _)).pos i)
  obtain ⟨a,_,ha⟩ := hs
  have hd := abs_le.mp (((h.pivot ha).bound hm).pos i)
  simp [hst,hsl,htl,h₁,h₂,h₃] at hb
  linarith

end GroupOptimization.TrimodularIP.Linkage
