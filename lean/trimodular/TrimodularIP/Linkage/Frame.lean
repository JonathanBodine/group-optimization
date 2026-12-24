import TrimodularIP.Linkage.Column

/-! # Bordered minors from one-dimensional kernel intersections

The exclusive rows can replace the site rows directly. After this pivot,
each bordered evaluation is a single column evaluation. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable [Fintype τ] {p : τ → ι} {u : τ → Fin n → ℝ} {B C : Finset τ}

def UnitRead (D : Matrix ι (Fin n) ℤ) (p : τ → ι) (u : τ → Fin n → ℝ) :=
  ∀ j k, position D (p j) (u k) = if j = k then 1 else 0

def Exclusive (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) (t : τ) (e : ι) :=
  ∀ k, position D e (u k) = if t = k then 1 else 0

def CommonZero (D : Matrix ι (Fin n) ℤ) (u : τ → Fin n → ℝ) (a : ι) :=
  ∀ k, position D a (u k) = 0

structure Edge (D : Matrix ι (Fin n) ℤ) (p : τ → ι) (u : τ → Fin n → ℝ)
    (d : Fin n → ℝ) : Prop where
  unit : UnitRead D p u
  kernel : ∀ k, position D (p k) d = 0
  line : ∀ y, (∀ k, position D (p k) y = 0) →
    (∀ i, CommonZero D u i → position D i d = 0 → position D i y = 0) →
    ∃ t : ℝ, y = t • d

omit [Fintype ι] [Fintype τ] in
theorem Exclusive.read {t : τ} (he : Exclusive D u t i) :
    position D i (∑ j ∈ B, u j) = if t ∈ B then 1 else 0 := by
  simp [map_sum,he _]

omit [Fintype ι] in
theorem Exclusive.weighted {t : τ} (he : Exclusive D u t i) (f : τ → ℝ) :
    position D i (∑ j, f j • u j) = f t := by
  simp [map_sum,he _,mul_ite]

omit [Fintype ι] in
theorem Edge.expand (h : Edge D p u d)
    (hy : ∀ i, CommonZero D u i → position D i d = 0 → position D i y = 0) :
    ∃ t : ℝ, y = t • d + ∑ j, position D (p j) y • u j := by
  let x := ∑ j, position D (p j) y • u j
  have hz (k) : position D (p k) (y - x) = 0 := by
    rw [map_sub,show position D (p k) x = _ from
      Exclusive.weighted (t := k) (h.unit k) (fun j ↦ position D (p j) y),sub_self]
  obtain ⟨t,ht⟩ := h.line _ hz fun i hi hd ↦ by
    simp [x,hy i hi hd,hi _]
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

omit [Fintype ι] [Fintype τ] in
theorem Edge.pivot (h : Edge D p u d) (hi : position D i d = 1) : Pivot D d i := by
  refine ⟨hi,fun y hz he ↦ ?_⟩
  obtain ⟨t,rfl⟩ := h.line y (fun k ↦ hz _ (h.kernel k)) fun j _ hj ↦ hz _ hj
  simp [hi] at he
  simp [he]

omit [Fintype ι] in
theorem Edge.exchange (h : Edge D p u d)
    (he : ∀ j ∈ B, ∃ i, Exclusive D u j i ∧ position D i d = 1)
    {j : τ} (hj : j ∈ B) : Pivot D ((∑ k ∈ B, u k) - d) (p j) := by
  have hp (k : τ) := Exclusive.read (B := B) (t := k) (h.unit k)
  refine ⟨by simp [hp,h.kernel,hj], fun y hz hy ↦ ?_⟩
  obtain ⟨t,ht⟩ := h.expand (y := y) fun i hi hd ↦ hz i (by simp [hi _,hd])
  have hk (k) (hm : k ∈ B) : t + position D (p k) y = 0 := by
    obtain ⟨i,hi,hd⟩ := he k hm
    have hw := hz i (by rw [map_sub,hi.read,hd,ite_eq_left hm,sub_self])
    rw [ht,map_add,map_smul,hi.weighted,hd,smul_eq_mul,mul_one] at hw
    exact hw
  have hzero : t = 0 := by simpa [hy] using hk j hj
  have hall (k) : position D (p k) y = 0 := by
    by_cases hm : k ∈ B
    · simpa [hzero] using hk k hm
    exact hz _ (by simp [hp,h.kernel,hm])
  simpa [hzero,hall] using ht

theorem Edge.bordered (h : Edge D p u d) (hm : MassRows D F γ)
    (hb : B.Nonempty) (he : ∀ j ∈ B, ∃ i, Exclusive D u j i ∧ position D i d = 1)
    (hs : C ⊆ B) : Bounded D F (d - ∑ k ∈ C, u k) := by
  rcases C.eq_empty_or_nonempty with h0|⟨j,hj⟩
  · obtain ⟨k,hk⟩ := hb
    obtain ⟨i,_,hi⟩ := he k hk
    simpa [h0] using (h.pivot hi).bound hm
  rw [← neg_sub]
  exact ((h.exchange (fun k h ↦ he k (hs h)) hj).bound hm).neg

end GroupOptimization.TrimodularIP.Linkage
