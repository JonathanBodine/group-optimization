import TrimodularIP.Sites.ShiftCone

/-! # The row transitions for the one-third shift (Claim 6.D) -/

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

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

namespace Change

variable (c : Change D F D' F' v)
include c

theorem from_zero (a : Index ι κ) (hP : ∀ y, slack D F (atom a) (c.point y) = P (c.L y)) :
    ∃ j : ι', ∀ y, position D' j y = P (c.L y) := by
  obtain ⟨b,hb⟩ := c.backward a
  have he (y) : slack D' F' (atom b) y = P (c.L y) := (hb _).symm.trans (hP y)
  have hz := he 0
  rcases b with ⟨j|j,t⟩ <;> cases t <;> norm_num [slack_atom] at hz
  exact ⟨j,fun y ↦ by
    change (realMat D' *ᵥ y) j = _
    simpa [slack_atom] using he y⟩

theorem from_third (a : Index ι κ)
    (hP : ∀ y, slack D F (atom a) (c.point y) = 1/3 - P (c.L y)) :
    ∃ j : κ', ∀ y, centered F' j y = P (c.L y) := by
  obtain ⟨b,hb⟩ := c.backward a
  have he (y) : slack D' F' (atom b) y = 1/3 - P (c.L y) := (hb _).symm.trans (hP y)
  have hz := he 0
  rcases b with ⟨j|j,t⟩ <;> cases t <;> norm_num [slack_atom] at hz
  refine ⟨j,fun y ↦ ?_⟩
  change -(F' *ᵥ y) j = _
  have ht := he y
  simp [slack_atom] at ht
  linarith

theorem position_zero (i : ι) (hi : position D i v = 0) :
    ∃ j : ι', ∀ y, position D' j y = position D i (c.L y) := by
  apply c.from_zero (.inl i,false)
  intro y
  change (realMat D *ᵥ v) i = 0 at hi
  simp [slack_atom,point,mulVec_add,hi]
  rfl

theorem position_third (i : ι) (hi : position D i v = 1/3) :
    ∃ j : κ', ∀ y, centered F' j y = -position D i (c.L y) := by
  refine c.from_third (P := -position D i) (.inl i,false) ?_
  intro y
  change (realMat D *ᵥ v) i = 1/3 at hi
  simp [slack_atom,point,mulVec_add,hi]
  rfl

theorem centered_third (j : κ) (hj : centered F j v = 1/3) :
    ∃ i : ι', ∀ y, position D' i y = -centered F j (c.L y) := by
  refine c.from_zero (P := -centered F j) (.inr j,false) ?_
  intro y
  change -(F *ᵥ v) j = 1/3 at hj
  change _ = - -(F *ᵥ c.L y) j
  simp [slack_atom,point,mulVec_add]
  linarith

theorem centered_negative (j : κ) (hj : centered F j v = -1/3) :
    ∃ i : κ', ∀ y, centered F' i y = -centered F j (c.L y) := by
  refine c.from_third (P := -centered F j) (.inr j,true) ?_
  intro y
  change -(F *ᵥ v) j = -1/3 at hj
  change _ = 1/3 - - -(F *ᵥ c.L y) j
  simp [slack_atom,point,mulVec_add]
  linarith

theorem centered_zero (j : κ) (hj : centered F j v = 0) :
    ∃ i : κ', ∀ y, centered F' i y = centered F j (c.L y) := by
  refine c.from_third (P := centered F j) (.inr j,false) ?_
  intro y
  change -(F *ᵥ v) j = 0 at hj
  change _ = 1/3 - -(F *ᵥ c.L y) j
  simp [slack_atom,point,mulVec_add]
  linarith

end Change

omit [Fintype κ] in
theorem min_free (h : LocalData D F γ I) {a : ℝ} (hm : UnitMin D I P i a) : Free D I P := by
  intro y hy
  obtain ⟨r,hr,he⟩ := hm.2
  have hx := lift_mem h hr
  have hx' : realVec r + y ∈ fiber D I {i} := by
    refine ⟨by rw [mulVec_add];exact add_nonneg hx.1 hy.1,fun j hj ↦ ?_⟩
    rw [mulVec_add,Pi.add_apply,hx.2 _ hj,hy.2 _ hj]
    simp [bit]
  have hl := hm.1 _ hx'
  rw [map_add,he] at hl
  linarith

theorem SitesMap.unit_min (s : SitesMap D F D' F' v I I') (h : LocalData D F γ I)
    (h' : LocalData D' F' γ' I') {P' : Form n} (hv : P v = 0)
    (he : ∀ z, P' z = P (s.L z)) (i : I) {a : ℝ} (hm : UnitMin D I P i.val a) :
    UnitMin D' I' P' (s.e i).val a := by
  have hf' := (s.free hv he).mp (min_free h hm)
  obtain ⟨b,hb⟩ := minimum h' (s.e i).property hf'
  obtain ⟨u,hu,heu⟩ := hm.2
  obtain ⟨w,hw,hew⟩ := hb.2
  have h1 := (s.lower hv he i a).mp hm.1 _ (lift_mem h' hw)
  have h2 := (s.lower hv he i b).mpr hb.1 _ (lift_mem h hu)
  rw [show a = b by linarith]
  exact hb


end Projection
end GroupOptimization.TrimodularIP.Sites
