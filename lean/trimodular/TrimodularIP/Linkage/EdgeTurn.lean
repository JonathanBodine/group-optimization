import TrimodularIP.Linkage.Crossing

/-! # From an exposed half-line of a minimizing face to a primitive turn -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I : Finset ι}
  {x y z d w : Fin n → ℝ} {i j : ι}

/-- First minimize c on the fiber through x, then f on that minimizing
face. Both minima are evaluated at x, the endpoint of the exposed ray. -/
def ExposedOnMinimum (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x d : Fin n → ℝ) :=
  ∃ c f : Form n, Optimal D I c x ∧
    (∀ y, Slice D (kernel D I) x y → c y = c x → f x ≤ f y) ∧
    ∀ y, Slice D (kernel D I) x y ∧ c y = c x ∧ f y = f x ↔
      ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d

omit [Fintype ι] in
theorem ExposedOnMinimum.of_exposes
    (he : Exposes D (kernel D I) x {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • d}) :
    ExposedOnMinimum D I x d := by
  obtain ⟨f,hf,hs⟩ := he
  have hx := ((hs x).mpr ⟨0,le_rfl,by simp⟩).2
  refine ⟨0,f,fun _ _ _ ↦ le_rfl,fun y hy _ ↦ hx ▸ ?_,fun y ↦ ?_⟩
  · exact hf y hy
  simpa [hx] using hs y

/-- A two-sided feasible move in a minimum face preserves both costs. -/
theorem ExposedOnMinimum.move (he : ExposedOnMinimum D I x d)
    (hz : ∃ a : ℝ, 0 ≤ a ∧ z = x + a • d)
    (hw : w ∈ kernel D I) (ha : ∀ i, position D i z = 0 → position D i w = 0) :
    ∃ t s : ℝ, 0 < t ∧ 0 ≤ s ∧ z + t • w = x + s • d := by
  obtain ⟨c,f,hc,hf,hs⟩ := he
  obtain ⟨hz,hcz,hfz⟩ := (hs z).mpr hz
  obtain ⟨t,ht,hstep⟩ := short Set.finite_univ (fun i ↦ position D i z)
    (fun i ↦ |position D i w|) (fun i _ ↦ hz.2 i) (fun i _ hi ↦ by simp [ha i hi])
  have hp : Slice D (kernel D I) x (z + t • w) := by
    refine ⟨?_,fun i ↦ ?_⟩
    · rw [add_sub_right_comm]
      exact (kernel D I).add_mem hz.1 ((kernel D I).smul_mem _ hw)
    change 0 ≤ position D i _
    rw [map_add,map_smul,smul_eq_mul]
    linarith [hstep i trivial,mul_le_mul_of_nonneg_left (neg_le_abs (position D i w)) ht.le]
  have hm : Slice D (kernel D I) x (z - t • w) := by
    refine ⟨?_,fun i ↦ ?_⟩
    · rw [sub_right_comm]
      exact (kernel D I).sub_mem hz.1 ((kernel D I).smul_mem _ hw)
    change 0 ≤ position D i _
    rw [map_sub,map_smul,smul_eq_mul]
    linarith [hstep i trivial,mul_le_mul_of_nonneg_left (le_abs_self (position D i w)) ht.le]
  have cp := hc _ hp.2 hp.1
  have cm := hc _ hm.2 hm.1
  rw [map_add,hcz] at cp
  rw [map_sub,hcz] at cm
  have ep : c (z + t • w) = c x := by rw [map_add,hcz]; linarith
  have em : c (z - t • w) = c x := by rw [map_sub,hcz]; linarith
  have fp := hf _ hp ep
  have fm := hf _ hm em
  rw [map_add,hfz] at fp
  rw [map_sub,hfz] at fm
  obtain ⟨s,hpos,hval⟩ := (hs _).mp ⟨hp,ep,by rw [map_add,hfz]; linarith⟩
  exact ⟨t,s,ht,hpos,hval⟩

theorem Turn.of_minimum_edge (h : MassRows D F γ) (hr : PositionRay D r)
    (he : ExposedOnMinimum D I x (realVec r)) : Turn D I x (realVec r) := by
  have zero : ∃ t : ℝ, 0 ≤ t ∧ x = x + t • realVec r := ⟨0,le_rfl,by simp⟩
  have one : ∃ t : ℝ, 0 ≤ t ∧ x + realVec r = x + t • realVec r :=
    ⟨1,zero_le_one,by simp⟩
  have he' := he
  obtain ⟨_,_,_,_,hs⟩ := he'
  have hx := ((hs _).mpr zero).1.2
  have hk := ((hs _).mpr one).1.1
  rw [add_sub_cancel_left] at hk
  have hn (j) : 0 ≤ position D j (realVec r) := by
    rcases position_bit h hr j with e|e <;> simp [e]
  refine ⟨hk,fun j _ ↦ hn j,?_,?_⟩
  · by_contra! hnone
    obtain ⟨t,s,ht,hpos,heq⟩ := he.move zero ((Projection.kernel D I).neg_mem hk) (fun i hi ↦ by
      rw [map_neg,(position_bit h hr i).resolve_right (hnone i hi),neg_zero])
    obtain ⟨i,hi⟩ := exists_coord hr.1.elementary.ne
    have hb := (position_bit h hr i).resolve_left (by
      rw [position_apply,← realVec_mulVec]; simpa using hi)
    have e := congrArg (position D i) (add_left_cancel heq)
    simp only [map_smul,map_neg,hb,smul_eq_mul] at e
    linarith
  intro y hy ha
  obtain ⟨t,s,ht,_,heq⟩ := he.move one hy fun i hi ↦ by
    have hi' : 0 ≤ position D i x := hx i
    rw [map_add] at hi
    exact ha i (by linarith [hn i]) (by linarith [hn i])
  rw [add_assoc] at heq
  have eq := add_left_cancel heq
  refine ⟨t⁻¹ * (s - 1),?_⟩
  rw [mul_smul,sub_smul,one_smul,← eq,add_sub_cancel_left,inv_smul_smul₀ ht.ne']

theorem Turn.of_exposed (h : MassRows D F γ) (hr : PositionRay D r)
    (he : Exposes D (Projection.kernel D I) x {y | ∃ t : ℝ, 0 ≤ t ∧ y = x + t • realVec r}) :
    Turn D I x (realVec r) :=
  Turn.of_minimum_edge h hr (.of_exposes he)

/-- Geometric crossing data suffice for the active-row crossing used by
Lemmas 6.7(b) and 6.9. The first objective may be zero. -/
theorem Crossing.of_minimum_edge (h : LocalData D F γ I) (hr : PositionRay D r)
    (he : ExposedOnMinimum D I (x+y) (realVec r))
    (hs : ∃ c, Generic D c ∧ Free D I c ∧ Best D I c i x ∧ Best D I c j y)
    (hp : ∃ k, centered F k x = 2/3 ∧ centered F k y = -1/3 ∧ centered F k (realVec r) = -1)
    (hq : ∃ l, centered F l y = 2/3 ∧ centered F l x = -1/3 ∧ centered F l (realVec r) = -1) :
    Crossing D F I i j x y (realVec r) := by
  refine ⟨hs,Turn.of_minimum_edge h.rows hr he,fun a ↦ ?_,hp,hq⟩
  change 0 ≤ position D a (realVec r)
  rcases position_bit h.rows hr a with e|e <;> simp [e]

end GroupOptimization.TrimodularIP.Linkage
