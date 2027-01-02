import TrimodularIP.RepresentativeCode.Reduction

/-! # The representative row from one invocation of the switch program -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


open Sites Function

structure Batch where
  m : ℕ
  n : ℕ
  p : ℕ
  A : Mat ℚ n m
  I : Finset (Fin n)
  r : Fin n → ℤ
  h : Fin n → ℤ
  b : Fin n → ℚ
  x : Fin n → ℤ
  setup : ColoringSetup (image A) I p r
  desc : Descends (image A) I p (Representatives.gain I r) h
  prices : Prices (inside (project (image A) I) (support r)ᶜ) p h (charge b) (1/12) 18
  price_nn : 0 ≤ b
  nonneg : 0 ≤ x
  member : realVec x ∈ project (image A) I

namespace Batch

variable (B : Batch)

def S := ((support B.r)ᶜ : Set (Fin B.n)).toFinset

def D := removed B.A B.I B.S B.p B.h

theorem data :
    (B.D : Set (Fin B.n)) ⊆ (support B.r)ᶜ ∧ Disjoint (B.D : Set (Fin B.n)) (B.I : Set (Fin B.n)) ∧
    ∃ k, ColoringProblem (image (erased B.A B.D)) B.I B.p B.r k B.S
      (charge B.b) ((1/12:ℚ) : ℝ) 18 := by
  obtain ⟨T,k,rfl,hs,hi,hp⟩ := reduce_at B.setup (fun i h ↦ not_ne_iff.mp h) B.desc B.prices
  simp only [D,removed,S,Set.coe_toFinset,image_erased,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat]
  exact ⟨hs,hi,k,hp⟩

theorem nn : 0 ≤ fun i ↦ (B.b i : ℝ) := fun i ↦ by simpa using B.price_nn i

abbrev job : Job where
  m := B.m
  n := B.n
  p := B.p
  d := ⟨0,B.setup.pos⟩
  A := erased B.A B.D
  I := B.I
  S := B.S
  r := B.r
  h := B.data.2.2.choose
  b := B.b
  x := hide B.D B.x
  δ := 1 / 12
  β := 18
  P := B.data.2.2.choose_spec
  prices := fun _ _ hn ↦ dotProduct_nonneg_of_nonneg B.nn hn
  nonneg := hide_nonneg _ B.nonneg
  member := by
    rw [image_erased,project_comm,← hide_realVec]
    exact hide_mem _ B.member

def Result (g : Fin B.n → ℤ) :=
  Descends (image B.A) B.I B.p (Representatives.gain B.I B.r) g ∧
  Bound (project (image B.A) B.I) B.x g (support B.r)ᶜ (charge B.b) (1/12)

/-- Keep the estimate on the entire projected box, since an arbitrary
point there need not have a lift inside the original box. -/
theorem projectedBound {f : B.job.Color} (hd : B.job.Done f) :
    Bound (project (project (image B.A) B.I) B.D) B.x (hide B.D (B.job.G f B.job.d))
      (support B.r)ᶜ (charge B.b) (1/12) := by
  intro y hy hl hu
  have hm : hide B.D y ∈ B.job.U := by
    change _ ∈ project (image (erased B.A B.D)) B.I
    rw [image_erased,project_comm]
    have he : hide B.D y = y := by
      ext i
      by_cases hi : i ∈ B.D
      · exact (hide_of_mem y hi).trans (project_zero hy hi).symm
      · exact hide_of_notMem _ hi
    rw [he]
    exact hy
  rw [← hide_realVec,hide_dot]
  refine (hd _ hm ?_ ?_).trans ?_
  · change -realVec (hide B.D B.x) ≤ _
    rw [← hide_realVec,← hide_neg]
    exact hide_mono _ hl
  · change _ ≤ realVec (hide B.D B.x)
    rw [← hide_realVec]
    exact hide_mono _ hu
  change majorant B.S (charge B.b) ((1/12:ℚ) : ℝ) (realVec (hide B.D B.x)) ≤ _
  simp only [S,Set.coe_toFinset,majorant_eval,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
    ← hide_realVec]
  have hn : 0 ≤ realVec B.x := fun i ↦ by simpa using B.nonneg i
  have hle := hide_le hn B.D
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hle j) (by norm_num))
    (mul_le_mul_of_nonneg_left (subprice B.nn hle) (by norm_num))

theorem result {f : B.job.Color} (hf : Valid B.job.V B.job.I f) (hd : B.job.Done f) :
    B.Result (hide B.D (B.job.G f B.job.d)) := by
  have hh : B.job.V = project (image B.A) B.D := image_erased _ _
  constructor
  · intro v hv
    have he : ∀ j ∈ (B.D : Set (Fin B.n)), Representatives.gain B.I B.r j = 0 := by
      intro j hj
      have hn : j ∉ B.I := fun h ↦ Set.disjoint_left.mp B.data.2.1 hj h
      simp [Representatives.gain,indicatorRow,hn,not_ne_iff.mp (B.data.1 hj)]
    have hm : realVec (hide B.D v) ∈ B.job.V := by
      rw [hh,← hide_realVec]
      exact hide_mem _ hv
    have e := (B.job.forms hf).congr B.job.d _ hm
    change _ ⬝ᵥ hide (B.I : Set (Fin B.n)) (hide (B.D : Set (Fin B.n)) v) ≡
      Representatives.gain B.I B.r ⬝ᵥ hide B.D v [ZMOD B.p] at e
    rw [dot_hide he,hide_hide,Set.union_comm,← hide_hide] at e
    rw [hide_dot]
    exact e
  intro y hy hl hu
  have hle := hide_le (show 0 ≤ realVec B.x from fun i ↦ by simpa using B.nonneg i) B.D
  have hlow := hide_mono B.D hl
  rw [hide_neg] at hlow
  have h := B.projectedBound hd _ (hide_mem B.D hy)
    ((neg_le_neg hle).trans hlow) ((hide_mono B.D hu).trans hle)
  simpa only [← hide_realVec,hide_dot,hide_hide,Set.union_self] using h

end Batch
end GroupOptimization.TrimodularIP.RepresentativeCode
