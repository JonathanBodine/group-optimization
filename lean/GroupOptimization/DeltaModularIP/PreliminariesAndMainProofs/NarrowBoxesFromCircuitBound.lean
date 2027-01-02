import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.NarrowBoxesFromCircuitBoundHelpers
import GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared
open Polyhedra in
private theorem narrowBoxesFromCircuitBound_aux_real (L : RationalSpace (Fin n)) :
    let U := Submodule.span ℝ (Set.range fun y : L ↦ ratVec ℝ y.val)
    GroupConstrainedIP.RationalSpace U ∧ finrank ℝ U = finrank ℚ L ∧
      ∀ z : Fin n → ℚ, ratVec ℝ z ∈ U ↔ z ∈ L := by
  intro U
  obtain ⟨A, hA⟩ := Cap.exists_presentation L
  obtain ⟨k, Q, hQ, eq⟩ := Terrain.HeightsFrame.dualMatrix hA.1
  have ker : kernel Q = L := by
    unfold kernel overQ
    rw [← Cap.dual_rowSpace, hQ, hA.2, Binary.dual_dual]
  have mem (z : Fin n → ℚ) : ratVec ℝ z ∈ Circuits.columns Aᵀ ↔ z ∈ L := by
    conv_rhs => rw [← ker]
    change (∃ v, (Gain.realMatrix A)ᵀ *ᵥ v = ratVec ℝ z) ↔ overQ Q *ᵥ z = 0
    rw [← eq]
    have h : Circuits.realMat Q *ᵥ ratVec ℝ z = ratVec ℝ (overQ Q *ᵥ z) := by
      ext i
      simp [Circuits.realMat, mulVec, dotProduct, ratVec, overQ]
    change Circuits.realMat Q *ᵥ ratVec ℝ z = 0 ↔ _
    rw [h]
    simp [ratVec, funext_iff]
  have hu : U = Circuits.columns Aᵀ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact (mem _).mpr x.property
    · rw [Circuits.columns, range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : (overQ A).row i ∈ L := by
        exact hA.2.le (show (overQ A).row i ∈ Cap.rowSpace A from Submodule.subset_span ⟨i, rfl⟩)
      refine Submodule.subset_span ⟨⟨_, hi⟩, ?_⟩
      ext j
      simp [ratVec, overQ, Circuits.realMat]
  rw [hu]
  refine ⟨⟨_, Aᵀ, rfl⟩, ?_, mem⟩
  have hi : LinearIndependent ℝ (Circuits.realMat Aᵀ).col :=
    Terrain.HeightsFrame.realFull hA.1
  rw [Circuits.columns, range_mulVecLin, finrank_span_eq_card hi, Fintype.card_fin]

open Polyhedra in
private theorem narrowBoxesFromCircuitBound_aux_proximity (L : RationalSpace (Fin n))
    (B : Box n) (cInf g : ℕ)
    (hc : ∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ cInf) (hg : B.labels.m ≤ g)
    (hf : ∃ y, B.Feasible L y) (x : Fin n → ℝ) (hx : B.Relaxation L x)
    (ho : ∀ z, B.Relaxation L z → (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ z ≤
      (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ x) :
    ∃ y, B.Correct L (.optimal y) ∧
      ∀ i, |(y i : ℝ) - x i| ≤ (((finrank ℚ L + g - 1) * cInf : ℕ) : ℝ) := by
  let U := Submodule.span ℝ (Set.range fun y : L ↦ ratVec ℝ y.val)
  obtain ⟨hu, hd, mem⟩ := narrowBoxesFromCircuitBound_aux_real L
  have equiv (y : Fin n → ℤ) :
      B.Relaxation L (intVec ℝ y) ∧ IP.evaluate B.labels.γ y = B.labels.r ↔ B.Feasible L y := by
    have h := mem (fun i ↦ (y i : ℚ) - B.y₀.val i)
    rw [show ratVec ℝ (fun i ↦ (y i : ℚ) - B.y₀.val i) =
      (fun i ↦ (y i : ℝ) - B.y₀.val i) by ext; simp [ratVec]] at h
    change ((fun i ↦ (y i : ℝ) - B.y₀.val i) ∈ U ∧
      GroupConstrainedIP.RealIntervals B.lower B.upper (intVec ℝ y)) ∧ _ ↔ _
    rw [show (fun i ↦ (y i : ℝ) - B.y₀.val i) ∈ U ↔ _ from h]
    simp only [Box.Feasible, label, IP.Within, GroupConstrainedIP.RealIntervals,
      intVec, Int.cast_le, and_assoc]
  have lift (f) (h : GroupConstrainedIP.Circuit U f) :
      ∃ (d : Fin n → ℤ) (b : ℝ), 0 < b ∧ LinearMap.id (R := ℝ) (intVec ℝ d) =
        b • intVec ℝ f ∧ ∀ i, |intVec ℝ d i| ≤ (cInf : ℝ) := by
    have hf' : Circuit L f := by
      refine ⟨h.1, (mem _).mp ?_, h.2.2.1, ?_⟩
      · rw [show ratVec ℝ (fun i ↦ (f i : ℚ)) = intVec ℝ f by ext; simp [ratVec, intVec]]
        exact h.2.1
      intro y hy hL hs
      have support : Function.support (ratVec ℝ y) = Function.support y := by
        ext i
        simp [Function.mem_support, ratVec]
      have hy' : ratVec ℝ y ≠ 0 := by simpa [ratVec, funext_iff] using hy
      rw [← support]
      exact h.2.2.2 _ hy' ((mem _).mpr hL) (support ▸ hs)
    refine ⟨f, 1, zero_lt_one, by simp, fun i ↦ ?_⟩
    have hi := hc f hf' i
    have he : (↑(f i).natAbs : ℤ) ≤ (cInf : ℤ) := by exact_mod_cast hi
    rw [Int.natCast_natAbs] at he
    change |(f i : ℝ)| ≤ (cInf : ℝ)
    exact_mod_cast he
  let c := fun i ↦ -(B.profit i : ℚ)
  have hmin (y) (hy : B.Relaxation L y) : ratVec ℝ c ⬝ᵥ x ≤ ratVec ℝ c ⬝ᵥ y := by
    have he : ratVec ℝ c = -(fun i ↦ (B.profit i : ℝ)) := by ext; simp [c, ratVec]
    rw [he, neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
    exact ho y hy
  have box (y) : B.Relaxation L y ↔ y - x ∈ U ∧ GroupConstrainedIP.RealIntervals B.lower B.upper y := by
    let v := ratVec ℝ B.y₀.val
    have h : x - v ∈ U := hx.1
    rw [show y - x = (y - v) - (x - v) from (sub_sub_sub_cancel_right ..).symm,
      Submodule.sub_mem_iff_left _ h]
    rfl
  obtain ⟨z, hz⟩ := hf
  obtain ⟨y, ⟨hy, opt⟩, close⟩ := GroupConstrainedIP.Distance.proximity
    B.labels.γ c B.labels.r (B.Relaxation L) x hx hmin LinearMap.id hu (fun _ ↦ cInf) lift
    B.lower B.upper box ⟨z, (equiv z).mpr hz⟩
  refine ⟨y, ⟨(equiv y).mp hy, ?_⟩, ?_⟩
  · intro w hw
    have he (z : Fin n → ℤ) : IP.evaluate c z = -((B.profit ⬝ᵥ z : ℤ) : ℚ) := by
      simp [IP.evaluate, c, dotProduct, mul_comm, Finset.sum_neg_distrib]
    have h := opt w ((equiv w).mpr hw)
    rwa [he, he, neg_le_neg_iff, Int.cast_le] at h
  · intro i
    have card : Fintype.card B.labels.G ≤ g := by
      rw [← Fintype.card_congr B.labels.e, Fintype.card_fin]
      exact hg
    have h := close i
    rw [hd] at h
    refine le_trans h ?_
    gcongr

section

open Polyhedra GroupSFM GroupConstrainedIP.Certificates

private def narrowBoxesFromCircuitBound_aux_span (V : RationalSpace (Fin n)) :=
  Submodule.span ℝ (Set.range fun y : V ↦ ratVec ℝ y.val)

private theorem narrowBoxesFromCircuitBound_aux_kernel (Q : Matrix (Fin r) (Fin n) ℤ) :
    GroupConstrainedIP.kernel Q = narrowBoxesFromCircuitBound_aux_span (kernel Q) := by
  have test (x : Fin n → ℚ) : ratVec ℝ x ∈ GroupConstrainedIP.kernel Q ↔ x ∈ kernel Q := by
    change Circuits.realMat Q *ᵥ ratVec ℝ x = 0 ↔ overQ Q *ᵥ x = 0
    have h : Circuits.realMat Q *ᵥ ratVec ℝ x = ratVec ℝ (overQ Q *ᵥ x) := by
      ext i
      simp [Circuits.realMat,mulVec,dotProduct,ratVec,overQ]
    rw [h]
    simp [ratVec,funext_iff]
  unfold narrowBoxesFromCircuitBound_aux_span
  apply le_antisymm
  · obtain ⟨k,A,_,e⟩ := GroupConstrainedIP.MinorBounds.frame
      (GroupConstrainedIP.Decomposition.of_kernel Q)
    rw [← e,Circuits.columns,range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : ratVec ℝ ((overQ A).col i) = (Circuits.realMat A).col i := by
      ext j
      simp [ratVec,overQ,Circuits.realMat]
    have mem := (test ((overQ A).col i)).mp (by
      rw [eq,← e,Circuits.columns,range_mulVecLin]
      exact Submodule.subset_span ⟨i,rfl⟩)
    exact Submodule.subset_span ⟨⟨_,mem⟩,eq⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (test _).mpr x.property

private theorem narrowBoxesFromCircuitBound_aux_columns (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (h : IntegralBasis Φ L) :
    GroupConstrainedIP.kernel (GroupConstrainedIP.Intervals.residual Φ) = narrowBoxesFromCircuitBound_aux_span L := by
  have hi : GroupConstrainedIP.MinorBounds.Full Φ :=
    Terrain.HeightsFrame.realFull (A := Φᵀ) h.1
  rw [GroupConstrainedIP.Intervals.kernel_span hi]
  unfold narrowBoxesFromCircuitBound_aux_span
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Circuits.columns,range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem : (overQ Φ).col i ∈ L := h.2.le (Submodule.subset_span ⟨i,rfl⟩)
    refine Submodule.subset_span ⟨⟨_,mem⟩,?_⟩
    ext j
    simp [ratVec,overQ,Circuits.realMat]
  · rw [(narrowBoxesFromCircuitBound_aux_real L).2.1,Circuits.columns,range_mulVecLin,finrank_span_eq_card hi,
      ← h.2,finrank_span_eq_card h.1]

private theorem narrowBoxesFromCircuitBound_aux_system (L : RationalSpace (Fin n)) (B : Box n)
    (Q : Matrix (Fin r) (Fin n) ℤ) (eq : GroupConstrainedIP.kernel Q = narrowBoxesFromCircuitBound_aux_span L) (x : Fin n → ℝ) :
    region (GroupConstrainedIP.Intervals.system ((factor B.y₀ : ℤ) • Q) B.lower B.upper)
      (GroupConstrainedIP.Intervals.rhs (Q *ᵥ clearVec B.y₀) B.lower B.upper) x ↔
      B.Relaxation L x := by
  rw [GroupConstrainedIP.Intervals.system_iff]
  change _ ↔ x - ratVec ℝ B.y₀.val ∈ narrowBoxesFromCircuitBound_aux_span L ∧ _
  have e : intVec ℝ (Q *ᵥ clearVec B.y₀) = Circuits.realMat Q *ᵥ intVec ℝ (clearVec B.y₀) :=
    GroupConstrainedIP.MinorBounds.realVec_mulVec _ _
  rw [← eq,GroupConstrainedIP.kernel,LinearMap.mem_ker,mulVecLin_apply,mulVec_sub,sub_eq_zero,e,
    GroupConstrainedIP.Intervals.coerced,GroupConstrainedIP.Intervals.scaleMatrix,
    mulVec_smul,smul_mulVec,smul_right_inj (GroupConstrainedIP.Intervals.pos _).ne']

private def narrowBoxesFromCircuitBound_aux_low (B : Box n) (v : IP.Fractions n) (R : ℕ) (j : Fin n) : ℤ :=
  let a := GroupConstrainedIP.Intervals.left v R j
  max a ((B.lower j).getD a)

private def narrowBoxesFromCircuitBound_aux_high (B : Box n) (v : IP.Fractions n) (R : ℕ) (j : Fin n) : ℤ :=
  let b := GroupConstrainedIP.Intervals.right v R j
  min b ((B.upper j).getD b)

private def narrowBoxesFromCircuitBound_aux_range (B : Box n) (l u : Fin n → ℤ) : Box n :=
  { B with lower := some ∘ l, upper := some ∘ u }

private theorem narrowBoxesFromCircuitBound_aux_clip (L : RationalSpace (Fin n)) (B : Box n) (v : IP.Fractions n)
    (R : ℕ) (y : Fin n → ℤ) :
    let l := narrowBoxesFromCircuitBound_aux_low B v R
    let u := narrowBoxesFromCircuitBound_aux_high B v R
    (narrowBoxesFromCircuitBound_aux_range B l u).Feasible L y ↔ B.Feasible L y ∧
      GroupConstrainedIP.Intervals.left v R ≤ y ∧ y ≤ GroupConstrainedIP.Intervals.right v R := by
  intro l u
  have low : l ≤ y ↔ (∀ i b, B.lower i = some b → b ≤ y i) ∧
      GroupConstrainedIP.Intervals.left v R ≤ y := by
    rw [Pi.le_def,Pi.le_def,← forall_and]
    apply forall_congr'
    intro i
    cases h : B.lower i <;> simp [l,narrowBoxesFromCircuitBound_aux_low,h,max_le_iff,and_comm]
  have high : y ≤ u ↔ (∀ i b, B.upper i = some b → y i ≤ b) ∧
      y ≤ GroupConstrainedIP.Intervals.right v R := by
    rw [Pi.le_def,Pi.le_def,← forall_and]
    apply forall_congr'
    intro i
    cases h : B.upper i <;> simp [u,narrowBoxesFromCircuitBound_aux_high,h,le_min_iff,and_comm]
  have bounded : IP.Within (some ∘ l) (some ∘ u) y ↔ l ≤ y ∧ y ≤ u := by
    simp [IP.Within,Pi.le_def]
  simp only [Box.Feasible,narrowBoxesFromCircuitBound_aux_range,bounded,low,high]
  unfold IP.Within
  tauto

private def narrowBoxesFromCircuitBound_aux_cost (B : Box n) := whole (-B.profit)

private theorem narrowBoxesFromCircuitBound_aux_neg (B : Box n) :
    ratVec ℝ (narrowBoxesFromCircuitBound_aux_cost B).val = -(fun j ↦ (B.profit j : ℝ)) := by
  ext j
  simp [narrowBoxesFromCircuitBound_aux_cost,ratVec,intVec]

private theorem narrowBoxesFromCircuitBound_aux_feas (L : RationalSpace (Fin n)) (B : Box n) (y : Fin n → ℤ)
    (h : B.Feasible L y) : B.Relaxation L (intVec ℝ y) := by
  refine ⟨?_, by simpa [GroupConstrainedIP.RealIntervals,intVec,IP.Within] using h.2.1⟩
  have e := ((narrowBoxesFromCircuitBound_aux_real L).2.2 _).mpr h.1
  rw [show ratVec ℝ (fun i ↦ (y i : ℚ) - B.y₀.val i) =
      (fun i ↦ (y i : ℝ) - B.y₀.val i) by ext; simp [ratVec]] at e
  exact e

private theorem narrowBoxesFromCircuitBound_aux_ray (L : RationalSpace (Fin n)) (B : Box n)
    (x : Fin n → ℝ) (hx : B.Relaxation L x) (d : Fin n → ℤ)
    (hd : IP.LinearReply.Improving (B.Relaxation L) (ratVec ℝ (narrowBoxesFromCircuitBound_aux_cost B).val) (intVec ℝ d)) :
    d ∈ lattice L ∧ 0 < B.profit ⬝ᵥ d ∧ IP.Recedes B.lower B.upper d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := hd.2 _ hx 1 one_pos.le
    rw [one_smul] at e
    have mem := (narrowBoxesFromCircuitBound_aux_span L).sub_mem e.1 hx.1
    apply ((narrowBoxesFromCircuitBound_aux_real L).2.2 (fun i ↦ (d i : ℚ))).mp
    have eq : (fun i ↦ (x + intVec ℝ d) i - (B.y₀.val i : ℝ)) -
        (fun i ↦ x i - (B.y₀.val i : ℝ)) = ratVec ℝ (fun i ↦ (d i : ℚ)) := by
      ext i
      simp [ratVec,intVec]
    rw [eq] at mem
    exact mem
  · have lt := hd.1
    rw [narrowBoxesFromCircuitBound_aux_neg, neg_dotProduct, neg_lt_zero] at lt
    simp only [dotProduct, intVec] at lt
    unfold dotProduct
    exact_mod_cast lt
  · intro j a ha
    by_contra! h
    have lt : (d j : ℝ) < 0 := by exact_mod_cast h
    have hy := hx.2.1 j a ha
    let s := (x j - a + 1) / -(d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hz := (hd.2 _ hx s hs).2.1 j a ha
    have eq : s * -(d j : ℝ) = x j - a + 1 := div_mul_cancel₀ _ (by linarith)
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  · intro j a ha
    by_contra! h
    have lt : 0 < (d j : ℝ) := by exact_mod_cast h
    have hy := hx.2.2 j a ha
    let s := ((a : ℝ) - x j + 1) / (d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by linarith) lt.le
    have hz := (hd.2 _ hx s hs).2.2 j a ha
    have eq : s * (d j : ℝ) = (a : ℝ) - x j + 1 := div_mul_cancel₀ _ lt.ne'
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith

private theorem narrowBoxesFromCircuitBound_aux_unbounded (L : RationalSpace (Fin n)) (B : Box n) (d y : Fin n → ℤ)
    (hy : B.Feasible L y) (hd : d ∈ lattice L) (hp : 0 < B.profit ⬝ᵥ d)
    (hz : label B.labels d = 0) (hr : IP.Recedes B.lower B.upper d) :
    B.Correct L (.unbounded y d) := by
  refine ⟨hy, hd, hp, hz, ?_⟩
  intro t
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have mem := L.add_mem hy.1 (L.smul_mem (t : ℚ) (show (fun j ↦ (d j : ℚ)) ∈ L from hd))
    convert mem using 1
    ext i
    simp [nsmul_eq_mul]
    ring
  · intro i b h
    refine (hy.2.1.1 i b h).trans (le_add_of_nonneg_right ?_)
    exact nsmul_nonneg (hr.1 i b h) _
  · intro i b h
    refine (add_le_of_nonpos_right ?_).trans (hy.2.1.2 i b h)
    exact nsmul_nonpos (hr.2 i b h) _
  · let f := GroupConstrainedIP.Distance.label B.labels.γ
    change f (y + t • d) = _
    rw [map_add,map_nsmul,show f d = 0 from hz,smul_zero,add_zero]
    exact hy.2.2

private def narrowBoxesFromCircuitBound_aux_status : IP.LinearReply n → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded .. => 2

private def narrowBoxesFromCircuitBound_aux_save : IP.LinearReply n → Value
  | .unbounded _ _ d => .pair (.bit true) (.integerVector d)
  | _ => .pair (.bit false) (.bit false)

private def narrowBoxesFromCircuitBound_aux_ok (L : RationalSpace (Fin n)) (B : Box n) (a : IP.LinearReply n)
    (v : IP.Fractions n) :=
  a.Correct (B.Relaxation L) (narrowBoxesFromCircuitBound_aux_cost B).val B.labels.γ ∧
  (narrowBoxesFromCircuitBound_aux_status a ≠ 0 → B.Relaxation L (ratVec ℝ v.val) ∧
    ∀ y, B.Relaxation L y → ratVec ℝ (a.workingCost (narrowBoxesFromCircuitBound_aux_cost B).val) ⬝ᵥ ratVec ℝ v.val ≤
      ratVec ℝ (a.workingCost (narrowBoxesFromCircuitBound_aux_cost B).val) ⬝ᵥ y)

private def narrowBoxesFromCircuitBound_aux_out (B : Box n) (v : IP.Fractions n) (a : IP.LinearReply n) (R : ℕ) : Value :=
  let l := narrowBoxesFromCircuitBound_aux_low B v R
  let u := narrowBoxesFromCircuitBound_aux_high B v R
  if narrowBoxesFromCircuitBound_aux_status a ≠ 0 ∧ l ≤ u then
    .pair (.bit true) (.pair (.pair (.integerVector l) (.integerVector u)) (narrowBoxesFromCircuitBound_aux_save a))
  else .pair (.bit false) (.bit false)

private theorem narrowBoxesFromCircuitBound_aux_near (L : RationalSpace (Fin n)) (B : Box n)
    (c g : ℕ) (hc : ∀ f, Circuit L f → ∀ i, (f i).natAbs ≤ c) (hg : B.labels.m ≤ g)
    (a : IP.LinearReply n) (v : IP.Fractions n) (ha : narrowBoxesFromCircuitBound_aux_ok L B a v) :
    let R := (finrank ℚ L + g - 1) * c
    let l := narrowBoxesFromCircuitBound_aux_low B v R
    let u := narrowBoxesFromCircuitBound_aux_high B v R
    (∃ y, B.Feasible L y) → narrowBoxesFromCircuitBound_aux_status a ≠ 0 ∧ l ≤ u ∧
      ∃ y, (narrowBoxesFromCircuitBound_aux_range B l u).Feasible L y ∧
        (narrowBoxesFromCircuitBound_aux_status a = 1 → B.Correct L (.optimal y)) := by
  intro R l u feas
  have nz : narrowBoxesFromCircuitBound_aux_status a ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := feas
    cases a with
    | infeasible => exact ha.1 _ (narrowBoxesFromCircuitBound_aux_feas L B y hy)
    | optimal | unbounded => simp [narrowBoxesFromCircuitBound_aux_status] at h
  obtain ⟨hv,ho⟩ := ha.2 nz
  let W : Box n := {B with profit := if narrowBoxesFromCircuitBound_aux_status a = 1 then B.profit else 0}
  have e : ratVec ℝ (a.workingCost (narrowBoxesFromCircuitBound_aux_cost B).val) = -(fun i ↦ (W.profit i : ℝ)) := by
    cases a with
    | optimal => exact narrowBoxesFromCircuitBound_aux_neg B
    | infeasible | unbounded => ext; simp [IP.LinearReply.workingCost,W,narrowBoxesFromCircuitBound_aux_status,ratVec]
  have best (z) (hz : W.Relaxation L z) : (fun i ↦ (W.profit i : ℝ)) ⬝ᵥ z ≤
      (fun i ↦ (W.profit i : ℝ)) ⬝ᵥ ratVec ℝ v.val := by
    have h := ho z hz
    rwa [e, neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at h
  obtain ⟨y,hy,near⟩ := narrowBoxesFromCircuitBound_aux_proximity L W c g hc hg feas _ hv best
  have bounds := GroupConstrainedIP.Intervals.rounded (v := v) (R := R) (z := y) near
  have inside := (narrowBoxesFromCircuitBound_aux_clip L B v R y).mpr ⟨hy.1,bounds⟩
  have lo : l ≤ y := fun i ↦ inside.2.1.1 i _ rfl
  have hi : y ≤ u := fun i ↦ inside.2.1.2 i _ rfl
  refine ⟨nz,lo.trans hi,y,inside,fun h ↦ ?_⟩
  simpa [W,h] using hy

private theorem narrowBoxesFromCircuitBound_aux_correct (L : RationalSpace (Fin n)) (B : Box n)
    (c g : ℕ) (hc : ∀ f, Circuit L f → ∀ i, (f i).natAbs ≤ c) (hg : B.labels.m ≤ g)
    (a : IP.LinearReply n) (v : IP.Fractions n) (ha : narrowBoxesFromCircuitBound_aux_ok L B a v) :
    let R := (finrank ℚ L + g - 1) * c
    B.Narrowed L (2 * (finrank ℚ L + g - 1) * c) (narrowBoxesFromCircuitBound_aux_out B v a R) := by
  intro R
  let l := narrowBoxesFromCircuitBound_aux_low B v R
  let u := narrowBoxesFromCircuitBound_aux_high B v R
  have near := narrowBoxesFromCircuitBound_aux_near L B c g hc hg a v ha
  have incl (y) (h : (narrowBoxesFromCircuitBound_aux_range B l u).Feasible L y) : B.Feasible L y :=
    ((narrowBoxesFromCircuitBound_aux_clip L B v R y).mp h).1
  by_cases go : narrowBoxesFromCircuitBound_aux_status a ≠ 0 ∧ l ≤ u
  · have lo (j b) (e : B.lower j = some b) : b ≤ l j := by
      simp [l,narrowBoxesFromCircuitBound_aux_low,e]
    have hi (j b) (e : B.upper j = some b) : u j ≤ b := by
      simp [u,narrowBoxesFromCircuitBound_aux_high,e]
    refine Or.inr ⟨l,u,narrowBoxesFromCircuitBound_aux_save a,ite_eq_left go,go.2,
      ⟨lo,fun j b e ↦ (go.2 j).trans (hi j b e)⟩,
      ⟨fun j b e ↦ (lo j b e).trans (go.2 j),hi⟩,?_,
      ⟨fun ⟨y,h⟩ ↦ ⟨y,incl y h⟩, fun h ↦ (near h).2.2.imp fun _ z ↦ z.1⟩,?_⟩
    · intro i
      have e : 2 * (finrank ℚ L + g - 1) * c = 2 * R := mul_assoc ..
      rw [e, Nat.cast_mul,Nat.cast_ofNat]
      dsimp only [l,u,narrowBoxesFromCircuitBound_aux_low,narrowBoxesFromCircuitBound_aux_high,GroupConstrainedIP.Intervals.left,
        GroupConstrainedIP.Intervals.right]
      exact (sub_le_sub (min_le_left ..) (le_max_left ..)).trans (by linarith)
    · cases a with
      | infeasible => exact (go.1 rfl).elim
      | optimal x =>
        refine Or.inl ⟨rfl,?_⟩
        intro y hy
        have feasible := incl _ hy.1
        obtain ⟨w,hw,ok⟩ := (near ⟨y,feasible⟩).2.2
        exact ⟨feasible,fun z hz ↦ ((ok rfl).2 z hz).trans (hy.2 w hw)⟩
      | unbounded x r d =>
        obtain ⟨hx,_,_,imp,hz⟩ := ha.1
        obtain ⟨hd,hp,hr⟩ := narrowBoxesFromCircuitBound_aux_ray L B _ hx d imp
        exact Or.inr ⟨d,rfl,hd,hz,hp,hr,fun y hy ↦ narrowBoxesFromCircuitBound_aux_unbounded L B d y (incl y hy) hd hp hz hr⟩
  · refine Or.inl ⟨ite_eq_right go,fun y hy ↦ ?_⟩
    have h := near ⟨y,hy⟩
    exact go ⟨h.1,h.2.1⟩

private def narrowBoxesFromCircuitBound_aux_rows : Presentation n r → ℕ
  | .basis _ => n
  | .equations _ => r

private def narrowBoxesFromCircuitBound_aux_matrix (A : Presentation n r) : Matrix (Fin (narrowBoxesFromCircuitBound_aux_rows A)) (Fin n) ℤ :=
  match A with
  | .basis Φ => GroupConstrainedIP.Intervals.residual Φ
  | .equations Q => Q

private theorem narrowBoxesFromCircuitBound_aux_frame (A : Presentation n r) (L : RationalSpace (Fin n)) (h : A.Describes L) :
    GroupConstrainedIP.kernel (narrowBoxesFromCircuitBound_aux_matrix A) = narrowBoxesFromCircuitBound_aux_span L ∧
    n - (overQ (narrowBoxesFromCircuitBound_aux_matrix A)).rank = finrank ℚ L := by
  have e : GroupConstrainedIP.kernel (narrowBoxesFromCircuitBound_aux_matrix A) = narrowBoxesFromCircuitBound_aux_span L := by
    cases A with
    | basis Φ => exact narrowBoxesFromCircuitBound_aux_columns L Φ h
    | equations Q => exact (narrowBoxesFromCircuitBound_aux_kernel Q).trans (congrArg narrowBoxesFromCircuitBound_aux_span h)
  have ker : kernel (narrowBoxesFromCircuitBound_aux_matrix A) = L := by
    ext x
    rw [← (narrowBoxesFromCircuitBound_aux_real L).2.2 x, ← (narrowBoxesFromCircuitBound_aux_real (kernel (narrowBoxesFromCircuitBound_aux_matrix A))).2.2 x]
    change _ ∈ narrowBoxesFromCircuitBound_aux_span (kernel (narrowBoxesFromCircuitBound_aux_matrix A)) ↔ _ ∈ narrowBoxesFromCircuitBound_aux_span L
    rw [← narrowBoxesFromCircuitBound_aux_kernel, e]
  have dim := LinearMap.finrank_range_add_finrank_ker (overQ (narrowBoxesFromCircuitBound_aux_matrix A)).mulVecLin
  rw [← Matrix.rank,finrank_pi,Fintype.card_fin] at dim
  refine ⟨e,?_⟩
  rw [← ker]
  exact Nat.sub_eq_of_eq_add' dim.symm

private theorem narrowBoxesFromCircuitBound_aux_resolve {s : LPSolver} (ok : LPCorrect s)
    (B : Box n) (L : RationalSpace (Fin n)) (M : Matrix (Fin r) (Fin n) ℤ)
    (b : Fin r → ℤ) (eq : ∀ x, region M b x ↔ B.Relaxation L x) :
    ∃ a : IP.LinearReply n, ∃ v : IP.Fractions n,
      GroupConstrainedIP.Intervals.message (narrowBoxesFromCircuitBound_aux_cost B) (reply s M b (narrowBoxesFromCircuitBound_aux_cost B) B.labels.m) =
        .pair a.encode (.fractions v) ∧ narrowBoxesFromCircuitBound_aux_ok L B a v := by
  obtain ⟨a,ha,h⟩ := solveMin ok M b (narrowBoxesFromCircuitBound_aux_cost B) B.labels
  have he : region M b = B.Relaxation L := funext fun x ↦ propext (eq x)
  rw [he] at ha h
  rcases h with ⟨e,rfl⟩ | ⟨v,e,_,hv,hopt⟩
  · refine ⟨_, narrowBoxesFromCircuitBound_aux_cost B, ?_, ha, fun H ↦ (H rfl).elim⟩
    rw [e]
    simp [GroupConstrainedIP.Intervals.message, GroupConstrainedIP.Intervals.status,
      GroupConstrainedIP.Intervals.witness]
  refine ⟨a,v,?_,ha,fun _ ↦ ⟨hv,hopt⟩⟩
  rw [e]
  have ne : Value.fractions v ≠ .bit false := by intro he; cases he
  simp [ne, GroupConstrainedIP.Intervals.message, GroupConstrainedIP.Intervals.status,
    GroupConstrainedIP.Intervals.witness]

section

variable {Ω : Type 1} {F : Env Ω} {n r : Ω → ℕ}
  {A : ∀ i, Presentation (n i) (r i)} {L : ∀ i, RationalSpace (Fin (n i))}
  {B : ∀ i, Box (n i)}

private theorem narrowBoxesFromCircuitBound_aux_build (arg : SP F (fun i ↦ (A i).input)) :
    SP F (fun i ↦ .integerMatrix (narrowBoxesFromCircuitBound_aux_matrix (A i))) := by
  let b := fun i ↦ match A i with
    | .basis _ => true
    | .equations _ => false
  have flag : SP F (fun i ↦ .bit (b i)) := by
    let src := fun i ↦ match A i with
      | .basis Φ => Value.integerMatrix Φ
      | .equations Q => Value.integerMatrix Q
    have h : SP F (fun i ↦ .pair (.bit (b i)) (.pair (.idx (r i)) (src i))) :=
      arg.congr fun i ↦ by simp only [b,src]; cases A i <;> rfl
    exact h.fst
  apply flag.holds.branchOn
  · intro D l
    have ex (i : {i // b i = true}) : ∃ Φ, A i.val = Presentation.basis Φ := by
      have h := i.property
      unfold b at h
      cases e : A i.val with
      | basis Φ => exact ⟨_,rfl⟩
      | equations Q => simp [e] at h
    choose Φ hΦ using ex
    have h : SP D (fun i ↦ .pair (.bit true) (.pair (.idx (r i.val)) (.integerMatrix (Φ i)))) :=
      (arg.pull l).congr fun i ↦ by rw [hΦ]; rfl
    exact (GroupConstrainedIP.Intervals.projection h.snd.snd h.snd.fst).congr fun i ↦
      by rw [hΦ]; rfl
  · intro D l
    have ex (i : {i // ¬ b i = true}) : ∃ Q, A i.val = Presentation.equations Q := by
      have h := i.property
      unfold b at h
      cases e : A i.val with
      | basis Φ => simp [e] at h
      | equations Q => exact ⟨_,rfl⟩
    choose Q hQ using ex
    have h : SP D (fun i ↦ .pair (.bit false) (.pair (.idx (r i.val)) (.integerMatrix (Q i)))) :=
      (arg.pull l).congr fun i ↦ by rw [hQ]; rfl
    exact h.snd.snd.congr fun i ↦ by rw [hQ]; rfl

private theorem narrowBoxesFromCircuitBound_aux_ends {u : ∀ i, Fin (n i) → Option ℤ}
    (flags : SP F (fun i ↦ .vec (n i) fun j ↦ .bit (u i j).isSome))
    (raw : SP F (fun i ↦ .vec (n i) fun j ↦ Box.endpoint (u i j))) :
    SP F (fun i ↦ .ends (u i)) := by
  refine flags.len.vec fun D l j ↦ ?_
  have bit := (flags.pull l).get (i := fun i ↦ i.2) j
  have item := (raw.pull l).get (i := fun i ↦ i.2) j
  refine bit.both (Q := fun _ _ ↦ True) ?_
  apply bit.holds.branchOn
  · intro G k
    have pair : SP G (fun i ↦ .pair (.bit true) (.rat ((u i.1.1 i.1.2).getD 0))) := by
      refine (item.pull k).congr fun i ↦ ?_
      have h := i.2
      cases e : u i.1.1 i.1.2 <;> simp [e,Box.endpoint] at *
    exact pair.snd
  · intro G k
    refine (Run.zeroQ G).congr fun i ↦ ?_
    have h := i.2
    cases e : u i.1.1 i.1.2 <;> simp [e] at *

private theorem narrowBoxesFromCircuitBound_aux_lp {s : LPSolver} (ok : LPCorrect s) (prog : LPProgram.{1} s)
    (desc : ∀ i, (A i).Describes (L i)) (input : SP F (fun i ↦ (B i).problemInput (A i))) :
    ∃ (a : ∀ i, IP.LinearReply (n i)) (v : ∀ i, IP.Fractions (n i)),
      SP F (fun i ↦ .pair (a i).encode (.fractions (v i))) ∧
      SP F (fun i ↦ .idx (finrank ℚ (L i))) ∧ SP F (fun i ↦ .ends (B i).lower) ∧
      SP F (fun i ↦ .ends (B i).upper) ∧ ∀ i, narrowBoxesFromCircuitBound_aux_ok (L i) (B i) (a i) (v i) := by
  unfold Box.problemInput at input
  have sys := narrowBoxesFromCircuitBound_aux_build (A:=A) input.fst
  have f := input.snd.fst
  have box := input.snd.snd
  unfold Box.input at box
  unfold Box.boundMask at f
  have low := narrowBoxesFromCircuitBound_aux_ends (u:= fun i ↦ (B i).lower)
    (f.len.vec fun _ l j ↦ ((f.pull l).get (i:=fun a↦a.2) j).fst) box.snd.fst
  have high := narrowBoxesFromCircuitBound_aux_ends (u:= fun i ↦ (B i).upper)
    (f.len.vec fun _ l j ↦ ((f.pull l).get (i:=fun a↦a.2) j).snd) box.snd.snd.fst
  let Q := fun i ↦ narrowBoxesFromCircuitBound_aux_matrix (A i)
  have matrix : SP F (fun i ↦ .mat (overQ (Q i))) := sys
  have dim : SP F (fun i ↦ .idx (finrank ℚ (L i))) :=
    (box.fst.fst.len.sub matrix.matrixRank).congr fun i ↦ congrArg Value.idx (narrowBoxesFromCircuitBound_aux_frame _ _ (desc i)).2
  have mat : SP F (fun i ↦ .integerMatrix ((factor (B i).y₀ : ℤ) • Q i)) :=
    GroupConstrainedIP.Intervals.scale sys ((factors (v:=fun i ↦ (B i).y₀) box.fst).congr fun _ ↦ by simp)
  have b : SP F (fun i ↦ .integerVector (Q i *ᵥ clearVec (B i).y₀)) := by
    have e (i) : Value.integerVector (Q i *ᵥ clearVec (B i).y₀) =
        .rats (overQ (Q i) *ᵥ intVec ℚ (clearVec (B i).y₀)) :=
      congrArg Value.rats (castVec (Q i) (clearVec (B i).y₀))
    simp only [e]
    exact matrix.mulVec (x := fun i ↦ intVec ℚ (clearVec (B i).y₀)) (clearProgram box.fst)
  have g := GroupConstrainedIP.Intervals.systemCode mat b low high
  have cost : SP F (fun i ↦ .fractions (narrowBoxesFromCircuitBound_aux_cost (B i))) :=
    (negProgram (b:=fun i ↦ (B i).profit) box.snd.snd.snd.fst).both
      (box.fst.fst.len.vector fun V _ _ ↦ (Run.oneQ V).congr fun _ ↦ by simp [narrowBoxesFromCircuitBound_aux_cost,whole])
  have msg := GroupConstrainedIP.Intervals.raw ok prog box.snd.snd.snd.snd.fst.len g.1 g.2 cost
  choose a v eq ha using fun i ↦ narrowBoxesFromCircuitBound_aux_resolve ok (B i) (L i) _ _
    (narrowBoxesFromCircuitBound_aux_system (L i) (B i) _ (narrowBoxesFromCircuitBound_aux_frame _ _ (desc i)).1)
  exact ⟨a,v,msg.congr eq,dim,low,high,ha⟩

private theorem narrowBoxesFromCircuitBound_aux_saveCode {a : ∀ i, IP.LinearReply (n i)}
    (h : SP F (fun i ↦ (a i).encode)) :
    SP F (fun i ↦ .idx (narrowBoxesFromCircuitBound_aux_status (a i))) ∧ SP F (fun i ↦ narrowBoxesFromCircuitBound_aux_save (a i)) := by
  let payload := fun i ↦ match (a i).encode with
    | .pair _ y => y
    | _ => Value.bit false
  have pair : SP F (fun i ↦ .pair (.idx (narrowBoxesFromCircuitBound_aux_status (a i))) (payload i)) :=
    h.congr fun i ↦ by unfold payload; cases a i <;> rfl
  refine ⟨pair.fst,?_⟩
  apply (pair.fst.eq (Run.const F 2)).branchOn
  · intro D l
    have ex (i : {i // narrowBoxesFromCircuitBound_aux_status (a i) = 2}) : ∃ x r d, a i.val = .unbounded x r d := by
      have ht := i.property
      cases e : a i.val <;> simp [e, narrowBoxesFromCircuitBound_aux_status] at *
    choose x r d eq using ex
    have z : SP D (fun i ↦ .pair (.fractions (x i))
        (.pair (.fractions (r i)) (.integerVector (d i)))) :=
      (pair.snd.pull l).congr fun i ↦ by unfold payload; rw [eq]; rfl
    exact ((Run.yes D).both z.snd.snd).congr fun i ↦ by rw [eq]; rfl
  · intro D l
    refine ((Run.no D).both (Run.no D)).congr fun i ↦ ?_
    have ht := i.property
    cases e : a i.val <;> simp [e, narrowBoxesFromCircuitBound_aux_save, narrowBoxesFromCircuitBound_aux_status] at *

private theorem narrowBoxesFromCircuitBound_aux_clipCode {a : ∀ i, IP.LinearReply (n i)} {v : ∀ i, IP.Fractions (n i)}
    {R : Ω → ℕ} (msg : SP F (fun i ↦ .pair (a i).encode (.fractions (v i))))
    (lower : SP F (fun i ↦ .ends (B i).lower)) (upper : SP F (fun i ↦ .ends (B i).upper))
    (rad : SP F (fun i ↦ .rat (R i))) (hs : ∀ i, F.oracle i = silent) :
    ISP F (fun i ↦ narrowBoxesFromCircuitBound_aux_out (B i) (v i) (a i) (R i)) := by
  obtain ⟨tag,save⟩ := narrowBoxesFromCircuitBound_aux_saveCode (a:=a) msg.fst
  have den : SP F (fun i ↦ .heights fun j ↦ ((v i).den j : ℤ)) :=
    msg.snd.snd.congr fun i ↦ by simp [Value.heights]
  have nums : SP F (fun i ↦ .heights (v i).num) := msg.snd.fst
  have q := nums.divArrayPass den hs (fun i j ↦ by exact_mod_cast (v i).pos j)
  refine q.share hs fun D l pair ↦ ?_
  have h : SP D (fun i ↦ .heights (GroupConstrainedIP.Intervals.floor (v i))) := pair.fst
  have low : SP D (fun i ↦ .integerVector (narrowBoxesFromCircuitBound_aux_low (B i) (v i) (R i))) := by
    refine h.len.vector fun V k j ↦ ?_
    have f := ((h.pull k).entry j).subQ (rad.pull (k.trans l))
    have u := ((lower.pull (k.trans l)).get (i:=fun i ↦ i.2) j)
    refine (u.fst.holds.iteQ (f.maxQ u.snd) f).congr fun i ↦ ?_
    cases e : (B i.1).lower i.2 <;> simp [e,narrowBoxesFromCircuitBound_aux_low,GroupConstrainedIP.Intervals.left]
  have high : SP D (fun i ↦ .integerVector (narrowBoxesFromCircuitBound_aux_high (B i) (v i) (R i))) := by
    refine h.len.vector fun V k j ↦ ?_
    have f := ((h.pull k).entry j).addQ (rad.pull (k.trans l))
    have u := ((upper.pull (k.trans l)).get (i:=fun i ↦ i.2) j)
    refine (u.fst.holds.iteQ (f.minQ u.snd) f).congr fun i ↦ ?_
    cases e : (B i.1).upper i.2 <;> simp [e,narrowBoxesFromCircuitBound_aux_high,GroupConstrainedIP.Intervals.right]
  have le := low.len.all (R:=fun i j ↦ narrowBoxesFromCircuitBound_aux_low (B i) (v i) (R i) j ≤ narrowBoxesFromCircuitBound_aux_high (B i) (v i) (R i) j)
    fun _ k j ↦ (((low.pull k).entry j).leQ ((high.pull k).entry j)).iff fun _ ↦ Int.cast_le
  have yes := (Run.yes D).both ((low.both high).both (save.pull l))
  have no := (Run.no D).both (Run.no D)
  have check := ((tag.pull l).eq (Run.zero D)).neg.conj le
  exact ((check.ite yes no).congr fun i ↦ by simp [narrowBoxesFromCircuitBound_aux_out, Pi.le_def]).integer (l.silent hs)

end
end

section

open GroupSFM GroupConstrainedIP.Certificates TrimodularIP.Program

/-- Lemma 2.9 (Narrow boxes from a circuit bound). For each optimum of the
relaxation there is a nearby labeled optimum whenever a labeled optimum exists.
For fixed g, the supplied circuit bound c∞ suffices for the same narrowing
with operation count polynomial in the dimensions and c∞. -/
theorem narrowBoxesFromCircuitBound (g : ℕ) (hg : 1 ≤ g) :
    (∀ {n : ℕ} (L : RationalSpace (Fin n)) (B : Box n) (cInf : ℕ),
      1 ≤ cInf → (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ cInf) → B.labels.m ≤ g →
      (∃ y, B.Correct L (.optimal y)) → ∀ x : Fin n → ℝ, B.Relaxation L x →
      (∀ z, B.Relaxation L z → (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ z ≤
        (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ x) →
      ∃ y, B.Correct L (.optimal y) ∧
        ∀ i, |(y i : ℝ) - x i| ≤ (((finrank ℚ L + g - 1) * cInf : ℕ) : ℝ)) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n r : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n r) (B : Box n) (cInf : ℕ),
      A.Describes L → 1 ≤ cInf → (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ cInf) →
      B.labels.m ≤ g → B.CircuitNarrowing L q d e g cInf A := by
  clear hg
  constructor
  · rintro n L B cInf _ hc hm ⟨y, hy, _⟩
    exact narrowBoxesFromCircuitBound_aux_proximity L B cInf g hc hm ⟨y, hy⟩
  · let Ω := narrowBoxes_aux_data g
    let N := fun i : Ω ↦ i.n + i.r
    let src := fun i : Ω ↦ Value.pair (i.B.problemInput i.A) (.rat i.c)
    have w : Time N (fun i ↦ (src i).words) := WordCost.pair narrowBoxes_aux_words (.const 1)
    let E := make N src w
    have data : SP E src := Run.arg E
    obtain ⟨s,ok,prog⟩ := lpProgram.{1} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
    obtain ⟨a,v,msg,dim,low,high,good⟩ := narrowBoxesFromCircuitBound_aux_lp (Ω:=Ω) (F:=E)
      (n:=fun i ↦ i.n) (r:=fun i ↦ i.r) (A:=fun i ↦ i.A)
      (B:=fun i ↦ i.B) (L:=fun i ↦ i.L) ok prog (fun i ↦ i.desc) data.fst
    have rad : SP E (fun i ↦ .rat (((finrank ℚ i.L + g - 1) * i.c : ℕ) : ℚ)) :=
      (((dim.add (Run.const E g)).sub (Run.one E)).castQ.mulQ data.snd).congr fun i ↦ by simp
    have isp := narrowBoxesFromCircuitBound_aux_clipCode (Ω:=Ω) (F:=E) (n:=fun i ↦ i.n) (B:=fun i ↦ i.B) (a:=a) (v:=v)
      (R:=fun i ↦ (finrank ℚ i.L + g - 1) * i.c) msg low high rad (fun _ ↦ rfl)
    obtain ⟨q,t,h,ht,e,hb⟩ := Seed.Integral.simulated isp
    obtain ⟨d,hd⟩ := ht.bound
    refine ⟨.code q,d,e,?_⟩
    intro n r L A B c desc _ hc hm
    let i : Ω := ⟨n,r,L,A,B,desc,c,hm⟩
    refine ⟨t i,_,.code (h i),(Seed.Integral.noCalls (h i)).1,
      (hd i).trans (Nat.pow_le_pow_left ?_ _),
      hb i (start (src i)).width (le_max_right _ _),
      narrowBoxesFromCircuitBound_aux_correct L B c g hc hm (a i) (v i) (good i)⟩
    change n + r + 2 ≤ n + r + c + 2
    omega

end
end GroupOptimization.DeltaModularIP
end
