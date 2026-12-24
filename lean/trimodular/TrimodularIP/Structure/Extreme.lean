import TrimodularChallenges.Positions
import TrimodularIP.Structure.RayBounds

/-!
# The chart's lattice isomorphism and Lemma 3.2(d)

The identity rows identify the two contents. For the reverse implication
in the ray test, the first subtraction in Paper II's conformal decomposition
produces a nonzero summand with elementary support.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ}

/-- Integral coordinates are recovered by the same selected rows. -/
theorem HasIdentityRows.integral (h : HasIdentityRows D) (j : Fin n) :
    ∃ i, ∀ x : Fin n → ℤ, (D *ᵥ x) i = x j := by
  obtain ⟨i,hi⟩ := h j
  refine ⟨i, fun x ↦ Int.cast_injective (α := ℝ) ?_⟩
  change realVec (D *ᵥ x) i = _
  rw [realVec_mulVec,hi]
  rfl

theorem HasIdentityRows.int_injective (h : HasIdentityRows D) : Injective D.mulVec := by
  intro x y he
  ext j
  obtain ⟨i,hi⟩ := h.integral j
  rw [← hi x, he, hi]

/-- Equip a TU chart with the empty family of loose rows. This allows
the integral decomposition in §8 to be used also at denominator two. -/
theorem HasIdentityRows.empty (h : HasIdentityRows D) (htu : D.IsTotallyUnimodular) :
    RoundingRows D (0 : Matrix Empty (Fin n) ℝ) 0 := by
  refine ⟨h,?_,fun i ↦ nomatch i⟩
  intro f
  let g : Fin n → ι := fun j ↦ (f j).elim id Empty.elim
  have he : ((realMat D).fromRows (0 : Matrix Empty (Fin n) ℝ)).submatrix f id =
      (realMat D).submatrix g id := by
    ext i j
    simp only [submatrix_apply, g]
    cases f i with
    | inl => rfl
    | inr e => exact e.elim
  have de : (((D.submatrix g id).det : ℤ) : ℝ) = ((realMat D).submatrix g id).det :=
    Int.cast_det _
  rw [he,← de]
  have hb : |(D.submatrix g id).det| ≤ 1 := by
    by_cases hg : Injective g
    · exact (Polyhedra.sign_iff_abs_le _).mp (htu n g id hg injective_id)
    rw [Function.Injective] at hg
    push Not at hg
    obtain ⟨i,j,he',hne⟩ := hg
    have he'' : (D.submatrix g id) i = (D.submatrix g id) j := by
      ext l
      simp [he']
    rw [Matrix.det_zero_of_row_eq hne he'']
    simp
  exact_mod_cast hb

variable [Fintype ι]

theorem HasIdentityRows.content (h : HasIdentityRows D) (r : Fin n → ℤ) :
    univ.gcd (fun i ↦ ((D *ᵥ r) i).natAbs) = univ.gcd (fun j ↦ (r j).natAbs) := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro j _
    obtain ⟨i,hi⟩ := h.integral j
    rw [← hi r]
    exact Finset.gcd_dvd (mem_univ i)
  apply Finset.dvd_gcd
  intro i _
  let d := univ.gcd (fun j ↦ (r j).natAbs)
  have hd (j : Fin n) : (d : ℤ) ∣ r j := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Finset.gcd_dvd (mem_univ j)
  have hs : (d : ℤ) ∣ (D *ᵥ r) i := by
    change (d : ℤ) ∣ ∑ j, D i j * r j
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hd j) (D i j)
  simpa using Int.natAbs_dvd_natAbs.mpr hs

theorem positionRay_iff (h : RoundingRows D F γ) :
    PositionRay D r ↔ PrimitiveExtremeRay D r := by
  have hi : HasIdentityRows D := h.identityRows
  constructor
  · intro hr
    have ne := hr.1.elementary.ne
    have hn : r ≠ 0 := by rintro rfl; simp at ne
    refine ⟨hn, (hi.content r).symm.trans hr.1.primitive,hr.nonneg,?_⟩
    intro x y hx hy hs
    have ha : realMat D *ᵥ x + realMat D *ᵥ y = realVec (D *ᵥ r) := by
      rw [← mulVec_add,hs,realVec_mulVec]
    have hl : realMat D *ᵥ x ≤ realVec (D *ᵥ r) :=
      ha ▸ le_add_of_nonneg_right hy
    have sub : support (realMat D *ᵥ x) ⊆ support (realVec (D *ᵥ r)) := by
      intro i hix
      exact ((lt_of_le_of_ne (hx i) (Ne.symm hix)).trans_le (hl i)).ne'
    obtain ⟨t,ht⟩ := hr.1.elementary.line (y := realMat D *ᵥ x) ⟨_,rfl⟩ sub
    refine ⟨t,?_,h.injective ?_⟩
    · obtain ⟨i,hne⟩ := exists_coord ne
      have hp : 0 < realVec (D *ᵥ r) i :=
        lt_of_le_of_ne (by rw [realVec_mulVec]; exact hr.nonneg i) (Ne.symm hne)
      apply (mul_nonneg_iff_of_pos_right hp).mp
      change 0 ≤ (t • realVec (D *ᵥ r)) i
      rw [← ht]
      exact hx i
    · rw [mulVec_smul,← realVec_mulVec,← ht]
  intro hr
  obtain ⟨hne,hg,hpos,hex⟩ := hr
  have pn : realMat D *ᵥ realVec r ≠ 0 := fun e ↦ hne (realVec_eq_zero.mp
    (h.injective (e.trans (mulVec_zero _).symm)))
  have mem : realMat D *ᵥ realVec r ∈ columns D := ⟨_,rfl⟩
  obtain ⟨t,i,ht,hc,hconf,_,_,_,hrest⟩ := peel (stable_columns D) mem pn
  obtain ⟨q,hq⟩ := h.lift hc.elementary.mem
  let x := t.weight • realVec q
  have tx : realMat D *ᵥ x = t.value := by
    unfold x
    rw [mulVec_smul,← realVec_mulVec,hq]
    rfl
  have hx : 0 ≤ realMat D *ᵥ x := by
    rw [tx]
    exact smul_nonneg ht.le (by
      intro j
      change (0 : ℝ) ≤ (t.dir j : ℝ)
      exact_mod_cast nonneg_of_conforms hpos hconf j)
  have hy : 0 ≤ realMat D *ᵥ (realVec r - x) := by
    rw [mulVec_sub,tx]
    intro j
    rcases lt_or_eq_of_le (show 0 ≤ (realMat D *ᵥ realVec r) j from hpos j) with hj|hj
    · exact (mul_nonneg_iff_of_pos_right hj).mp (hrest j).2
    exact ((hrest j).1 hj.symm).ge
  obtain ⟨a,_,ea⟩ := hex x _ hx hy (by abel)
  have va : t.weight • realVec t.dir = a • (realMat D *ᵥ realVec r) := by
    rw [← mulVec_smul,← ea,tx]; rfl
  have an : a ≠ 0 := by
    intro az
    rw [az,zero_smul] at va
    exact smul_ne_zero ht.ne' hc.elementary.ne va
  refine ⟨⟨?_, (hi.content r).trans hg⟩,?_⟩
  · rw [realVec_mulVec]
    apply hc.elementary.of_support mem pn
    intro j hj hj'
    have he := congrFun va j
    simp only [Pi.smul_apply, smul_eq_mul,hj',mul_zero] at he
    exact mul_ne_zero an hj he.symm
  · intro j
    have hj : 0 ≤ realVec (D *ᵥ r) j := by rw [realVec_mulVec]; exact hpos j
    change (0 : ℝ) ≤ ((D *ᵥ r) j : ℝ) at hj
    change (0 : ℤ) ≤ (D *ᵥ r) j
    exact_mod_cast hj

/-- Real decomposition by positive primitive circuits, retaining the
dimension bound from Paper II, Lemma 2.2. -/
theorem decomposePositionReal (h : RoundingRows D F γ) {x : Fin n → ℝ}
    (hx : 0 ≤ realMat D *ᵥ x) :
    ∃ (k : ℕ) (r : Fin k → Fin n → ℤ) (w : Fin k → ℝ),
      k ≤ Module.finrank ℝ (columns D) ∧
      (∀ i, PositionRay D (r i) ∧ 0 < w i) ∧ (∑ i, w i • realVec (r i)) = x := by
  obtain ⟨l,hl⟩ := decomposition (stable_columns D) (x := realMat D *ᵥ x) ⟨_,rfl⟩
  have ht (i : Fin l.length) := hl.terms (l.get i) (l.get_mem i)
  choose r hr using fun i ↦ h.lift (ht i).2.1.elementary.mem
  refine ⟨l.length, r, fun i ↦ (l.get i).weight, hl.bound, fun i ↦ ⟨?_,(ht i).1⟩, ?_⟩
  · unfold PositionRay
    rw [hr]
    exact ⟨(ht i).2.1, nonneg_of_conforms hx (ht i).2.2⟩
  apply h.injective
  rw [mulVec_sum,← hl.sum]
  have hs : total l = ∑ i : Fin l.length, (l.get i).value := by
    have he := congrArg (fun xs ↦ total xs) (List.ofFn_get l)
    simpa only [total,List.map_ofFn,List.sum_ofFn,comp_def] using he.symm
  rw [hs]
  apply sum_congr rfl
  intro i _
  rw [mulVec_smul,← realVec_mulVec,hr]
  rfl

/-- All assertions of Lemma 3.2(d) follow from just the TU and
identity-row conclusions in 3.2(a). -/
theorem chartRays (hi : HasIdentityRows D) (htu : D.IsTotallyUnimodular) :
    ChartRays D := by
  have h := hi.empty htu
  constructor
  · refine ⟨fun r hr ↦ (positionRay_iff h).mpr hr, hi.int_injective.injOn, ?_⟩
    intro q hq
    obtain ⟨r,hr⟩ := h.lift hq.1.elementary.mem
    refine ⟨r,(positionRay_iff h).mp ?_,hr⟩
    unfold PositionRay
    rw [hr]
    exact hq
  · exact fun r hr ↦ ((positionRay_iff h).mpr hr).binary htu
  · intro x hx
    obtain ⟨k,r,w,_,hr,he⟩ := decomposePositionReal h hx
    exact ⟨k,r,w,fun i ↦ ⟨(positionRay_iff h).mp (hr i).1,(hr i).2⟩,he⟩
  · intro x hx
    have hn : 0 ≤ realMat D *ᵥ realVec x := by
      rw [← realVec_mulVec]
      intro j
      change (0 : ℝ) ≤ ((D *ᵥ x) j : ℝ)
      exact_mod_cast hx j
    obtain ⟨s,hs,he⟩ := decomposePositionVector h htu hn
    exact ⟨s,fun r hr ↦ (positionRay_iff h).mp (hs r hr),he⟩

end GroupOptimization.TrimodularIP
