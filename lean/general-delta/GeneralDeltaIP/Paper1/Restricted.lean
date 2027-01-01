import GeneralDeltaIP.Paper1.Search
import GeneralDeltaIP.FiniteLP.Cert

/-! # The restricted price LP (8.2), including its dummy row -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP

def row (I : Slice) (m : ℕ) (y : I.Point) : I.Site :=
  if I.congruent m y then -I.dev y else 0

def level (I : Slice) (m : ℕ) (y : I.Point) : ℤ :=
  if I.congruent m y then -I.profit y else 0

def face (I : Slice) : Fin (I.J.r + 1) → ℤ := Fin.cons (-1) (0 : I.Site)

def lp (I : Slice) (m : ℕ) (xs : List I.Point) :
    FiniteLP.Problem (Fin (xs.length+1)) (Fin (I.J.r+1)) :=
  ⟨Matrix.of (Fin.cons I.face fun i ↦ Fin.cons (-1) (I.row m (xs.get i))),
    Fin.cons 0 (fun i ↦ I.level m (xs.get i)), I.face⟩

theorem face_dot (q : Fin (I.J.r + 1) → ℚ) : intVec ℚ I.face ⬝ᵥ q = -q 0 := by
  simp [face,intVec,dotProduct,Fin.sum_univ_succ]

theorem dummy (q : Fin (I.J.r + 1) → ℚ) :
    (overQ (I.lp m xs).A *ᵥ q) 0 = -q 0 := by
  change (fun j ↦ (((I.lp m xs).A 0 j) : ℚ)) ⬝ᵥ q = _
  simp only [lp,of_apply,Fin.cons_zero]
  exact face_dot q

theorem rows (q : Fin (I.J.r + 1) → ℚ) (i : Fin xs.length) :
    (overQ (I.lp m xs).A *ᵥ q) i.succ =
      -q 0 + ∑ j : Fin I.J.r, (I.row m (xs.get i) j : ℚ) * q j.succ := by
  change (fun j ↦ (((I.lp m xs).A i.succ j) : ℚ)) ⬝ᵥ q = _
  simp [lp,dotProduct,Fin.sum_univ_succ]

theorem lp_iff (q : Fin (I.J.r + 1) → ℚ) :
    overQ (I.lp m xs).A *ᵥ q ≤ intVec ℚ (I.lp m xs).b ↔ I.restricted m xs q := by
  constructor
  · intro h
    have h0 := h 0
    rw [dummy] at h0
    refine ⟨by simpa [intVec,lp] using h0, fun y hy hc ↦ ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    have he := h i.succ
    rw [rows] at he
    simp only [intVec,lp,Fin.cons_succ,row,level,ite_eq_left hc,Pi.neg_apply,Int.cast_neg,
      neg_mul,Finset.sum_neg_distrib] at he
    unfold affine
    simp_rw [mul_comm (q _)]
    linarith
  · rintro ⟨h0,h⟩ i
    cases i using Fin.cases with
    | zero => rw [dummy]; simpa [intVec,lp]
    | succ j =>
      rw [rows]
      by_cases hc : I.congruent m (xs.get j)
      · have he := h _ (List.get_mem xs j) hc
        unfold affine at he
        simp_rw [mul_comm (q _)] at he
        simp only [intVec,lp,Fin.cons_succ,row,level,ite_eq_left hc,Pi.neg_apply,Int.cast_neg,
          neg_mul,Finset.sum_neg_distrib]
        linarith
      · simp only [intVec,lp,Fin.cons_succ,row,level,ite_eq_right hc]
        simpa

theorem lp_ok (I : Slice) (m : ℕ) (xs : List I.Point) : (I.lp m xs).Ok := by
  constructor
  · let z := xs.toFinset.sup (fun y ↦ (I.profit y).natAbs)
    refine ⟨Fin.cons (z : ℚ) (0 : Fin I.J.r → ℚ), (lp_iff _).mpr ⟨by simp, ?_⟩⟩
    intro y hy _
    have hl : (I.profit y).natAbs ≤ z := le_sup (f := fun x ↦ (I.profit x).natAbs)
      (List.mem_toFinset.mpr hy)
    simp only [affine,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
    exact_mod_cast (show I.profit y ≤ (z : ℤ) by omega)
  intro q hq
  have he : (overQ (I.lp m xs).A *ᵥ q) 0 ≤ 0 := hq 0
  rw [dummy] at he
  exact (face_dot q).trans_le he

theorem read_lp {v : Value} (h : LPReply (I.lp m xs).A (rhs (I.lp m xs).b).val
    (rhs I.face).val v) :
    ∃ (x : Fractions (I.J.r+1)) (y : Fractions (xs.length+1)),
      v = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions x) (.fractions y)) ∧
      I.minimal m xs (price x) := by
  rw [rhs_val, rhs_val] at h
  have ok := lp_ok I m xs
  rcases h with ⟨_,_,hf⟩ | ⟨_,z,_,_,hz,hp⟩ | ⟨x,y,he,pr,nn,du,eq,_⟩
  · exact (noPoint hf ok.1).elim
  · exact (hp.not_ge (ok.2 z.val hz)).elim
  refine ⟨x,y,he,?_⟩
  unfold minimal
  rw [price_val]
  refine ⟨(lp_iff _).mp pr,fun q hq ↦ ?_⟩
  have hle := (lp_iff _).mpr hq
  have hq' : intVec ℚ I.face ⬝ᵥ q ≤ intVec ℚ I.face ⬝ᵥ x.val := by
    rw [eq,← du,mulVec_transpose,← dotProduct_mulVec,dotProduct_comm _ y.val]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (nn i)
  simpa only [face_dot,neg_le_neg_iff] using hq'

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
