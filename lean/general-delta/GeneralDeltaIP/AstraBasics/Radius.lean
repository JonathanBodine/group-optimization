import GeneralDeltaIP.AstraBasics.Proximity

/-! # The exact clipping radius, LP reply and saved integral direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.RawBox

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Circuits GroupConstrainedIP.Certificates FiniteBox Intervals

variable {I : RawBox} {g C : ℕ}

abbrev lp (I : RawBox) : Presentation true where
  p := I.convert.r
  n := I.n
  L := I.L
  lower := I.lower
  upper := I.upper
  c := whole (-I.c)
  v := fun i ↦ whole (I.convert.matᵀ i)
  b := I.a

theorem rows (I : RawBox) : (fun i ↦ ratVec ℝ (I.lp.v i).val) = (realMat I.convert.mat).col := by
  funext i
  exact Paper.S1.Local.real_whole _

theorem independent_lp (I : RawBox) : Independent I.lp := by
  intro _
  rw [rows]
  exact (Distance.integer_independent ℚ I.convert.mat).mp I.convert_ok.1

theorem relaxed (I : RawBox) : I.lp.relaxation = I.Relax I.convert.matᵀ := by
  have e : I.lp.space = columns I.convert.mat := by
    change Submodule.span ℝ (Set.range fun i ↦ ratVec ℝ (I.lp.v i).val) = _
    rw [rows, columns, range_mulVecLin]
  funext x
  change (x - ratVec ℝ I.a.val ∈ I.lp.space ∧ _) = _
  rw [e, Relax, transpose_transpose]

theorem improved {x d : Vec ℤ I.n} (hx : I.Feasible x)
    (hd : LinearReply.Improving I.lp.relaxation (ratVec ℝ I.lp.c.val) (intVec ℝ d))
    (hz : evaluate I.L.γ d = 0) : I.Correct (.unbounded x d) := by
  have hf := (feasible_iff I.convert_ok _).mpr hx
  rw [← I.relaxed] at hf
  have he := hd.2 _ hf.1 1 one_pos.le
  rw [one_smul, show intVec ℝ x + intVec ℝ d = intVec ℝ (x+d) by ext; simp [intVec],
    I.relaxed] at he
  have ha := (feasible_iff I.convert_ok (x+d)).mp ⟨he,by
    have h := hx.2.2
    simp only [evaluate,Pi.add_apply,add_smul,Finset.sum_add_distrib] at hz h ⊢
    rw [h,hz,add_zero]⟩
  have hp : 0 < I.c ⬝ᵥ d := by
    have e := hd.1
    rw [← Distance.cast_cost] at e
    change ((evaluate (whole (-I.c)).val d : ℚ) : ℝ) < 0 at e
    rw [price, Rat.cast_neg, neg_lt_zero] at e
    exact_mod_cast e
  refine ⟨hx,⟨?_,⟨?_,?_⟩,hz⟩,fun e ↦ by simp [e] at hp,hp⟩
  · have ht := I.space.sub_mem ha.1 hx.1
    have t : intVec ℚ (x+d) = intVec ℚ x + intVec ℚ d := by ext; simp [intVec]
    simpa [t] using ht
  · intro j a ha
    by_contra! h
    have lt : (d j : ℝ) < 0 := by exact_mod_cast h
    have hy := hf.1.2.1 j a ha
    let s := ((x j : ℝ) - a + 1) / -(d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) (by linarith)
    have hz := (hd.2 _ hf.1 s hs).2.1 j a ha
    have eq : s * -(d j : ℝ) = (x j : ℝ) - a + 1 := div_mul_cancel₀ _ (by linarith)
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  · intro j a ha
    by_contra! h
    have lt : 0 < (d j : ℝ) := by exact_mod_cast h
    have hy := hf.1.2.2 j a ha
    let s := ((a : ℝ) - x j + 1) / (d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) lt.le
    have hz := (hd.2 _ hf.1 s hs).2.2 j a ha
    have eq : s * (d j : ℝ) = (a : ℝ) - x j + 1 := div_mul_cancel₀ _ lt.ne'
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith

def clippedValue (I : RawBox) (R : ℕ) (z : Value) :=
  let v := witness I.lp.c z
  Value.pair (status z) (.pair (.integerVector (left v R)) (.integerVector (right v R)))

theorem limit {v : Fractions I.n} {R : ℕ} (j) :
    right v R j - left v R j ≤ 2 * (R : ℤ) := by simp only [Intervals.right, Intervals.left]; omega

theorem clip_ok {s : LPSolver} (ok : LPCorrect s) (hg : I.L.m ≤ g)
    (hc : I.CircuitBound C) : I.Clipped (I.radius g C)
      (I.clippedValue (I.radius g C) (plan s I.lp)) := by
  let M := pointMatrix I.lp.v I.lp.b
  let b := pointTarget I.lp.v I.lp.b
  have eq : region (system M I.lower I.upper) (rhs b I.lower I.upper) = I.lp.relaxation := by
    funext x
    apply propext
    rw [system_iff, ← viaPoint I.lp I.independent_lp]
    rfl
  obtain ⟨a,hr,post⟩ := solveMin ok (system M I.lower I.upper) (rhs b I.lower I.upper)
    I.lp.c I.L
  change (plan s I.lp = _ ∧ _ ∨ ∃ v, plan s I.lp = _ ∧ _) at post
  rw [eq] at hr
  rcases post with ⟨hz,rfl⟩ | ⟨v,hz,_,hv,hm⟩
  · have bad : I.Correct .infeasible := by
      intro z h
      have f := (feasible_iff I.convert_ok _).mpr h
      rw [← I.relaxed] at f
      exact hr _ f.1
    rw [hz]
    exact ⟨.infeasible,_,_,rfl,limit,⟨fun ⟨z,h⟩ ↦ ⟨z,h.1⟩,
      fun ⟨z,h⟩ ↦ (bad z h).elim⟩,bad⟩
  rw [eq, I.relaxed] at hv
  rw [eq, I.relaxed] at hm
  have h := prox I.convert_ok hg hc _ _ hv hm
  rw [hz]
  refine ⟨a,left v (I.radius g C),right v (I.radius g C),?_,limit,
    ⟨fun ⟨z,hz⟩ ↦ ⟨z,hz.1⟩,?_⟩,?_⟩
  · simp [clippedValue, status, witness, decode_exact,
      show Value.fractions v ≠ .bit false by intro h; cases h]
  · intro hf
    obtain ⟨z,hz,_,hb⟩ := h hf
    exact ⟨z,hz,rounded hb⟩
  · cases a with
    | infeasible => intro z h; exact hr _ (by rw [I.relaxed]; exact ((feasible_iff I.convert_ok _).mpr h).1)
    | unbounded x r d => exact fun z h ↦ improved h hr.2.2.2.1 hr.2.2.2.2
    | optimal x =>
      intro hf
      obtain ⟨z,hz,ho,hb⟩ := h hf
      refine ⟨z,⟨hz,fun y hy ↦ ?_⟩,rounded hb⟩
      have e := ho y hy
      change evaluate (whole (-I.c)).val z ≤ evaluate (whole (-I.c)).val y at e
      rw [price,price,neg_le_neg_iff] at e
      exact_mod_cast e

end GroupOptimization.GeneralDeltaIP.Astra.RawBox
