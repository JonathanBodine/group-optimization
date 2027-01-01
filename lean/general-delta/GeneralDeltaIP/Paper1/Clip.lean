import GeneralDeltaIP.Paper1.Local
import GeneralDeltaIP.Lattice.Replicate

/-! # Intersect, shift and recover a labelled integer box -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates


namespace Local

structure Cut (J : Center.Data) (D : ℕ) where
  a : LinearReply J.n
  l : Vec ℤ J.n
  u : Vec ℤ J.n
  valid : a.Correct (model J).relaxation J.c.val J.L.γ
  keeps : (model J).Preserves D (a.workingCost J.c.val) l u

namespace Cut

variable {D : ℕ} {J : Center.Data} (F : Cut J D)

def input : Value :=
  .pair F.a.encode (.pair (.integerVector F.l) (.integerVector F.u))

def low (b : Option ℤ) (z : ℤ) := if b.isSome then max z (b.getD 0) else z
def high (b : Option ℤ) (z : ℤ) := if b.isSome then min z (b.getD 0) else z

def lo : Vec ℤ J.n := fun j ↦ low (J.sys.lower j) (F.l j)
def hi : Vec ℤ J.n := fun j ↦ high (J.sys.upper j) (F.u j)
def widths (j : Fin J.n) := (F.hi j - F.lo j).toNat

theorem width_le (j : Fin J.n) : F.widths j ≤ 2 * J.n * J.L.m * D := by
  rw [widths, Int.toNat_le]
  push_cast
  refine le_trans (sub_le_sub ?_ ?_) (F.keeps.1 j)
  · unfold hi high; split; exact min_le_left ..; exact le_rfl
  · unfold lo low; split; exact le_max_left ..; exact le_rfl

theorem interval (x : Vec ℤ J.n) :
    (F.lo ≤ x ∧ x ≤ F.hi) ↔ (Within J.sys.lower J.sys.upper x ∧ F.l ≤ x ∧ x ≤ F.u) := by
  have low_eq (i : Fin J.n) : F.lo i ≤ x i ↔
      (∀ b, J.sys.lower i = some b → b ≤ x i) ∧ F.l i ≤ x i := by
    cases e : J.sys.lower i <;> simp [lo, low, e, max_le_iff, and_comm]
  have high_eq (i : Fin J.n) : x i ≤ F.hi i ↔
      (∀ b, J.sys.upper i = some b → x i ≤ b) ∧ x i ≤ F.u i := by
    cases e : J.sys.upper i <;> simp [hi, high, e, le_min_iff, and_comm]
  simp only [Pi.le_def, low_eq, high_eq, forall_and, Within]
  tauto

theorem empty (he : ¬ F.lo ≤ F.hi) : J.problem.Correct .infeasible := by
  intro x hx
  obtain ⟨y,hy,hl,hu⟩ := F.keeps.2.1.mpr ⟨x, (feasible J x).mpr hx⟩
  obtain ⟨l,r⟩ := (F.interval y).mpr ⟨((feasible J y).mp hy).1.2,hl,hu⟩
  exact he (l.trans r)

def shift (L : Labelling.{0} J.n) : Labelling.{0} J.n :=
  ⟨L.m, L.G, L.add, L.e, L.γ, L.r - evaluate L.γ F.lo⟩

/-- The finite problem may keep the genuine cost even in the saved-ray case.
There it is only the feasibility of the returned base point that matters. -/
def query : Center.Data where
  p := J.p
  n := J.n
  L := F.shift J.L
  sys := ⟨J.sys.T, J.sys.b - J.sys.T *ᵥ F.lo, fun _ ↦ some 0,
    fun j ↦ some (F.hi j - F.lo j)⟩
  c := whole (clearVec J.c)

theorem window (le : F.lo ≤ F.hi) : Lattice.Bits.Window F.query F.widths := by
  refine ⟨fun _ ↦ rfl, fun j ↦ ?_⟩
  change some (F.hi j - F.lo j) = some ((F.hi j - F.lo j).toNat : ℤ)
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (le j))]

theorem translate (x : Vec ℤ J.n) :
    F.query.problem.Feasible (x - F.lo) ↔ (model J).restricted F.l F.u x := by
  have eval : evaluate J.L.γ (x - F.lo) = evaluate J.L.γ x - evaluate J.L.γ F.lo := by
    simp [evaluate, add_zsmul, Finset.sum_add_distrib, sub_eq_add_neg]
  have box : Within F.query.sys.lower F.query.sys.upper (x - F.lo) ↔ F.lo ≤ x ∧ x ≤ F.hi := by
    simp [query, Within, Pi.le_def]
  change ((J.sys.T *ᵥ (x - F.lo) = J.sys.b - J.sys.T *ᵥ F.lo ∧
    Within F.query.sys.lower F.query.sys.upper (x - F.lo)) ∧
    evaluate J.L.γ (x - F.lo) = J.L.r - evaluate J.L.γ F.lo) ↔ _
  rw [mulVec_sub, sub_left_inj, eval, sub_left_inj, box, interval,
    FiniteBox.Presentation.restricted, feasible]
  change _ ↔ ((J.sys.T *ᵥ x = J.sys.b ∧ Within J.sys.lower J.sys.upper x) ∧
    evaluate J.L.γ x = J.L.r) ∧ _
  tauto

theorem price (x : Vec ℤ J.n) : evaluate F.query.c.val (x - F.lo) =
    (factor J.c : ℚ) * (evaluate J.c.val x - evaluate J.c.val F.lo) := by
  change evaluate (whole (clearVec J.c)).val _ = _
  rw [whole_val, cleared, evaluate_eq_dot, evaluate_eq_dot, evaluate_eq_dot, smul_dotProduct]
  rw [show (fun j ↦ (((x - F.lo) j : ℤ) : ℚ)) = intVec ℚ x - intVec ℚ F.lo by
    ext; simp [intVec], dotProduct_sub]
  rfl

def finish (a : LinearReply J.n) (l : Vec ℤ J.n) : Answer J.n → Answer J.n
  | .infeasible => .infeasible
  | .optimal y | .unbounded y _ =>
    match a with
    | .unbounded _ _ d => .unbounded (y + l) d
    | _ => .optimal (y + l)

theorem restore (z : Answer J.n) (hz : F.query.problem.Correct z) :
    J.problem.Correct (finish F.a F.lo z) := by
  cases z with
  | infeasible =>
    intro x hx
    obtain ⟨y,hy⟩ := F.keeps.2.1.mpr ⟨x, (feasible J x).mpr hx⟩
    exact hz _ ((F.translate y).mpr hy)
  | unbounded x d =>
    have dz : d = 0 := funext fun j ↦ le_antisymm (hz.2.1.1.2.2 j _ rfl)
      (hz.2.1.1.2.1 j _ rfl)
    have e : evaluate (whole (clearVec J.c)).val d < 0 := hz.2.2
    rw [dz] at e
    simp [evaluate] at e
  | optimal y =>
    have hy := (F.translate (y + F.lo)).mp (by rw [add_sub_cancel_right]; exact hz.1)
    have hf := (feasible J _).mp hy.1
    have va := F.valid
    have opt := F.keeps.2.2 ⟨_,hy.1⟩
    cases ha : F.a with
    | infeasible =>
      rw [ha] at va
      exact (va _ hy.1.1).elim
    | unbounded _ _ d =>
      rw [ha] at va
      obtain ⟨hd,lt⟩ := ray hy.1 va.2.2.2.1
      exact ⟨hf, ⟨hd,va.2.2.2.2⟩, lt⟩
    | optimal _ =>
      rw [ha] at opt
      obtain ⟨w,hw,best⟩ := opt
      have e : evaluate F.query.c.val (y + F.lo - F.lo) ≤ evaluate F.query.c.val (w - F.lo) := by
        rw [add_sub_cancel_right]
        exact hz.2 _ ((F.translate w).mpr hw)
      rw [price, price, mul_le_mul_iff_right₀ (posQ J.c), sub_le_sub_iff_right] at e
      exact ⟨hf, fun x hx ↦ e.trans (best x ((feasible J x).mpr hx))⟩

end Cut
end Local

end GroupOptimization.GeneralDeltaIP.Paper.S1
