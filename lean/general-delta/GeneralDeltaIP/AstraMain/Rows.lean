import GeneralDeltaChallenges.AstraMain
import GeneralDeltaChallenges.Paper1
import GeneralDeltaIP.Reading.Lift
import GeneralDeltaIP.Reduction.Structural
import GeneralDeltaIP.Rational.Basic

/-! # Theorem 1.1. The labelled quotient on row values

A single table checks integrality and the label of the preimage. The
homogeneous fibre of the same table handles all improving directions. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Rows

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates GeneralDeltaIP.Lattice TrimodularIP.Short Paper.S1

variable {I : GeneralDeltaIP.Instance} {Δ g : ℕ} (F : Pivot.Data I)
  {L R : Labelling.{0} I.n} (w : Fractions I.n)

def labels (R : Labelling.{0} I.n) : Labelling.{0} I.m :=
  ⟨R.m, R.G, R.add, R.e, fun i ↦ evaluate R.γ (F.P.col i), R.r⟩

def problem (R : Labelling.{0} I.n) : Box :=
  ⟨I.m, I.n, I.A, integers 0, fun _ ↦ none, some ∘ I.b, F.cost (-clearVec w), labels F R⟩

theorem card {n : ℕ} (L : Labelling.{0} n) : Fintype.card L.G = L.m :=
  (Fintype.card_congr L.e.symm).trans (Fintype.card_fin _)

theorem promised (hp : I.Promised Δ) (hg : L.m ≤ g) (hf : F.Valid Δ)
    (hr : QuotientLabelling L F.B R) : (problem F w R).Promised Δ (Δ * g) := by
  refine ⟨(Cap.presents_transpose I.A hp.1).1, ?_, ?_⟩
  · change Cap.AtMost (Cap.rowSpace I.Aᵀ) Δ
    rw [← Cap.atMost_dual_iff, ← equations_eq_dual]
    exact hp.kernel I
  · change R.m ≤ Δ * g
    rw [hr.1]
    apply Nat.mul_le_mul hf.det_le
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simpa [Nat.card_eq_fintype_card, card L] using hg)

theorem within {m : ℕ} (b z : Vec ℤ m) : Within (fun _ ↦ none) (some ∘ b) z ↔ z ≤ b := by
  simp [Within, Pi.le_def]

theorem recedes {m : ℕ} (b z : Vec ℤ m) :
    Recedes (fun _ ↦ none) (some ∘ b) z ↔ z ≤ 0 := by
  simp [Recedes, Pi.le_def]

theorem space (hf : F.Valid Δ) (z : Vec ℤ I.m) :
    intVec ℚ z ∈ Cap.rowSpace I.Aᵀ ↔ F.H *ᵥ z = 0 := by
  rw [equations_iff (C := I.A) hf.presentation, Cap.rowSpace_eq_range, transpose_map,
    transpose_transpose]
  rfl

theorem fibre (hf : F.Valid Δ) {t : L.G} {r : R.G}
    (hr : ∀ u, evaluate R.γ u = r ↔ ∃ x, F.B *ᵥ x = u ∧ evaluate L.γ x = t)
    (b z : Vec ℤ I.m) :
    (intVec ℚ z ∈ Cap.rowSpace I.Aᵀ ∧ z ≤ b ∧ evaluate (labels F R).γ z = r) ↔
    ∃ x, I.A *ᵥ x = z ∧ I.A *ᵥ x ≤ b ∧ evaluate L.γ x = t := by
  have ev : evaluate (labels F R).γ z = evaluate R.γ (F.P *ᵥ z) :=
    F.evaluate_shifted R 0 z
  rw [space F hf, ev]
  change F.H *ᵥ z = 0 ∧ z ≤ b ∧ evaluate R.γ (F.P *ᵥ z) = r ↔ _
  rw [hr]
  constructor
  · rintro ⟨hz, hb, x, hx, ht⟩
    have h := F.lift hf hz hx
    exact ⟨x, h, h.symm ▸ hb, ht⟩
  rintro ⟨x, rfl, hx, ht⟩
  exact ⟨equations_mulVec (C := I.A) hf.presentation x, hx, x,
    by rw [mulVec_mulVec, hf.product], ht⟩

theorem feasible (hf : F.Valid Δ) (hr : QuotientLabelling L F.B R) (z : Vec ℤ I.m) :
    (problem F w R).Feasible z ↔
    ∃ x, I.A *ᵥ x = z ∧ I.A *ᵥ x ≤ I.b ∧ evaluate L.γ x = L.r := by
  have e : (integers (0 : Vec ℤ I.m)).val = 0 := by ext; simp [integers, Fractions.val]
  unfold Box.Feasible
  change intVec ℚ z - (integers (0 : Vec ℤ I.m)).val ∈ Cap.rowSpace I.Aᵀ ∧
    Within (fun _ ↦ none) (some ∘ I.b) z ∧ evaluate (labels F R).γ z = R.r ↔ _
  rw [e, sub_zero, within]
  exact fibre F hf hr.2.2.2 I.b z

theorem direction (hf : F.Valid Δ) (hr : QuotientLabelling L F.B R) (z : Vec ℤ I.m) :
    (problem F w R).Direction z ↔
    ∃ d, I.A *ᵥ d = z ∧ I.A *ᵥ d ≤ 0 ∧ evaluate L.γ d = 0 := by
  change intVec ℚ z ∈ Cap.rowSpace I.Aᵀ ∧ Recedes (fun _ ↦ none) (some ∘ I.b) z ∧
    evaluate (labels F R).γ z = (0 : R.G) ↔ _
  rw [recedes]
  exact fibre F hf hr.2.2.1 0 z

theorem profit (hf : F.Valid Δ) (R : Labelling.{0} I.n) (x : Vec ℤ I.n) :
    (((problem F w R).c ⬝ᵥ I.A *ᵥ x : ℤ) : ℚ) =
      -((F.B.det.natAbs : ℚ) * factor w * evaluate w.val x) := by
  change ((F.cost (-clearVec w) ⬝ᵥ I.A *ᵥ x : ℤ) : ℚ) = _
  rw [Pivot.Data.cost, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← hf.product,
    IP.Lattice.numerator_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    neg_dotProduct, Int.cast_mul, Int.cast_neg, Program.cleared_value, Int.cast_natCast,
    mul_neg, mul_assoc]

def restore : Answer I.m → Answer I.n
  | .infeasible => .infeasible
  | .optimal y => .optimal (F.decode y)
  | .unbounded y z => .unbounded (F.decode y) (F.decode z)

theorem correct (hf : F.Valid Δ) (hr : QuotientLabelling L F.B R) (a : Answer I.m)
    (ha : (problem F w R).Correct a) :
    RowAnswer L w I.A (fun _ ↦ none) (some ∘ I.b) (restore F a) := by
  have hp : 0 < (F.B.det.natAbs : ℚ) * factor w :=
    mul_pos (by exact_mod_cast Int.natAbs_pos.mpr hf.nonsingular) (posQ w)
  have f := feasible F w hf hr
  cases a with
  | infeasible =>
    rintro x ⟨hx, hx'⟩
    exact ha _ ((f _).mpr ⟨x, rfl, (within _ _).mp hx, hx'⟩)
  | optimal y =>
    obtain ⟨x, rfl, hx, hx'⟩ := (f _).mp ha.1
    rw [restore, F.decode_mulVec hf]
    refine ⟨⟨(within _ _).mpr hx, hx'⟩, fun z hz ↦ ?_⟩
    have h := ha.2 _ ((f _).mpr ⟨z, rfl, (within _ _).mp hz.1, hz.2⟩)
    erw [← Int.cast_le (R := ℚ), profit F w hf, profit F w hf, neg_le_neg_iff,
      mul_le_mul_iff_right₀ hp] at h
    exact h
  | unbounded y z =>
    obtain ⟨x, rfl, hx, hx'⟩ := (f _).mp ha.1
    obtain ⟨d, rfl, hd, hd'⟩ := (direction F w hf hr _).mp ha.2.1
    rw [restore, F.decode_mulVec hf, F.decode_mulVec hf]
    have h := ha.2.2.2
    erw [← Int.cast_lt (R := ℚ), Int.cast_zero, profit F w hf, neg_pos,
      ← not_le, mul_nonneg_iff_of_pos_left hp, not_le] at h
    exact ⟨⟨(within _ _).mpr hx, hx'⟩, ⟨(recedes _ _).mpr hd, hd'⟩, h⟩

end GroupOptimization.GeneralDeltaIP.Astra.Rows
