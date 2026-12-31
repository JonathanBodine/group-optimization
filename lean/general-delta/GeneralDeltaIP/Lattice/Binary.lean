import GeneralDeltaIP.Lattice.Box
import GeneralDeltaIP.Lattice.Replicate

/-!
# Binary reduction of a clipped image lattice

Combine the exact group test and the positive cost scaling with the pinned
replication. A single Paper II query suffices at the mathematical level.
All claims below start with a nonempty coordinate box, which need not meet
the image lattice.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix GroupSFM

variable {k m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ}

/-- The natural widths used for the pinned replication. -/
def width (ℓ u : Fin m → ℤ) (i : Fin m) : ℕ := (u i - ℓ i).toNat

theorem width_eq {ℓ u : Fin m → ℤ} (h : ℓ ≤ u) (i : Fin m) :
    (width ℓ u i : ℤ) = u i - ℓ i := Int.toNat_of_nonneg (sub_nonneg.mpr (h i))

namespace Factorization

variable (F : Factorization C) (H : Matrix (Fin k) (Fin m) ℤ) (R : Labelling.{0} n)
  (ℓ u : Fin m → ℤ) (f : Fin n → ℤ)

/-- The repeated equation matrix, demand, group, target, pins and objective
are all represented by the ordinary Paper II integer-machine input data. -/
def binary : Center.Data :=
  Bits.replicate (F.box H R ℓ u f) (width ℓ u)

theorem binary_matrix :
    (F.binary H R ℓ u f).sys.T = H.submatrix id (Bits.label (width ℓ u)) := rfl

theorem binary_size {W : ℕ} (hw : ∀ i, u i - ℓ i ≤ W) (hr : IsTable F.J R) :
    (F.binary H R ℓ u f).size ≤ k + m * max 1 W + Cap.content Cᵀ := by
  change k + Bits.total (width ℓ u) + (F.shifted R ℓ).m ≤ _
  rw [F.shifted_order hr]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (Bits.total_le (fun i ↦
    Int.toNat_le.mpr (hw i)))) le_rfl

theorem window (h : ℓ ≤ u) : Bits.Window (F.box H R ℓ u f) (width ℓ u) := by
  refine ⟨fun _ ↦ rfl, fun i ↦ ?_⟩
  exact congrArg some (width_eq h i).symm

/-- Integer decoder on flat bit vectors supplied by the query. -/
def decodeBits (ℓ u : Fin m → ℤ) (y : Fin (Bits.total (width ℓ u)) → ℤ) : Fin n → ℤ :=
  F.decode (ℓ + Bits.collect (width ℓ u) y)

variable {H R ℓ u}

theorem binary_feasible_iff (hr : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (h : ℓ ≤ u) (y : Fin (Bits.total (width ℓ u)) → ℤ) :
    (F.binary H R ℓ u f).problem.Feasible y ↔
      Bits.Allowed (w := width ℓ u) (y ∘ (Bits.enumerate (width ℓ u)).symm) ∧
      ∃! v : Fin n → ℤ, C *ᵥ v = ℓ + Bits.collect (width ℓ u) y := by
  refine (Bits.feasible_iff (F.window H R ℓ u f h) y).trans ?_
  have he := F.box_feasible_iff ℓ u f hr hH (Bits.collect (width ℓ u) y)
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, (he.mp hb).2.2⟩, ?_⟩
  rintro ⟨ha, hv⟩
  refine ⟨ha, he.mpr ⟨fun i ↦ (Bits.count_bounds ha i).1, fun i ↦ ?_, hv⟩⟩
  exact (Bits.count_bounds ha i).2.trans_eq (width_eq h i)

theorem binary_cost {y : Fin (Bits.total (width ℓ u)) → ℤ} {v : Fin n → ℤ}
    (H : Matrix (Fin k) (Fin m) ℤ) (R : Labelling.{0} n)
    (hv : C *ᵥ v = ℓ + Bits.collect (width ℓ u) y) :
    IP.evaluate (F.binary H R ℓ u f).problem.c y =
      ((F.cost f ⬝ᵥ ℓ : ℤ) : ℚ) - (Cap.content Cᵀ : ℚ) * ((f ⬝ᵥ v : ℤ) : ℚ) := by
  refine (Bits.cost_replicate (F.box H R ℓ u f) (width ℓ u) y).trans ?_
  refine (F.box_cost H R ℓ u f (Bits.collect (width ℓ u) y)).trans ?_
  rw [← Int.cast_natCast,
    ← Int.cast_mul, ← F.cost_shift ℓ f hv, Int.cast_add, sub_add_cancel_left]

/-- All statuses of the boxed maximization, given correctness of the binary
answer. In particular no unbounded answer can pass this check. -/
theorem binary_correct (hr : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (h : ℓ ≤ u) (a : IP.Answer (Bits.total (width ℓ u)))
    (ha : (F.binary H R ℓ u f).problem.Correct a) :
    match a with
    | .infeasible => ∀ v : Fin n → ℤ, ¬ (ℓ ≤ C *ᵥ v ∧ C *ᵥ v ≤ u)
    | .optimal y =>
      let v := F.decodeBits ℓ u y
      (ℓ ≤ C *ᵥ v ∧ C *ᵥ v ≤ u) ∧
        ∀ w : Fin n → ℤ, ℓ ≤ C *ᵥ w ∧ C *ᵥ w ≤ u → f ⬝ᵥ w ≤ f ⬝ᵥ v
    | .unbounded _ _ => False := by
  have hb := Bits.correct_recover (F.window H R ℓ u f h) a ha
  cases a with
  | infeasible => exact (F.box_infeasible_iff ℓ u f hr hH).mp hb
  | optimal y => exact F.box_optimal ℓ u f hr hH hb
  | unbounded x d => exact F.box_not_unbounded H R ℓ u f _ _ hb

end Factorization

end GroupOptimization.GeneralDeltaIP.Lattice
