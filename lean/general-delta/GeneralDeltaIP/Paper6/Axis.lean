import GeneralDeltaIP.Paper6.Ratio
import GeneralDeltaIP.Pivot.Basis

/-! # Pivot directions adapted to all vanishing image coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP Finset GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n Δ : ℕ} {A : Mat ℤ m n}

def zeros (A : Mat ℤ m n) (u : Vec ℤ n) : Finset (Fin m) :=
  univ.filter fun i ↦ (A *ᵥ u) i = 0

variable (a : (overQ A).rank = n) (u : Vec ℤ n)

def rows := Greedy.order (overQ A) (zeros A u) a

def square := A.submatrix (rows a u) id

theorem nonsingular : (square a u).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ), IP.Lattice.Inverse.detCast, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ a).2

theorem active (h : A *ᵥ u ≠ 0) : ∃ j, (square a u *ᵥ u) j ≠ 0 := by
  by_contra! hv
  have e : square a u *ᵥ u = 0 := funext hv
  have q := congrArg (fun x ↦ IP.Lattice.numerator (square a u) *ᵥ x) e
  simp only [mulVec_mulVec,IP.Lattice.numerator_mul,smul_mulVec,one_mulVec,mulVec_zero] at q
  have ne : ((square a u).det.natAbs : ℤ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (nonsingular a u)
  exact h (by rw [(smul_eq_zero.mp q).resolve_left ne,mulVec_zero])

def dir (j : Fin n) : Vec ℤ n := (IP.Lattice.numerator (square a u)).col j

theorem basic (j k : Fin n) : (A *ᵥ dir a u j) (rows a u k) =
    if k = j then ((square a u).det.natAbs : ℤ) else 0 := by
  let B := square a u
  have p : B * IP.Lattice.numerator B = (B.det.natAbs : ℤ) • (1 : Mat ℤ n n) := by
    rw [IP.Lattice.numerator, Matrix.mul_smul, mul_adjugate, smul_smul, Int.sign_mul_self]
  change (B * IP.Lattice.numerator B) k j = _
  rw [p,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp [B]

theorem dirBound (cap : ∀ f : Fin n → Fin m, (A.submatrix f id).det.natAbs ≤ Δ)
    (j : Fin n) (i : Fin m) : ((A *ᵥ dir a u j) i).natAbs ≤ Δ := by
  change (Affine.numerator A (rows a u) i j).natAbs ≤ Δ
  rw [Affine.entry_minor,Int.natAbs_mul,← square,
    Int.natAbs_sign_of_ne_zero (nonsingular a u),one_mul]
  exact cap _

theorem dirOn (j : Fin n) (hj : (square a u *ᵥ u) j ≠ 0) :
    On (A *ᵥ dir a u j) (A *ᵥ u) := by
  let V : Submodule ℚ (Vec ℚ n) :=
    { carrier := {v | v ⬝ᵥ intVec ℚ (dir a u j) = 0}
      add_mem' := fun {x y} h k ↦ by
        change (x+y) ⬝ᵥ _ = 0
        rw [add_dotProduct,h,k,add_zero]
      zero_mem' := zero_dotProduct _
      smul_mem' := fun c x hx ↦ by
        change (c • x) ⬝ᵥ _ = 0
        rw [smul_dotProduct,hx, smul_zero] }
  have cast (i : Fin m) : overQ A i ∈ V ↔ (A *ᵥ dir a u j) i = 0 := by
    change overQ A i ⬝ᵥ intVec ℚ (dir a u j) = 0 ↔ _
    simp only [Matrix.mulVec, dotProduct, intVec, overQ,Matrix.map_apply,Int.coe_castRingHom]
    norm_cast
  have le : Greedy.span (overQ A) (zeros A u) ≤ V := by
    rw [← (Greedy.basis_spec _ _).2.2]
    apply Greedy.span_le
    intro i hi
    have member := (Greedy.extend_spec (overQ A) (zeros A u)).1 hi
    obtain ⟨k,rfl⟩ := (show i ∈ Set.range (rows a u) from by
      rw [rows,(Greedy.order_spec _ _ a).1]
      exact member)
    have ne : k ≠ j := by
      rintro rfl
      exact hj (mem_filter.mp ((Greedy.basis_spec _ _).1 hi)).2
    exact (cast _).mpr (by rw [basic,ite_eq_right ne])
  intro i hi
  exact (cast i).mp (le (Greedy.subset_span _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))

def axis (h : A *ᵥ u ≠ 0) : Vec ℤ n :=
  let j := pick (active a u h)
  if 0 < (square a u *ᵥ u) j then dir a u j else -dir a u j

theorem axisHit (h : A *ᵥ u ≠ 0) : ∃ i, Hits (A *ᵥ u) (A *ᵥ axis a u h) i := by
  let j := pick (active a u h)
  have ne := pick_spec (active a u h)
  have d : 0 < ((square a u).det.natAbs : ℤ) := by
    exact_mod_cast Int.natAbs_pos.mpr (nonsingular a u)
  refine ⟨rows a u j,?_⟩
  change 0 < (square a u *ᵥ u) j * (A *ᵥ axis a u h) (rows a u j)
  rw [axis]
  split
  · rename_i hpos
    rw [basic,ite_eq_left rfl]
    exact mul_pos hpos d
  rename_i neg
  rw [mulVec_neg,Pi.neg_apply,basic,ite_eq_left rfl]
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt neg) ne) (neg_lt_zero.mpr d)

theorem axisOn (h : A *ᵥ u ≠ 0) : On (A *ᵥ axis a u h) (A *ᵥ u) := by
  have t := dirOn a u _ (pick_spec (active a u h))
  rw [axis]
  split
  · exact t
  intro i hi
  rw [mulVec_neg,Pi.neg_apply,t _ hi,neg_zero]

theorem axisBound (cap : ∀ f : Fin n → Fin m, (A.submatrix f id).det.natAbs ≤ Δ)
    (h : A *ᵥ u ≠ 0) (i : Fin m) : ((A *ᵥ axis a u h) i).natAbs ≤ Δ := by
  rw [axis]
  split
  · exact dirBound a u cap _ _
  rw [mulVec_neg,Pi.neg_apply,Int.natAbs_neg]
  exact dirBound a u cap _ _

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
