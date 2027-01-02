import TrimodularIP.SearchCode.Dual
import TrimodularIP.Algorithm.Thirds
import TrimodularIP.Positive.Padded
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowPivot
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse

/-!
# Lemma 3.2. A computable choice of tight row basis

The physical row labels are retained. In the active matrix loose rows have
zero entries, so none of them can occur in the greedy row basis.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Short
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {x : Query n}

def active (X : UnitBox (Fin m) n) (x : Query n) := Pad.matrix (X.tightMatrix (liftQ x))

theorem active_apply (i : Fin m) (j : Fin n) :
    active X x i j = if X.slack (liftQ x) i = 0 then X.Q i j else
      if X.slack (liftQ x) i = 1 then -X.Q i j else 0 := by
  by_cases ha : X.slack (liftQ x) i = 0
  · simp [active, Pad.matrix, tightMatrix, ha]
  by_cases hb : X.slack (liftQ x) i = 1 <;> simp [active, Pad.matrix, tightMatrix, ha,hb]

theorem rank (hv : X.Vertex (liftQ x)) : (overQ (active X x)).rank = n := by
  apply rank_of_full
  apply mulVec_injective_iff.mp
  intro y z he
  apply mulVec_injective_iff.mpr hv.full
  ext i
  rw [← Pad.same i, ← Pad.same i, ← active, he]

def order (hv : X.Vertex (liftQ x)) := Greedy.order (overQ (active X x)) ∅ (rank hv)
def basis (hv : X.Vertex (liftQ x)) := (active X x).submatrix (order hv) id

theorem det (hv : X.Vertex (liftQ x)) : (basis hv).det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ), Lattice.Inverse.detCast, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ (rank hv)).2

theorem chosen (hv : X.Vertex (liftQ x)) (j : Fin n) :
    X.slack (liftQ x) (order hv j) = 0 ∨ X.slack (liftQ x) (order hv j) = 1 := by
  by_contra hn
  exact det hv (det_eq_zero_of_row_eq_zero j
    fun k ↦ congrFun (Pad.zero hn (X.tightMatrix (liftQ x))) k)

def tightOrder (hv : X.Vertex (liftQ x)) (j : Fin n) : X.Tight (liftQ x) :=
  ⟨order hv j, chosen hv j⟩

theorem basis_eq (hv : X.Vertex (liftQ x)) :
    basis hv = X.basis (liftQ x) (tightOrder hv) := by
  ext i j
  exact congrFun (Pad.tight (tightOrder hv i) _) j

theorem frame (hv : X.Vertex (liftQ x)) (hi : ¬ IntegralPoint (liftQ x))
    (hm : ∀ f : Fin n → Fin m, |(X.Q.submatrix f id).det| ≤ 3) :
    ∃ D u p, X.Frame (liftQ x) (basis hv) D u p := by
  rw [basis_eq]
  exact frame_of_basis (original_bounds hm) hi (by rw [← basis_eq]; exact det hv)

variable {B : Mat ℤ n n} {D : Matrix (X.Tight (liftQ x)) (Fin n) ℤ}
    {u : Vec ℤ n} {p : ℤ}

theorem origin (h : X.Frame (liftQ x) B D u p) :
    overQ B *ᵥ x = intVec ℚ u := by
  ext i
  have e := congrFun h.origin i
  change (realMat B *ᵥ LP.toReal x) i = (u i : ℝ) at e
  rw [LP.cast_mul] at e
  exact Rat.cast_injective (α := ℝ) (e.trans (Rat.cast_intCast _).symm)

theorem positions (h : X.Frame (liftQ x) B D u p) :
    overQ (Pad.matrix D) = overQ (active X x) * (overQ B)⁻¹ := by
  have he : Pad.matrix D * B = active X x := by
    ext i j
    by_cases hi : X.slack (liftQ x) i = 0 ∨ X.slack (liftQ x) i = 1
    · let k : X.Tight (liftQ x) := ⟨i,hi⟩
      have he : realMat (D * B) = realMat (X.tightMatrix (liftQ x)) := by
        rw [realMat_product,h.positions,Matrix.mul_assoc,nonsing_inv_mul _ (det_isUnit h.nonsing),Matrix.mul_one]
      have e := congrArg (fun M ↦ M k j) he
      change (((D * B) k j : ℤ) : ℝ) = _ at e
      rw [active, ← show k.val = i from rfl, Matrix.mul_apply]
      simp only [show Pad.matrix D k.val = D k from Pad.tight _ _,
        show Pad.matrix (X.tightMatrix (liftQ x)) k.val = _ from Pad.tight k _]
      exact Int.cast_injective (α := ℝ) e
    rw [Matrix.mul_apply, Pad.zero hi D,active, Pad.zero hi]
    simp
  have hd : IsUnit (overQ B).det := by
    rw [← Lattice.Inverse.detCast, isUnit_iff_ne_zero]
    exact_mod_cast h.nonsing
  rw [← he, show overQ (Pad.matrix D * B) = overQ (Pad.matrix D) * overQ B by
    ext; simp [overQ, Matrix.mul_apply], Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]

end GroupOptimization.TrimodularIP.UnitBox.Chart
