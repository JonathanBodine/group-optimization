import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowFinish
import Challenges.GroupConstrainedIP.Lemmas.TreeData

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

def modTwo (A : Mat ℤ p n) := A.map (Int.castRingHom Binary)

def Agrees (A : Mat ℤ p n) (B : Mat ℤ r n) :=
  ∀ x, modTwo A *ᵥ x = 0 ↔ modTwo B *ᵥ x = 0

theorem unit {C : Mat ℤ n n} (ht : TotallyUnimodular C) (h : (overQ C).det ≠ 0) :
    IsUnit C.det := by
  have hn : C.det ≠ 0 := fun e ↦ h ((Int.cast_det C).symm.trans (by rw [e,Int.cast_zero]))
  obtain ⟨z,hz⟩ := (isTotallyUnimodular_iff_fintype _).mp ht (Fin n) id id
  rw [Matrix.submatrix_id_id] at hz
  rw [← hz] at hn ⊢
  cases z <;> simp at hn ⊢

theorem independent_iff (ht : TotallyUnimodular A) :
    LinearIndependent ℚ (overQ A).col ↔ LinearIndependent Binary (modTwo A).col := by
  rw [MinorBounds.independent_iff_square,MinorBounds.independent_iff_square]
  apply exists_congr
  intro f
  let C := A.submatrix f id
  change (overQ C).det ≠ 0 ↔ (modTwo C).det ≠ 0
  constructor
  · intro h
    have hu := (unit (ht.submatrix f id) h).map (Int.castRingHom Binary)
    rw [RingHom.map_det] at hu
    exact hu.ne_zero
  intro h e
  have hz : C.det = 0 := Int.cast_eq_zero.mp ((Int.cast_det C).trans e)
  exact h (((Int.castRingHom Binary).map_det C).symm.trans (by rw [hz,map_zero]))

def Basis (A : Mat ℤ p n) (K : Fin s → Fin n) :=
  LinearIndependent ℚ (overQ (A.submatrix id K)).col

def indices (A : Mat ℤ p n) :=
  Greedy.order (overQ A)ᵀ ∅ (Matrix.rank_transpose (overQ A))

theorem indices_basis (A : Mat ℤ p n) : Basis A (indices A) :=
  (Greedy.order_spec _ ∅ (Matrix.rank_transpose (overQ A))).2

def select (K : Fin s → Fin n) : Mat Binary n s :=
  (1 : Mat Binary n n).submatrix id K

theorem restrict (A : Mat ℤ p n) (K : Fin s → Fin n) :
    modTwo (A.submatrix id K) = modTwo A * select K := by
  ext i j
  simp [modTwo,select,Matrix.mul_apply,Matrix.one_apply]

theorem transfer (a : TotallyUnimodular A) (b : TotallyUnimodular B)
    (hab : Agrees A B) (hk : Basis A K) : Basis B K := by
  unfold Basis at *
  rw [independent_iff (a.submatrix id K),← mulVec_injective_iff,restrict] at hk
  rw [independent_iff (b.submatrix id K),← mulVec_injective_iff,restrict]
  intro x y h
  apply hk
  rw [← sub_eq_zero,← mulVec_sub,← mulVec_mulVec,hab,mulVec_mulVec,mulVec_sub,h,sub_self]

theorem basis_le (h : Basis A K) : s ≤ (overQ A).rank := by
  have he : (overQ (A.submatrix id K)).rank = s := by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card h,Fintype.card_fin]
  exact he.symm.trans_le (rank_submatrix_le (overQ A) id K)

theorem rank_eq (a : TotallyUnimodular A) (b : TotallyUnimodular B) (hab : Agrees A B) :
    (overQ A).rank = (overQ B).rank :=
  le_antisymm (basis_le (transfer a b hab (indices_basis A)))
    (basis_le (transfer b a (fun x ↦ (hab x).symm) (indices_basis B)))

end GroupOptimization.GroupConstrainedIP.Resign
