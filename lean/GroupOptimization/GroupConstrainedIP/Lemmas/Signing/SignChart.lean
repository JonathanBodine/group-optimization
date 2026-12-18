import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignBasis

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

theorem Basis.rank (h : Basis A K) : (overQ (A.submatrix id K)).rank = s := by
  rw [rank_eq_finrank_span_cols,finrank_span_eq_card h,Fintype.card_fin]

def Basis.row (h : Basis A K) :=
  Greedy.order (overQ (A.submatrix id K)) ∅ h.rank

def Basis.block (h : Basis A K) := A.submatrix h.row K

def Basis.rows (h : Basis A K) := A.submatrix h.row id

def Basis.table (h : Basis A K) := h.block⁻¹ * h.rows

theorem Basis.invert (h : Basis A K) (ht : TotallyUnimodular A) : IsUnit h.block.det := by
  have hq : LinearIndependent ℚ (overQ h.block).row :=
    (Greedy.order_spec _ _ h.rank).2
  exact unit (ht.submatrix _ _) (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hq)))

theorem Basis.tu (h : Basis A K) (ht : TotallyUnimodular A) : TotallyUnimodular h.table := by
  apply tu_basis_coordinates _ _ _ (h.invert ht)
  have he : h.block.fromCols h.rows = A.submatrix h.row (Sum.elim K id) := by
    ext i (j|j) <;> rfl
  rw [he]
  exact ht.submatrix _ _

theorem Basis.span (h : Basis A K) (hr : (overQ A).rank = s) :
    LinearMap.range (overQ (A.submatrix id K)).mulVecLin = LinearMap.range (overQ A).mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (hr.trans h.rank.symm).le
  rw [range_mulVecLin,range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨K i,rfl⟩

theorem Basis.reconstruct (h : Basis A K) (ht : TotallyUnimodular A)
    (hr : (overQ A).rank = s) : A.submatrix id K * h.table = A := by
  let N := A.submatrix id K
  have inv : overQ h.block⁻¹ * overQ h.block = 1 := by
    rw [overQ,overQ,← Matrix.map_mul,nonsing_inv_mul _ (h.invert ht),Matrix.map_one] <;> simp
  have col (j) : ∃ z, overQ N *ᵥ z = (overQ A).col j := by
    change (overQ A).col j ∈ LinearMap.range (overQ (A.submatrix id K)).mulVecLin
    rw [h.span hr,range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  ext i j
  obtain ⟨z,hz⟩ := col j
  have hs : overQ h.block *ᵥ z = (overQ h.rows).col j := funext fun k ↦ congrFun hz (h.row k)
  have eq : (overQ h.table).col j = z := by
    change (overQ (h.block⁻¹ * h.rows)).col j = _
    rw [overQ,Matrix.map_mul]
    change overQ h.block⁻¹ *ᵥ (overQ h.rows).col j = _
    rw [← hs,mulVec_mulVec,inv,one_mulVec]
  have val : (overQ (N * h.table)).col j = (overQ A).col j := by
    rw [overQ,Matrix.map_mul]
    change overQ N *ᵥ (overQ h.table).col j = _
    rw [eq,hz]
  exact Int.cast_injective (α := ℚ) (congrFun val i)

theorem sameTable (a : TotallyUnimodular A) (b : TotallyUnimodular B) (hab : Agrees A B)
    (ha : Basis A K) (hb : Basis B K) (hr : (overQ A).rank = s) (hr' : (overQ B).rank = s) :
    modTwo ha.table = modTwo hb.table := by
  have aux {m} {T : Mat ℤ m n} (ht : TotallyUnimodular T) (h : Basis T K)
      (hr : (overQ T).rank = s) (x : Vec Binary n) :
      modTwo T *ᵥ (select K *ᵥ (modTwo h.table *ᵥ x) - x) = 0 := by
    rw [mulVec_sub,mulVec_mulVec,← restrict,mulVec_mulVec]
    have he : modTwo (T.submatrix id K) * modTwo h.table = modTwo T := by
      unfold modTwo
      rw [← Matrix.map_mul,h.reconstruct ht hr]
    rw [he,sub_self]
  have hi := mulVec_injective_iff.mpr ((independent_iff (b.submatrix id K)).mp hb)
  have he (x : Vec Binary n) : modTwo ha.table *ᵥ x = modTwo hb.table *ᵥ x := by
    apply hi
    have eq := (hab _).mp (aux a ha hr x)
    have eq' := aux b hb hr' x
    rw [mulVec_sub,mulVec_mulVec,← restrict,sub_eq_zero] at eq eq'
    exact eq.trans eq'.symm
  ext i j
  simpa using congrFun (he (Pi.single j 1)) i

theorem samePattern (a : TotallyUnimodular A) (b : TotallyUnimodular B) (hab : Agrees A B)
    (ha : Basis A K) (hb : Basis B K) (hr : (overQ A).rank = s) (hr' : (overQ B).rank = s) :
    ∀ i j, ha.table i j = 0 ↔ hb.table i j = 0 := by
  intro i j
  have test {T : Mat ℤ s n} (ht : TotallyUnimodular T) : modTwo T i j = 0 ↔ T i j = 0 := by
    obtain ⟨u,hu⟩ := ht.apply i j
    change (T i j : Binary) = 0 ↔ _
    rw [← hu]
    cases u <;> decide
  rw [← test (ha.tu a),← test (hb.tu b),sameTable a b hab ha hb hr hr']

end GroupOptimization.GroupConstrainedIP.Resign
