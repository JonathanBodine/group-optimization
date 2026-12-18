import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data
import GroupOptimization.TU.NetworkMatrices
noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Traces
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine StarRefinement Assembly Signed Circuits
open scoped Classical

variable {I J K R : Type} [Fintype J] [Fintype K] [CommRing R]

def castM (R : Type) [CommRing R] (M : Matrix I J ℤ) := M.map (Int.castRingHom R)

def reduce (r : I) (a : I → ℤ) (N : Matrix I K ℤ) : Matrix I K ℤ :=
  fun i j ↦ N i j - a i * N r j

theorem reduce_apply (r : I) (a : I → ℤ) (N : Matrix I K ℤ) (z : K → R) (i : I) :
    (castM R (reduce r a N) *ᵥ z) i =
      (castM R N *ᵥ z) i - a i * (castM R N *ᵥ z) r := by
  simp [castM,reduce,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

omit [Fintype J] [Fintype K] in
theorem reduce_tu {M : Matrix I J ℤ} {N : Matrix I K ℤ}
    (h : TotallyUnimodular (M.fromCols N)) (r : I) (c : J)
    (he : M r c = 1 ∨ M r c = -1) :
    let a := fun i ↦ M i c * M r c
    TotallyUnimodular ((reduce r a M).fromCols (reduce r a N)) := by
  let A := M.fromCols N
  let P : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ M r c
  let E : Matrix (Fin 1) (J ⊕ K) ℤ := fun _ ↦ A r
  let F : Matrix I (Fin 1) ℤ := fun i _ ↦ M i c
  have hP : P * P = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rcases he with h'|h' <;> simp only [Matrix.mul_apply,Fintype.sum_unique] <;> simp [P,h']
  have hu : P⁻¹ = P := by
    calc
      P⁻¹ = P⁻¹ * (P * P) := by rw [hP, mul_one]
      _ = P := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_right_inverse hP),one_mul]
  have hh : TotallyUnimodular (fromBlocks P E F A) := by
    have eq : fromBlocks P E F A = A.submatrix (Sum.elim (fun _ ↦ r) id)
        (Sum.elim (fun _ ↦ .inl c) id) := by
      ext (i|i) (j|j) <;> rfl
    rw [eq]
    exact h.submatrix _ _
  have hs := tu_schur _ _ _ _ hh (isUnit_det_of_right_inverse hP)
  rw [hu] at hs
  intro a
  convert hs using 1
  ext i (j|j) <;> simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique] <;> simp [reduce,F,E,A,P,a,fromCols]

/-- Eliminate columns one at a time. The pivot is a unit, so no denominators enter the lift. -/
theorem projectAux (s : Finset J) (M : Matrix I J ℤ) (N : Matrix I K ℤ)
    (h : TotallyUnimodular (M.fromCols N)) (hs : ∀ i j, j ∉ s → M i j = 0) :
    ∃ B : Matrix I K ℤ, TotallyUnimodular B ∧ ∀ (R : Type) [CommRing R] (x : K → R),
      castM R B *ᵥ x = 0 ↔ ∃ y, castM R M *ᵥ y = castM R N *ᵥ x := by
  induction s using Finset.strongInductionOn generalizing M N with
  | _ s ih =>
  by_cases h0 : ∀ i j, M i j = 0
  · have ht : TotallyUnimodular N := h.submatrix id Sum.inr
    have hz : M = 0 := Matrix.ext h0
    refine ⟨N,ht,fun R _ x ↦ ?_⟩
    have z : castM R M = 0 := by ext i j; simp [castM,hz]
    rw [z]
    exact ⟨fun w ↦ ⟨0,by rw [w, zero_mulVec]⟩,by rintro ⟨y,hy⟩; rw [← hy,zero_mulVec]⟩
  push Not at h0
  obtain ⟨r,c,hc⟩ := h0
  have hh : M r c = 1 ∨ M r c = -1 := by
    have hh : |M r c| ≤ 1 := (sign_iff_abs_le _).mp (h.apply r (.inl c))
    obtain ⟨_,_⟩ := abs_le.mp hh
    omega
  let a (i : I) := M i c * M r c
  have he : ∀ i j, j ∉ s.erase c → reduce r a M i j = 0 := by
    intro i j hj
    by_cases h' : j = c
    · subst j
      rcases hh with e|e <;> simp [reduce,a,e]
    · have hj' : j ∉ s := fun t ↦ hj (Finset.mem_erase.mpr ⟨h',t⟩)
      simp [reduce,hs _ _ hj']
  obtain ⟨B,hB,hx⟩ := ih _ (Finset.erase_ssubset (show c ∈ s from
    by by_contra h'; exact hc (hs _ _ h'))) _ _ (reduce_tu h r c hh) he
  refine ⟨B,hB,fun R _ x ↦ ?_⟩
  rw [hx]
  constructor
  · rintro ⟨y,hy⟩
    let w : R := (castM R N *ᵥ x) r - (castM R M *ᵥ y) r
    refine ⟨y + Pi.single c ((M r c : R) * w),?_⟩
    rw [mulVec_add,mulVec_single]
    ext i
    have e := congrFun hy i
    rw [reduce_apply,reduce_apply] at e
    change (castM R M *ᵥ y) i + (M i c : R) * ((M r c : R) * w) = _
    rw [Int.cast_mul] at e
    unfold w
    linear_combination e
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    ext i
    rw [reduce_apply,reduce_apply,hy]

theorem project (M : Matrix I J ℤ) (N : Matrix I K ℤ)
    (h : TotallyUnimodular (M.fromCols N)) :
    ∃ B : Matrix I K ℤ, TotallyUnimodular B ∧ ∀ (R : Type) [CommRing R] (x : K → R),
      castM R B *ᵥ x = 0 ↔ ∃ y, castM R M *ᵥ y = castM R N *ᵥ x :=
  projectAux .univ M N h (by simp)

omit [Fintype J] [Fintype K] in
theorem append [DecidableEq I] {M : Matrix I J ℤ} {N : Matrix I K ℤ} (h : TotallyUnimodular M)
    (hN : ∀ k, ∃ i, Nᵀ k = Pi.single i 1) : TotallyUnimodular (M.fromCols N) := by
  apply (transpose_isTotallyUnimodular_iff _).mp
  rw [transpose_fromCols]
  apply h.transpose.fromRows_unitlike
  intro _ k
  obtain ⟨i,hi⟩ := hN k
  exact ⟨i,1,hi⟩

theorem cast_one [DecidableEq J] (x : J → R) :
    castM R (1 : Matrix J J ℤ) *ᵥ x = x := by
  have hc : castM R (1 : Matrix J J ℤ) = 1 := by
    ext i j
    simp [castM,Matrix.one_apply]
  rw [hc, one_mulVec]

omit [Fintype J] in
@[simp] theorem cast_int (M : Matrix I J ℤ) : castM ℤ M = M := by
  ext i j
  simp [castM]

/-- A tension display is the projection of the transposed incidence equations. -/
theorem display {e k : ℕ} (D : Display e) (s : Fin k → Slot e) (h : StrictShape s D) :
    ∃ (p : ℕ) (A : Mat ℤ p e), TotallyUnimodular A ∧
    ∀ (R : Type) [CommRing R] (x : Fin e → R), castM R A *ᵥ x = 0 ↔ Kernel D x := by
  cases D with
  | matrix p A => exact ⟨_,A,h.1,fun _ _ _ ↦ Iff.rfl⟩
  | graphic v G => exact ⟨_,_,incidence_tu G,fun _ _ _ ↦ Iff.rfl⟩
  | cographic v G =>
    have ht : TotallyUnimodular (G.incidenceᵀ.fromCols (1 : Mat ℤ e e)) := by
      apply append (incidence_tu G).transpose
      intro i
      refine ⟨i,?_⟩
      ext j
      simp [Matrix.one_apply,Pi.single_apply]
    obtain ⟨A,hA,H⟩ := project _ _ ht
    refine ⟨_,A,hA,fun R _ x ↦ ?_⟩
    rw [H,cast_one]
    change _ ↔ ∃ φ : Fin v → R, ∀ i, x i = φ (G.head i) - φ (G.tail i)
    apply exists_congr
    intro φ
    rw [eq_comm,funext_iff]
    simp [mulVec,dotProduct,castM,Digraph.incidence,sub_mul,ite_mul,Finset.sum_sub_distrib]

end GroupOptimization.GroupConstrainedIP.Traces
