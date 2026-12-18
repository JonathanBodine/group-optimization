import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignEquations

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}

variable (M : Mat ℚ p n)

def reduced := M.submatrix (Greedy.order M ∅ rfl) id

theorem reduced_gram : (reduced M * (reduced M)ᵀ).det ≠ 0 :=
  (Greedy.gram _).mpr (Greedy.order_spec M ∅ rfl).2

theorem reduced_eq (x : Vec ℚ n) : reduced M *ᵥ x = 0 ↔ M *ᵥ x = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ funext fun j ↦ congrFun h (Greedy.order M ∅ rfl j)⟩
  have hs : Greedy.span M (Greedy.extend M ∅) ≤
      LinearMap.ker (dotProductEquiv ℚ (Fin n) x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [← (Greedy.order_spec M ∅ rfl).1] at hi
    obtain ⟨j,rfl⟩ := hi
    change x ⬝ᵥ _ = 0
    rw [dotProduct_comm]
    exact congrFun h j
  funext i
  have hi := (Greedy.scan_spec M (List.finRange p) (Greedy.basis_spec M ∅).2.1).2.2.2
    i (List.mem_finRange i)
  change M i ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact hs hi

def project : Mat ℚ n n :=
  let W := reduced M
  1 - Wᵀ * (W * Wᵀ)⁻¹ * W

theorem lands (j : Fin n) : M *ᵥ (project M).col j = 0 := by
  rw [← reduced_eq]
  have hz : reduced M * project M = 0 := by
    simp only [project,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (reduced_gram M)),Matrix.one_mul,sub_self]
  exact funext fun i ↦ congrFun (congrFun hz i) j

def Active := ∃ t, M *ᵥ t = 0 ∧ ∀ j, t j ≠ 0

variable {M}

theorem Active.hits (h : Active M) (i : Fin n) : ∃ j, project M i j ≠ 0 := by
  obtain ⟨t,ht,hv⟩ := h
  have he : project M *ᵥ t = t := by
    unfold project
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec,(reduced_eq M t).mpr ht,mulVec_zero,sub_zero]
  by_contra! h
  apply hv i
  rw [← he]
  simp [mulVec,dotProduct,h]

def first (h : Active M) (i : Fin n) := Machine.pick (h.hits i)

def negative (h : Active M) (i : Fin n) : Bool := decide (project M i (first h i) < 0)

theorem same_sign {a b x y : ℚ} (ha : a = 0 ∨ a = 1 ∨ a = -1)
    (hb : b = 0 ∨ b = 1 ∨ b = -1) (hx : x ≠ 0) (hy : y ≠ 0) (he : a*x = b*y) :
    a * (sign (decide (x < 0)) : ℚ) = b * (sign (decide (y < 0)) : ℚ) := by
  rcases ha with (rfl|rfl|rfl) <;> rcases hb with (rfl|rfl|rfl) <;>
    simp [sign] at * <;> split_ifs <;> first | rfl | linarith +splitNe

theorem ternary {X : Mat ℤ s n} (hx : TotallyUnimodular X) (i j) :
    (X i j : ℚ) = 0 ∨ (X i j : ℚ) = 1 ∨ (X i j : ℚ) = -1 := by
  obtain ⟨z,hz⟩ := hx.apply i j
  rw [← hz]
  cases z <;> simp

theorem works {X Y : Mat ℤ s n} (hx : TotallyUnimodular X) (hy : TotallyUnimodular Y)
    (eq : ∀ i j, X i j = 0 ↔ Y i j = 0) (h : Active (equations K X Y)) :
    equations K X Y *ᵥ (fun j ↦ (sign (negative h j) : ℚ)) = 0 := by
  apply equations_iff.mpr
  intro i j
  by_cases hz : X i j = 0
  · simp [hz,(eq i j).mp hz]
  have ha : (Y i j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mt (eq i j).mpr hz)
  have hb : (X i j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  let P := project (equations K X Y)
  have he (l) : (Y i j : ℚ) * P (K i) l = (X i j : ℚ) * P j l :=
    equations_iff.mp (lands _ l) i j
  have same (l) : P (K i) l ≠ 0 ↔ P j l ≠ 0 := by
    have hh := congrArg (· = (0 : ℚ)) (he l)
    simp only [mul_eq_zero,ha,hb,false_or] at hh
    exact not_congr (iff_of_eq hh)
  have sel : first h (K i) = first h j :=
    le_antisymm (Machine.le_pick (h.hits j) ((same _).mp (Machine.pick_spec (h.hits (K i)))))
      (Machine.le_pick (h.hits (K i)) ((same _).mpr (Machine.pick_spec (h.hits j))))
  unfold negative
  rw [sel]
  exact same_sign (ternary hy i j) (ternary hx i j)
    ((same _).mpr (Machine.pick_spec (h.hits j))) (Machine.pick_spec (h.hits j)) (he _)

end GroupOptimization.GroupConstrainedIP.Resign
