import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.LPData
import GroupOptimization.TU.Basic

/-! # Integral vertices of constrained boxes on the arithmetic machine -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}

def boxMatrix (A : Mat ℤ m n) :=
  stack (stack A (-A)) (stack (1 : Mat ℤ n n) (-1 : Mat ℤ n n))

def boxRhs (a b : Vec ℤ m) (l u : Vec ℤ n) :=
  Fin.append (Fin.append b (-a)) (Fin.append u (-l))

theorem negated : overQ (-A) *ᵥ x ≤ intVec ℚ (-a) ↔ intVec ℚ a ≤ overQ A *ᵥ x := by
  have he : overQ (-A) = -overQ A := by ext; simp [overQ]
  have hf : intVec ℚ (-a) = -intVec ℚ a := by ext; simp [intVec]
  rw [he,hf,neg_mulVec,neg_le_neg_iff]

theorem box_iff : overQ (boxMatrix A) *ᵥ x ≤ intVec ℚ (boxRhs a b l u) ↔
    x ∈ boundedActivities A a b l u := by
  rw [boxMatrix,boxRhs,join_le,join_le,join_le,negated,negated,
    show overQ (1 : Mat ℤ n n) = 1 by ext; simp [overQ,Matrix.one_apply],one_mulVec]
  exact ⟨fun h ↦ ⟨h.2.2,h.2.1,h.1.2,h.1.1⟩,fun h ↦ ⟨⟨h.2.2.2,h.2.2.1⟩,h.2.1,h.1⟩⟩

theorem box_ray (h : overQ (boxMatrix A) *ᵥ x ≤ 0) : x = 0 := by
  have hz : intVec ℚ (boxRhs (0 : Vec ℤ m) 0 (0 : Vec ℤ n) 0) = 0 := by
    simp only [funext_iff,boxRhs,intVec,Fin.forall_fin_add,Fin.append_left,Fin.append_right,
      Pi.zero_apply,neg_zero,Int.cast_zero,and_self]
    exact ⟨fun _ ↦ trivial,fun _ ↦ trivial⟩
  rw [← hz,box_iff] at h
  exact le_antisymm (by simpa [intVec] using h.2.1) (by simpa [intVec] using h.1)

theorem box_rank (A : Mat ℤ m n) : (overQ (boxMatrix A)).rank = n := by
  have hi : Injective (overQ (boxMatrix A)).mulVecLin := by
    intro x y h
    apply sub_eq_zero.mp
    apply box_ray (A := A)
    change overQ (boxMatrix A) *ᵥ x = overQ (boxMatrix A) *ᵥ y at h
    rw [mulVec_sub,h,sub_self]
  have he := (overQ (boxMatrix A)).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hi,finrank_bot,add_zero,Module.finrank_pi,
    Fintype.card_fin] at he
  exact he

theorem box_integral (ht : A.IsTotallyUnimodular)
    (hx : Vertex (boxMatrix A) (intVec ℚ (boxRhs a b l u)) x) :
    ∃ z, intVec ℚ z = x := by
  apply box_vertices ht a b l u
  have eq : boundedActivities (K := ℚ) A a b l u =
      feasible (overQ (boxMatrix A)) (intVec ℚ (boxRhs a b l u)) := by
    ext y
    exact box_iff.symm
  rw [eq]
  refine extreme_iff_tangent.mpr ⟨hx.1,eq_bot_iff.mpr ?_⟩
  intro d hd
  exact hx.2 d (fun i hi ↦ mem_tangent.mp hd i (by simp [tight,hi]))

end GroupOptimization.TrimodularIP.Toolkit
