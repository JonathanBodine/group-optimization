import TrimodularIP.Rounding.Sixfold
import TrimodularIP.Representatives.Lattice

/-!
# Rays of the position cone

The position map x ↦ Dx is injective and has an integral coordinate
left inverse because D contains the identity rows. A positive primitive
circuit of its column space therefore describes a primitive integral
extreme ray of the position cone. Multisets retain the multiplicities of
all terms in an integral decomposition.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Sites Representatives Matrix Finset
open scoped Classical

variable {ι κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

theorem OnSupportFace.trans {x y z : Fin n → ℝ}
    (hxy : OnSupportFace D x y) (hyz : OnSupportFace D y z) : OnSupportFace D x z :=
  ⟨hyz.1, fun i hi ↦ hyz.2 i (hxy.2 i hi)⟩

theorem realVecAdd (x y : ι → ℤ) : realVec (x + y) = realVec x + realVec y := by
  ext; simp

theorem RoundingRows.injective (h : RoundingRows D F γ) : Function.Injective (realMat D).mulVec := by
  intro x y he
  ext j
  obtain ⟨i, hi⟩ := h.identityRows j
  rw [← hi x, he, hi]

theorem RoundingRows.lift (h : RoundingRows D F γ) {q : ι → ℤ}
    (hq : realVec q ∈ columns D) : ∃ r : Fin n → ℤ, D *ᵥ r = q := by
  obtain ⟨y, hy⟩ := hq
  change realMat D *ᵥ y = realVec q at hy
  choose I hi using h.identityRows
  have he : realVec (q ∘ I) = y := by
    ext j
    exact (congrFun hy (I j)).symm.trans (hi j y)
  refine ⟨q ∘ I, realVec_injective ?_⟩
  rw [realVec_mulVec, he, hy]

variable [Fintype ι]

theorem PositionRay.nonneg {r : Fin n → ℤ} (hr : PositionRay D r) :
    0 ≤ realMat D *ᵥ realVec r := by
  rw [← realVec_mulVec]
  intro i
  change (0 : ℝ) ≤ ((D *ᵥ r) i : ℝ)
  exact_mod_cast hr.2 i

theorem PositionRay.binary {r : Fin n → ℤ} (hr : PositionRay D r)
    (htu : D.IsTotallyUnimodular) (i : ι) :
    (D *ᵥ r) i = 0 ∨ (D *ᵥ r) i = 1 := by
  have h := abs_le.mp ((UnitSpace.of_columns htu).unit _ hr.1 i)
  have hn : 0 ≤ (D *ᵥ r) i := hr.2 i
  omega

/-- Expand the integral coefficients of the conformal decomposition
into a multiset of rays of the original cone. -/
theorem decomposePositionVector (h : RoundingRows D F γ) (htu : D.IsTotallyUnimodular)
    {x : Fin n → ℤ} (hx : 0 ≤ realMat D *ᵥ realVec x) :
    ∃ l : Multiset (Fin n → ℤ), (∀ r ∈ l, PositionRay D r) ∧ l.sum = x := by
  have hm : realVec (D *ᵥ x) ∈ columns D := by rw [realVec_mulVec]; exact ⟨_, rfl⟩
  rw [← realVec_mulVec] at hx
  obtain ⟨l, hl, hn⟩ := integralDecomposition (UnitSpace.of_columns htu) hm
  have aux (m : List (Term ι)) (hs : ∀ t ∈ m, t ∈ l) :
      ∃ s : Multiset (Fin n → ℤ), (∀ r ∈ s, PositionRay D r) ∧
        realMat D *ᵥ realVec s.sum = total m := by
    induction m with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons t m ih =>
      obtain ⟨s, hs', he⟩ := ih fun u hu ↦ hs u (List.mem_cons_of_mem _ hu)
      have ht := hs t List.mem_cons_self
      obtain ⟨k, _, hk⟩ := hn t ht
      obtain ⟨_, hq, hc⟩ := hl.terms t ht
      obtain ⟨r, hr⟩ := h.lift hq.elementary.mem
      have hp : PositionRay D r := by
        unfold PositionRay
        rw [hr]
        exact ⟨hq, nonneg_of_conforms hx hc⟩
      refine ⟨Multiset.replicate k r + s, ?_, ?_⟩
      · intro y hy
        rcases Multiset.mem_add.mp hy with hy | hy
        · exact (Multiset.eq_of_mem_replicate hy).symm ▸ hp
        · exact hs' _ hy
      · have hr' : realVec (k • r) = (k : ℝ) • realVec r := by ext; simp
        rw [Multiset.sum_add, Multiset.sum_replicate, realVecAdd, hr', mulVec_add,
          mulVec_smul, ← realVec_mulVec, hr, he, total_cons, Term.value, hk]
  obtain ⟨s, hs, he⟩ := aux l fun _ h' ↦ h'
  rw [hl.sum, realVec_mulVec] at he
  exact ⟨s, hs, realVec_injective (h.injective he)⟩

theorem positionRaySum_nonneg {s : Multiset (Fin n → ℤ)} (hs : ∀ r ∈ s, PositionRay D r) :
    0 ≤ realMat D *ᵥ realVec s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.sum_cons, realVecAdd, mulVec_add]
    exact add_nonneg (hs r (Multiset.mem_cons_self _ _)).nonneg
      (ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq))

theorem positionRaySum_le {s t : Multiset (Fin n → ℤ)}
    (hs : ∀ r ∈ s, PositionRay D r) (ht : t ≤ s) :
    realMat D *ᵥ realVec t.sum ≤ realMat D *ᵥ realVec s.sum := by
  obtain ⟨u, rfl⟩ := exists_add_of_le ht
  rw [Multiset.sum_add, realVecAdd, mulVec_add]
  exact le_add_of_nonneg_right (positionRaySum_nonneg fun r hr ↦ hs r (Multiset.mem_add.mpr (.inr hr)))

omit [Fintype ι] in
theorem OnSupportFace.of_le {x y : Fin n → ℝ}
    (hy : 0 ≤ realMat D *ᵥ y) (hle : realMat D *ᵥ y ≤ realMat D *ᵥ x) :
    OnSupportFace D x y :=
  ⟨hy, fun i hi ↦ le_antisymm ((hle i).trans hi.le) (hy i)⟩

theorem positionRaySum_face {s : Multiset (Fin n → ℤ)} (hs : ∀ r ∈ s, PositionRay D r)
    {r : Fin n → ℤ} (hr : r ∈ s) : OnSupportFace D (realVec s.sum) (realVec r) := by
  have h : ({r} : Multiset (Fin n → ℤ)) ≤ s := Multiset.singleton_le.mpr hr
  exact OnSupportFace.of_le (hs r hr).nonneg (by simpa using positionRaySum_le hs h)

end GroupOptimization.TrimodularIP
