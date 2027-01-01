import GeneralDeltaChallenges.AstraWalksCost
import GeneralDeltaIP.Paper5.Real
import GeneralDeltaIP.ClassSpan.Results
import GeneralDeltaIP.ProtectValue.Results
import GroupOptimization.Local.Scale
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Appendix P.1, P.2 and P.7. Preserve all cost comparisons by a finite projection. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset PolyHit Paper.S5
open scoped Classical

theorem finiteOrder (S : Finset ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, ∀ y ∈ S, φ x ≤ φ y ↔ x ≤ y := by
  obtain ⟨φ,h⟩ := finiteSigns ((S ×ˢ S).image fun a ↦ a.1 - a.2)
  refine ⟨φ,fun x hx y hy ↦ ?_⟩
  have z := (h (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)).1
  rw [map_sub,sub_pos,sub_pos] at z
  exact le_iff_le_iff_lt_iff_lt.mpr z.symm

theorem sumProjection (S : Finset ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 ≤ x → 0 ≤ φ x) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x+y ≤ z+w → φ x + φ y ≤ φ z + φ w) ∧
    (∀ x ∈ S, ∀ y ∈ S, φ x ≤ φ y ↔ x ≤ y) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ n ∈ ({2,3} : Finset ℕ), φ x ≤ n * φ y ↔ x ≤ n*y := by
  let T := (S ×ˢ S).image fun a ↦ a.1 + a.2
  let U := (({2,3} : Finset ℕ) ×ˢ S).image fun a ↦ a.1 • a.2
  obtain ⟨φ,h⟩ := finiteOrder (insert 0 (S ∪ T ∪ U))
  have mem (x) (hx : x ∈ S) : x ∈ insert 0 (S ∪ T ∪ U) := mem_insert_of_mem
    (mem_union_left U (mem_union_left T hx))
  have add (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      x+y ∈ insert 0 (S ∪ T ∪ U) := mem_insert_of_mem (mem_union_left _
        (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)))
  refine ⟨φ,?_,?_,fun x hx y hy ↦ h x (mem x hx) y (mem y hy),?_⟩
  · intro x hx pos
    simpa using (h 0 (mem_insert_self ..) x (mem x hx)).mpr pos
  · intro x hx y hy z hz w hw le
    simpa using (h _ (add x hx y hy) _ (add z hz w hw)).mpr le
  intro x hx y hy n hn
  have m : n • y ∈ insert 0 (S ∪ T ∪ U) :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(n,y),mem_product.mpr ⟨hn,hy⟩,rfl⟩))
  have z := h x (mem x hx) _ m
  rw [map_nsmul] at z
  simpa only [nsmul_eq_mul] using z

theorem classes : Classes := by
  intro V K _ _ D L c t empty full sub union inter pos sm bot top ind v hv
  obtain ⟨φ,nn,add,le,mul⟩ := sumProjection (insert t (L.image c))
  have mem (S) (h : S ∈ L) : c S ∈ insert t (L.image c) := mem_insert_of_mem (mem_image_of_mem c h)
  have comp (S) (h : S ∈ L) := le _ (mem S h) t (mem_insert_self ..)
  let P := Submodule.span K {y | ∃ S ∈ L, c S ≤ 2*t ∧ y = ind S}
  let f (x : V) := P.mkQ (ind {x})
  have eq (S : Finset V) : ∑ x ∈ S, f x = P.mkQ (ind S) := by
    unfold f
    rw [← map_sum]
    congr 1
    ext y
    simp [ind,Finset.sum_apply]
  have vanish (S) (h : S ∈ L) (cost : φ (c S) ≤ 2 * φ t) : ∑ x ∈ S, f x = 0 := by
    rw [eq]
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    apply Submodule.subset_span
    refine ⟨S,h,?_,rfl⟩
    simpa using (mul _ (mem S h) _ (mem_insert_self ..) 2 (by simp)).mp (by simpa using cost)
  have result := classSpan D L (fun S ↦ φ (c S)) (φ t) empty full sub union inter
    (fun S h ↦ nn _ (mem S h) (pos S h))
    (fun A a B b ↦ add _ (mem _ (union A a B b)) _ (mem _ (inter A a B b))
      _ (mem _ a) _ (mem _ b) (sm A a B b))
    ((comp _ empty).mpr bot) ((comp _ full).mpr top) f vanish v hv
  rw [eq] at result
  have he (x : V) : (∀ S ∈ L, φ (c S) ≤ φ t → (x ∈ S ↔ v ∈ S)) ↔
      (∀ S ∈ L, c S ≤ t → (x ∈ S ↔ v ∈ S)) :=
    forall_congr' fun S ↦ forall_congr' fun h ↦ imp_congr_left (comp _ h)
  simp only [he] at result
  exact (Submodule.Quotient.mk_eq_zero P).mp result

end GroupOptimization.GeneralDeltaIP.AstraWalks
