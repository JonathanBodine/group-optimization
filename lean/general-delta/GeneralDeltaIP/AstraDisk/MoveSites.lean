import GeneralDeltaIP.AstraDisk.Shear

/-! # Finite interpolation on the plane with independent nonzero directions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {I : Type} {x y : I → ℝ} {p q u v : I → XY}
    {F G : XY → XY}

lemma skew [Finite I] (hp : Injective p) (hu : ∀ i, u i ≠ 0) :
    ∃ a : ℝ, Flat (lean a ∘ p) ∧ Tilted (lean a ∘ u) := by
  let J := I ⊕ {j : I × I // j.1 ≠ j.2}
  let z : J → XY := Sum.elim u (fun j ↦ p j.val.1 - p j.val.2)
  have h : ∀ j, (z j).1 ≠ 0 ∨ (z j).2 ≠ 0 := by
    intro j
    by_contra! e
    have eq : z j = 0 := Prod.ext e.1 e.2
    rcases j with i|⟨⟨i,j⟩,n⟩
    · exact hu i eq
    exact n (hp (sub_eq_zero.mp eq))
  obtain ⟨a,v⟩ := existsSlope _ _ h
  refine ⟨a,?_,fun i ↦ v (.inl i)⟩
  intro i j eq
  by_contra ne
  apply v (.inr ⟨(i,j),ne⟩)
  change (p i).1 + a * (p i).2 = (p j).1 + a * (p j).2 at eq
  change (p i).1 - (p j).1 + a * ((p i).2 - (p j).2) = 0
  linarith

lemma shearStages [Finite I] (hp : Flat p) (hu : Tilted u) (hq : Flat q) (hv : Tilted v) :
    ∃ F, Germs F p u q v := by
  let z := fun i ↦ (p i).1
  let w := fun _ : I ↦ (1 : ℝ)
  obtain ⟨f,r⟩ := shear.make hp hu z w
  have n : Flat (swapXY ∘ put p z) := hp
  have m : Tilted (swapXY ∘ put u w) := fun _ ↦ one_ne_zero
  obtain ⟨g,s⟩ := shear.make n m (fun i ↦ (q i).1) (fun i ↦ (v i).1)
  have l : Flat (put q z) := hq
  have k : Tilted (put v w) := hv
  obtain ⟨j,t⟩ := shear.make l k (fun i ↦ (q i).2) (fun i ↦ (v i).2)
  have e : Germs _ p u (put q z) (put v w) :=
    (((r.comp Germs.swap).comp s).comp Germs.swap)
  exact ⟨_,e.comp t⟩

lemma lean.back (a : ℝ) (p : I → XY) : lean (-a) ∘ lean a ∘ p = p := by
  funext i
  refine Prod.ext ?_ rfl
  simp [lean]

lemma moveSites [Finite I] (hp : Injective p) (hu : ∀ i, u i ≠ 0)
    (hq : Injective q) (hv : ∀ i, v i ≠ 0) :
    ∃ F, Germs F p u q v := by
  obtain ⟨a,h,k⟩ := skew hp hu
  obtain ⟨b,l,m⟩ := skew hq hv
  obtain ⟨f,s⟩ := shearStages h k l m
  have r := ((lean.germs a).comp s).comp (lean.germs (-b))
  rw [lean.back,lean.back] at r
  exact ⟨_,r⟩

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
