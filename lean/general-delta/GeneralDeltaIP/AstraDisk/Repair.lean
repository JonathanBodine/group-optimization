import GeneralDeltaIP.AstraDisk.Patch
import GeneralDeltaIP.AstraDisk.Pitch

/-! # Rejoining clipped edges inside the replacement disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}

structure Repair (a b : E → Plane) (J : E → Set Plane) (W P : Set Plane) (x y : Plane)
    (U N : Set Sphere) (s : E → Plane) (T : E → Set Plane) (V : Set Sphere)
    (Y : E → Set Plane) : Prop extends Patch a b J W P x y U N s T V where
  line : ∀ i, a i = x → PolySet (Y i) ∧ Arm y (s i) (Y i)
  inside : ∀ i, a i = x → Y i ⊆ shade V
  joint : ∀ i, a i = x → Y i ∩ debris W x T ⊆ {y,s i}
  disjoint : ∀ i j, a i = x → a j = x → i ≠ j → Y i ∩ Y j ⊆ {y}

lemma Patch.repair [Finite E] (h : Patch a b J W P x y U N s T V) :
    ∃ Y, Repair a b J W P x y U N s T V Y := by
  let X := (OnePoint.some ∘ s) '' {i | a i = x}
  have sub : X ⊆ frontier V := by
    rintro _ ⟨i,e,rfl⟩
    exact h.point i e
  have miss : (y : Sphere) ∉ X := by
    rintro ⟨i,e,eq⟩
    exact (h.contact i e).2 ((OnePoint.coe_injective eq).symm ▸ h.source.right)
  obtain ⟨F,g⟩ := pitch ((toFinite _).image _) h.domain sub h.pole miss
  let Y := fun i ↦ OnePoint.some ⁻¹' F (s i)
  have line (i) (e : a i = x) : Rib y (s i) V (OnePoint.some '' Y i) := by
    have r := g.lines _ (show (s i : Sphere) ∈ X from ⟨i,e,rfl⟩)
    have eq : OnePoint.some '' Y i = F (s i) := by
      exact image_preimage_eq_of_subset fun _ hw ↦ r.1.plane hw
    rwa [eq]
  have inc (i) (e : a i = x) : Y i ⊆ shade V := by
    intro w m
    have k : (w : Sphere) ∈ OnePoint.some '' Y i := ⟨w,m,rfl⟩
    by_cases d : (w : Sphere) ∈ ({↑y,↑(s i)} : Set Sphere)
    · exact frontier_subset_closure (by
        rcases d with n|n
        · exact (show (w : Sphere) = ↑y from n).symm ▸ (show (y : Sphere) ∈ frontier V from h.pole)
        exact (show (w : Sphere) = ↑(s i) from n).symm ▸
          (show (s i : Sphere) ∈ frontier V from h.point i e))
    exact subset_closure ((line i e).2.2 ⟨k,d⟩)
  refine ⟨Y,h,fun i e ↦ ⟨(line i e).1,(line i e).2.1⟩,inc,?_,?_⟩
  · rintro i e w ⟨m,k⟩
    rcases Rib.other h.domain (line i e) (h.boundary ⟨inc i e m,k⟩) ⟨w,m,rfl⟩ with n|n
    · exact .inl (OnePoint.coe_injective n)
    exact .inr (OnePoint.coe_injective n)
  intro i j e f ne w m
  have d : s i ≠ s j := fun eq ↦ ne (h.unique i j e (eq.symm ▸ (h.contact j f).1))
  exact OnePoint.coe_injective (g.meet (s i) ⟨i,e,rfl⟩ (s j) ⟨j,f,rfl⟩
    (OnePoint.coe_injective.ne d) (show (w : Sphere) ∈ F (s i) ∩ F (s j) from m))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
