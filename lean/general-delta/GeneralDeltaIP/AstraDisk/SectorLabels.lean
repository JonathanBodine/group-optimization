import GeneralDeltaIP.AstraDisk.PlaneGradients

/-! # A common face label around a vertex -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical

namespace Rings

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

open Schoenflies.Plane

lemma singleOrbit (fin : (directions A x).Finite) (σ : Equiv.Perm ↥(directions A x))
    (rot : ∀ d : ↥(directions A x), consecutive (directions A x) d (σ d))
    (f : ↥(directions A x) → ZMod 2) (same : ∀ d, f d = f (σ d)) (u v) :
    f u = f v := by
  by_contra bad
  let S := {y | ∃ hy : y ∈ directions A x, f u ≠ f ⟨y,hy⟩}
  have sub : S ⊆ directions A x := fun _ h ↦ h.choose
  have ne (y) (m : y ∈ S) : y ≠ u.val := by
    rintro rfl
    exact m.choose_spec rfl
  obtain ⟨y,m,h⟩ := Schoenflies.exists_greatest_of_finite
    (R := fun a b ↦ b ∈ arcCCW u a) (fin.subset sub) ⟨v,v.property,bad⟩
    (fun a ha b hb ab ↦ (compareTurns u.property.1 (sub ha).1 (sub hb).1
      (ne a ha) (ne b hb) ab).symm)
    (fun _ _ _ _ _ _ p q ↦ arcCCW_trans q p)
  let j := σ.symm ⟨y,sub m⟩
  have next : σ j = ⟨y,sub m⟩ := σ.apply_symm_apply _
  have n : j.val ∈ S := ⟨j.property,fun e ↦ m.choose_spec
    ((e.trans (same j)).trans (congrArg f next))⟩
  have k := rot j
  rw [next] at k
  exact k.2.2.2 _ u.property (mem_arcCCW_rotate.mp (mem_arcCCW_rotate.mp (h j.val n k.2.2.1)))

lemma uniform [Finite E] (g : Drawing a b J W) (s : TwoFaces J W L R)
    (hx : x ∈ W) (z : Set Plane → ZMod 2)
    (k : ∀ e, x ∈ J e → z (L e) = z (R e)) :
    ∃ u, ∀ e, x ∈ J e → z (L e) = u ∧ z (R e) = u := by
  obtain ⟨r,hr⟩ := g.poly.localRadius x
  obtain ⟨φ,v⟩ := g.rotation hx
  have fin := g.poly.dirs x
  by_cases h : Nonempty (AtVertex J x)
  case neg =>
    exact ⟨0,fun e m ↦ (h ⟨⟨e,m⟩⟩).elim⟩
  obtain ⟨i⟩ := h
  by_cases sub : (directions (drawn J W) x).Subsingleton
  · refine ⟨z (L i.val),fun e m ↦ ?_⟩
    have eq : (⟨e,m⟩ : AtVertex J x) = i := φ.injective (Subtype.ext
      (sub (φ _).property (φ _).property))
    exact ⟨congrArg (z ∘ L ∘ Subtype.val) eq,(k e m).symm.trans
      (congrArg (z ∘ L ∘ Subtype.val) eq)⟩
  obtain ⟨σ,rot⟩ := consecutive.perm fin (Set.not_subsingleton_iff.mp sub)
  let f := fun d : ↥(directions (drawn J W) x) ↦ facing (drawn J W) (wedge x d (σ d) r)
  have eq (e : AtVertex J x) : ({L e.val,R e.val} : Set (Set Plane)) =
      {f (σ.symm (φ e)),f (φ e)} := by
    obtain ⟨t,ht,lt,m⟩ := g.short hx (v e) hr.1
    have prev := rot (σ.symm (φ e))
    rw [σ.apply_symm_apply] at prev
    rw [← s _ _ m,onRadius fin hr ht lt (φ e).property prev (rot (φ e))]
    simp [f]
  have same (d) : z (f d) = z (f (σ d)) := by
    let e := φ.symm (σ d)
    have h := eq e
    rw [show φ e = σ d from φ.apply_symm_apply _,σ.symm_apply_apply] at h
    rcases pairCases h with ⟨a,b⟩|⟨a,b⟩
    · rw [← a,← b,k _ e.property]
    rw [← a,← b,k _ e.property]
  refine ⟨z (f (φ i)),fun e m ↦ ?_⟩
  have l (d) : z (f d) = z (f (φ i)) := singleOrbit fin σ rot (z ∘ f) same d (φ i)
  rcases pairCases (eq ⟨e,m⟩) with ⟨a,b⟩|⟨a,b⟩ <;>
    exact ⟨(congrArg z a).trans (l _),(congrArg z b).trans (l _)⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
