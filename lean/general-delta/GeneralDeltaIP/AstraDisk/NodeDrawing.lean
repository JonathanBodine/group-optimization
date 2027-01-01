import GeneralDeltaIP.AstraDisk.StarBoxes

/-! # Independently labelled cliques in the node graph -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {I F V E : Type} {a : I → F} {x : I → Plane} {c : F → Plane}
    {J : I → Set Plane} {W : Set Plane} {D : F → Set Sphere}

lemma Stars.cliques [Finite I] [Finite F] (h : Stars a x c J W)
    (inj : Injective fun i ↦ (a i,x i)) (small : ∀ f, {i | a i = f}.ncard ≤ 3)
    (u v : E → I) (ends : ∀ e, a (u e) = a (v e) ∧ u e ≠ v e)
    (distinct : Injective (fun e ↦ ({u e,v e} : Set I))) :
    ∃ K : E → Set Plane, Drawing (x ∘ u) (x ∘ v) K W := by
  obtain ⟨D,d⟩ := h.boxes univ
  have edge : ∀ e, ∃ K ⊆ lip (D (a (u e))), PolySet K ∧ Arm (x (u e)) (x (v e)) K ∧
      K ∩ W = {x (u e),x (v e)} := by
    intro e
    let f := a (u e)
    let T := {i | a i = f}
    let := Fintype.ofFinite ↥T
    have le : Fintype.card ↥T ≤ 3 := by simpa [T] using small f
    have ne : x (u e) ≠ x (v e) := fun eq ↦ (ends e).2 (inj (Prod.ext (ends e).1 eq))
    exact rimArc le (d.domain f trivial) (fun i : ↥T ↦ x i) (d.contacts f trivial)
      ⟨⟨_,rfl⟩,rfl⟩ ⟨⟨_,(ends e).1.symm⟩,rfl⟩ ne
  choose K props using edge
  refine ⟨K,h.finite,fun e ↦ ⟨(props e).2.1,(props e).2.2.1⟩,
    fun e ↦ (inter_comm ..).trans (props e).2.2.2,?_⟩
  intro e g ne
  by_cases eq : a (u e) = a (u g)
  · have sub := (props g).1
    rw [← eq] at sub
    apply gapApart (d.domain _ trivial) (props e).1 sub (props e).2.2.1 (props g).2.2.1
      (props e).2.2.2 (props g).2.2.2
    intro pairs
    have f := (ends e).1
    have g' := (ends g).1
    apply ne
    apply distinct
    dsimp only
    rcases pairCases pairs with m|m
    · have l := inj (Prod.ext eq m.1)
      have r := inj (Prod.ext (f.symm.trans (eq.trans g')) m.2)
      rw [l,r]
    have l := inj (Prod.ext (eq.trans g') m.1)
    have r := inj (Prod.ext (f.symm.trans eq) m.2)
    rw [l,r,pair_comm]
  exact (inter_subset_inter (props e).1 (props g).1).trans (d.apart _ trivial _ trivial eq)

theorem nodeDrawing : NodeDrawing := by
  intro I F V E _ _ _ _ a b inj small p γ h u v ends sep
  obtain ⟨γ',d,poly⟩ := h.straighten
  have i : Injective fun j ↦ (a j,(p ∘ Sum.inr ∘ b) j) := by
    intro j k eq
    exact inj (Prod.ext (congrArg (Prod.fst : F × Plane → F) eq)
      (Sum.inr.inj (h.vertices (congrArg Prod.snd eq))))
  exact (d.stars inj poly).cliques i small u v ends sep

end GroupOptimization.GeneralDeltaIP.Astra.Disk
