import GeneralDeltaIP.AstraDisk.JordanIndicator

/-! # Summing face equations on one side gives zero on every drawn circle -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

def arcSet (J : E → Set Plane) (s : Finset E) := ⋃ e ∈ (s : Set E), J e

variable {s : Finset E} {e : E}

lemma arcSet.mem (h : e ∈ s) : J e ⊆ arcSet J s := subset_iUnion₂_of_subset e h Subset.rfl

lemma arcSet.insert : arcSet J (insert e s) = J e ∪ arcSet J s := by
  rw [arcSet,Finset.coe_insert,biUnion_insert]
  rfl

lemma Drawing.arcSetPoly (g : Drawing a b J W) (s : Finset E) : PolySet (arcSet J s) :=
  PolySet.biUnion s.finite_toSet fun e _ ↦ (g.edge e).1

lemma arcSet.sub (W : Set Plane) (s : Finset E) : arcSet J s ⊆ drawn J W := by
  intro p h
  obtain ⟨e,_,he⟩ := mem_iUnion₂.mp h
  exact .inr (mem_iUnion.mpr ⟨_,he⟩)

lemma Drawing.offSet (g : Drawing a b J W) (h : e ∉ s) (m : x ∈ J e \ W) :
    x ∉ arcSet J s := by
  intro hx
  obtain ⟨f,hf,hxf⟩ := mem_iUnion₂.mp hx
  exact h ((g.unique m hxf).symm ▸ hf)

lemma Drawing.outside (g : Drawing a b J W) (h : e ∉ s) : J e ∩ arcSet J s ⊆ W :=
  fun _ m ↦ by_contra fun no ↦ g.offSet h ⟨m.1,no⟩ m.2

theorem Drawing.cycleZero [Fintype E] (g : Drawing a b J W) (side : TwoFaces J W L R)
    {u : E → ZMod 2} (test : Tests L R u) (j : Jordan (OnePoint.some '' arcSet J s)) :
    ∑ e ∈ s, u e = 0 := by
  obtain ⟨U,V,split⟩ := j.partition
  have read : ∀ e, inside U (L e) + inside U (R e) = if e ∈ s then 1 else 0 := by
    intro e
    obtain ⟨p,hp⟩ := (g.interior e).1
    split
    next mem =>
      exact inside.on g.poly (g.arcSetPoly s) j split (arcSet.sub W s) (arcSet.mem mem hp.1)
        (g.two hp) (side _ _ hp)
    next off =>
      exact inside.off split (arcSet.sub W s) (g.offSet off hp) (side _ _ hp)
  have eq := test (inside U)
  simpa [read,mul_ite,← Finset.sum_filter] using eq

end GroupOptimization.GeneralDeltaIP.Astra.Disk
