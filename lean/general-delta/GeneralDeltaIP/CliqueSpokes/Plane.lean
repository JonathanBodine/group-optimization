import GeneralDeltaIP.CliqueSpokes.Basic

/-! # Two elementary words reading a prescribed contact -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k : ℕ} {X : Space E}
    {t : E → E} {R Y : Set M} {v : M} {x : Bits E} {i : E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

namespace Spokes

omit [Fintype E] in
theorem component (vis : Visible X t f g R Y) (hv : v ∈ sees X t f R i) :
    Component X (t ⁻¹' {i}) := by
  obtain ⟨e,(eq : t e = i)⟩ := boundary_fiber (show (boundary X t f i).Nonempty from ⟨v,hv.1⟩)
  exact eq ▸ vis.pieces.2 e

/-- A contact missed by an elementary word supplies a second direction
in a plane where every nonzero word is elementary. -/
theorem split (vis : Visible X t f g R Y) (hv : v ∈ sees X t f R i)
    (elem : Pair.Elementary (privateSpace X t i) x) (zero : f x v = 0) :
    ∃ y z, Pair.Elementary (privateSpace X t i) y ∧ Pair.Elementary (privateSpace X t i) z ∧
      f y v ≠ 0 ∧ f z v ≠ 0 ∧ x = y+z := by
  obtain ⟨_,⟨w,hw,rfl⟩,nw⟩ := hv.1
  obtain ⟨y,cross,ny⟩ := growWord X _ (component vis hv) x elem
    ((LinearMap.proj v).comp f) zero ⟨w,hw,nw⟩
  change f y v ≠ 0 at ny
  have nz : f (x+y) v ≠ 0 := by rwa [map_add,Pi.add_apply,zero,zero_add]
  let D := support x ∪ support y
  let P := Pair.onSet (privateSpace X t i) D
  have px : x ∈ P := Pair.mem_onSet.mpr ⟨elem.1,Set.subset_union_left⟩
  have py : y ∈ P := Pair.mem_onSet.mpr ⟨cross.1,Set.subset_union_right⟩
  have all := (wordPlane _ _ _ elem cross).2
  refine ⟨y,x+y,all y py ?_,all (x+y) (P.add_mem px py) ?_,ny,nz,?_⟩
  · exact fun h ↦ ny (by rw [h,map_zero]; rfl)
  · exact fun h ↦ nz (by rw [h,map_zero]; rfl)
  funext j
  rw [Pi.add_apply,Pi.add_apply,add_left_comm,CharTwo.add_self_eq_zero,add_zero]

end Spokes

theorem allTraversals : AllTraversals := by
  intro E M _ _ k X t f g R Y vis i u hu v hv ne
  obtain ⟨_,⟨x,hx,rfl⟩,nx⟩ := hu.1
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := hv.1
  obtain ⟨z,elem,zu,zv⟩ := together X _ (Spokes.component vis hu)
    ((LinearMap.proj u).comp f) ((LinearMap.proj v).comp f) ⟨x,hx,nx⟩ ⟨y,hy,ny⟩
  exact ⟨z,elem,vis.pair i z elem u hu.2 v hv.2 ne zu zv⟩

end GroupOptimization.GeneralDeltaIP.Clique
