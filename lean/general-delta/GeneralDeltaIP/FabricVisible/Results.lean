import GeneralDeltaChallenges.FabricGraph
import GeneralDeltaIP.FabricPaste.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Binary DisplayTree
open GroupConstrainedIP Assembly
open PortChart (Bin Triple)
open scoped Classical

theorem contract : Contract := by
  intro V E _ _ g hg
  let D := {x : V → Bin // ∀ i, g i x = 0}
  let sig : V → D → Bin := fun v x ↦ x.val v
  let Y := Set.range sig
  let q : V → Y := Set.rangeFactorization sig
  refine ⟨Y,inferInstance,Nonempty.map q inferInstance,q,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx
    exact ⟨fun y ↦ y.val ⟨x,hx⟩,rfl⟩
  rintro ⟨y,rfl⟩ i
  obtain ⟨a,z,h⟩ := hg i
  have eq : q z = q a := by
    apply Subtype.ext
    funext u
    exact sub_eq_zero.mp ((h u.val).symm.trans (u.property i))
  rw [h,Function.comp_apply,Function.comp_apply,eq,sub_self]

private theorem edge.pull {V Y : Type} {g : (V → Bin) → Bin}
    (h : edge g) (q : V → Y) : edge (fun y ↦ g (y ∘ q)) := by
  obtain ⟨a,z,h⟩ := h
  exact ⟨q a,q z,fun y ↦ h (y ∘ q)⟩

theorem visibleOf (lift : LiftCycle) : Visible := by
  rintro n b k S p u valid tree ⟨V,_,_,g,net⟩
  let E := {e : Fin k × Fin 3 // S.incident u e.1 ∧ dead S p u e.1 e.2}
  let h (e : E) (x : V → Bin) := sensor (S.slot u e.val.1) p (g x) e.val.2
  obtain ⟨Y,_,_,q,hq⟩ := contract h (fun e ↦ net.port e.val.1 e.val.2)
  refine ⟨Y,inferInstance,inferInstance,fun y ↦ g (y ∘ q),?_,
    fun a ↦ (net.entry a).pull q,fun j i ↦ (net.port j i).pull q⟩
  intro y
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,eq⟩ := (net.covers _).mp ((mem_joined.mp hw).1 u)
    have zero : ∀ e, h e x = 0 := by
      intro e
      unfold h
      rw [eq]
      exact e.property.2 w hw
    obtain ⟨z,rfl⟩ := (hq x).mp zero
    exact ⟨z,eq⟩
  rintro ⟨z,rfl⟩
  apply extendLocalOf lift valid tree p u _ ((net.covers _).mpr ⟨_,rfl⟩)
  intro j hj i hi
  exact (hq (z ∘ q)).mpr ⟨z,rfl⟩ ⟨(j,i),hj,hi⟩

end GroupOptimization.GeneralDeltaIP.Fabric
