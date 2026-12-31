import GeneralDeltaChallenges.FlapsPins
import GeneralDeltaIP.SurfaceIdentify.Results

/-! # Pinning in a single flap can only identify pairs of its nodes -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations Device
open scoped Classical

private theorem equal_forms {I : Type} (f g : Form I) (nonzero : f ≠ 0)
    (vanish : ∀ z, g z = 0 → f z = 0) : f = g := by
  have one (u : ZMod 2) (h : u ≠ 0) : u = 1 :=
    (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) u h
  have witness : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact nonzero (LinearMap.ext h)
  obtain ⟨x,hx⟩ := witness
  have gx := one (g x) (fun eq ↦ hx (vanish x eq))
  apply LinearMap.ext
  intro z
  by_cases hz : g z = 0
  · exact (vanish z hz).trans hz.symm
  have eq := (one _ hz).trans gx.symm
  have same := vanish (z-x) (by rw [map_sub,eq,sub_self])
  rw [map_sub] at same
  exact (sub_eq_zero.mp same).trans ((one _ hx).trans (one _ hz).symm)

theorem onlyOf (rel : Relatives) (att : Attain) (dist : Distinct) : Only := by
  rintro E C V D c g ⟨nonzero,P,sub,ker⟩
  obtain ⟨r,rep⟩ := Surface.representatives D.a D.b P
  have collision : ∃ x ∈ D.nodes c, ∃ y ∈ D.nodes c, x ≠ y ∧ r x = r y := by
    by_contra miss
    let j (x : D.nodes c) := r x.val
    have inj : Function.Injective j := by
      intro x y eq
      apply Subtype.ext
      exact by_contra fun ne ↦ miss ⟨x,x.property,y,y.property,ne,eq⟩
    apply nonzero
    apply LinearMap.ext
    intro z
    let v := fun i x ↦ read D i x z
    let w := Function.extend j (fun x ↦ v c x.val) 0
    let h (i : C) (x : V) := if i = c then w (r x) else v i x
    have same (i) (x) (hx : x ∈ D.nodes i) : h i x = v i x := by
      by_cases eq : i = c
      · subst i
        simp only [h,ite_true]
        exact inj.extend_apply (fun x ↦ v c x.val) 0 ⟨x,hx⟩
      exact ite_eq_right eq
    change g z = 0
    rw [← LinearMap.mem_ker,← ker,att D P z]
    refine ⟨h,?_,?_⟩
    · refine Eq.trans ?_ ((rel D).1 z)
      funext i
      exact congrArg₂ (· + ·) (same _ _ i.property.1) (same _ _ (D.mem i.val.1))
    intro e he
    have tag : D.tag e = c := sub he
    simp only [h,ite_eq_left tag,rep.pin e he]
  obtain ⟨x,hx,y,hy,ne,eq⟩ := collision
  refine ⟨x,hx,y,hy,ne,equal_forms _ _ (dist D c x hx y hy ne).1 ?_⟩
  intro z zero
  have mem := LinearMap.mem_ker.mpr zero
  rw [← ker,att D P z] at mem
  obtain ⟨h,rfl,flat⟩ := mem
  have fixed : h c ∘ r = h c := by
    apply rep.preserve
    intro e he
    have tag : D.tag e = c := sub he
    simpa only [tag] using flat e he
  have same := (congrFun fixed x).symm.trans ((congrArg (h c) eq).trans (congrFun fixed y))
  rw [(rel D).2.2 c x hx y hy h,same,CharTwo.add_self_eq_zero]

end GroupOptimization.GeneralDeltaIP.Flaps
