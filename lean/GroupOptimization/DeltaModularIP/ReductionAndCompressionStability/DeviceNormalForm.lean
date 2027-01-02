import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Normalization for Claims B.M and B.N. Every device has a coordinate
basis P of its private space and a linear input lift vanishing on P. -/
theorem deviceNormalForm [Fintype E] (D : Device E) : Nonempty (NormalForm D) := by
  let U := D.rel.comap (LinearMap.inr (ZMod 2) Input (E → ZMod 2))
  obtain ⟨P, _, unique⟩ := Block.choose_eq U Set.univ
  let f : D.rel →ₗ[ZMod 2] Input × (P → ZMod 2) :=
    ((LinearMap.fst _ _ _).prod ((Binary.restrictCoords (ZMod 2) P).comp
      (LinearMap.snd _ _ _))).comp D.rel.subtype
  have bij : Bijective f := by
    constructor
    · apply (injective_iff_map_eq_zero f).mpr
      rintro ⟨⟨z, x⟩, h⟩ zero
      have hz : z = 0 := congrArg Prod.fst zero
      subst z
      have eq : x = 0 := (unique 0).unique
        ⟨h, Set.subset_univ _, fun i hi ↦ congrFun (congrArg Prod.snd zero) ⟨i, hi.2⟩⟩
        ⟨U.zero_mem, Set.subset_univ _, fun _ _ ↦ rfl⟩
      subst x
      rfl
    rintro ⟨z, t⟩
    obtain ⟨x, hx⟩ := D.total z
    let v := fun e ↦ if h : e ∈ P then t ⟨e, h⟩ - x e else 0
    obtain ⟨u, hu, _, val⟩ := (unique v).exists
    have add : (z, x + u) ∈ D.rel := by
      simpa using D.rel.add_mem hx (show ((0 : Input), u) ∈ D.rel from hu)
    refine ⟨⟨_, add⟩, Prod.ext rfl (funext fun p ↦ ?_)⟩
    change x p + u p = t p
    rw [val p ⟨Set.mem_univ _, p.property⟩, show v p = _ from dite_eq_left p.property]
    abel
  let g := LinearEquiv.ofBijective f bij
  let r := (LinearMap.snd (ZMod 2) Input (E → ZMod 2)).comp
    (D.rel.subtype.comp g.symm.toLinearMap)
  let α := fun e ↦ (LinearMap.proj e).comp (r.comp (LinearMap.inl _ _ _))
  let σ := fun e ↦ (LinearMap.proj e).comp (r.comp (LinearMap.inr _ _ _))
  have val (p : P) z t : r (z, t) p = t p :=
    congrFun (congrArg Prod.snd (g.apply_symm_apply (z, t))) p
  have read (z) (t) (e) : r (z, t) e = α e z + σ e t := by
    have sum : (z, t) = ((z, 0) : Input × (P → ZMod 2)) + (0, t) := by simp
    rw [sum, map_add]
    rfl
  refine ⟨P, α, σ, fun p ↦ LinearMap.ext fun z ↦ val p z 0, fun p t ↦ val p 0 t,
    fun z x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let u : D.rel := ⟨(z, x), hx⟩
    refine ⟨(g u).2, fun e ↦ ?_⟩
    rw [← read]
    change x e = (g.symm (g u)).val.2 e
    rw [g.symm_apply_apply]
  rintro ⟨t, ht⟩
  have h : (z, x) = (g.symm (z, t)).val :=
    Prod.ext (congrArg Prod.fst (g.apply_symm_apply (z, t))).symm
      (funext fun e ↦ (ht e).trans (read z t e).symm)
  exact h.symm ▸ (g.symm (z, t)).property

end GroupOptimization.DeltaModularIP.Reduction
end
