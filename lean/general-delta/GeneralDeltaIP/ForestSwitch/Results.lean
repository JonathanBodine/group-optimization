import GeneralDeltaChallenges.ForestNormalize

/-! # Switching the signs of vertex rows along the chosen forest -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

namespace PivotSwitch

variable {V E : Type} {T : Tree V} {a z : E → V}

private theorem product {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [polarity]

private noncomputable def weight (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (t : V) : ℚ :=
  if ht : t ∈ live T then
    -(x (P.atEdge ⟨t,ht⟩) * y (P.atEdge ⟨t,ht⟩)) * weight P x y valid (T.up t)
  else 1
termination_by T.ht t
decreasing_by exact valid.2 t ht

private theorem sign (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (hx : ∀ e, polarity (x e)) (hy : ∀ e, polarity (y e)) (t : V) :
    polarity (weight P x y valid t) := by
  induction t using WellFounded.induction (measure T.ht).wf with
  | h t ih =>
    rw [weight]
    split
    · rename_i ht
      apply product _ (ih (T.up t) (valid.2 t ht))
      rcases product (hx (P.atEdge ⟨t,ht⟩)) (hy (P.atEdge ⟨t,ht⟩)) with h|h <;>
        simp [h,polarity]
    exact Or.inl rfl

private theorem scale {F G : E → V → ℚ} (w : V → ℚ)
    (relation : ∀ e t, F e t = w t * G e t) : rows F ≤ rows G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  have eq : (fun e ↦ F e t) = w t • (fun e ↦ G e t) := funext fun e ↦ relation e t
  change (fun e ↦ F e t) ∈ rows G
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

theorem preserve (T : Tree V) (a z : E → V) (x y : E → ℚ) (w : V → ℚ)
    (hw : ∀ t, polarity (w t)) :
    rows (incidence T a z (fun e ↦ w (a e) * x e) (fun e ↦ w (z e) * y e)) =
      rows (incidence T a z x y) := by
  have rel (e : E) (t : V) :
      incidence T a z (fun e ↦ w (a e) * x e) (fun e ↦ w (z e) * y e) e t =
        w t * incidence T a z x y e t := by
    simp only [incidence,mul_ite,mul_add,mul_zero]
    split_ifs <;> grind
  refine le_antisymm (scale w rel) (scale w ?_)
  intro e t
  rw [rel]
  rcases hw t with h|h <;> simp [h]

theorem unit (T : Tree V) (r : V → ℚ) (t : V) (ht : t ∈ live T)
    (hr : polarity (r t)) :
    column T r t (T.up t) (r t) (-(r t)) = Pi.single t 1 := by
  funext v
  change t ∈ T.P t at ht
  by_cases h : v = t
  · subst v
    rcases hr with h|h <;> simp [column,term,T.prev,mark,ht,h]
  by_cases hv : v ∈ T.P t <;> simp [column,term,T.prev,mark,h,hv,Pi.single_eq_of_ne]

private theorem build (P : Basis T a z) (x y : E → ℚ) (valid : Valid T)
    (hx : ∀ e, polarity (x e)) (hy : ∀ e, polarity (y e)) :
    ∃ r x' y', (∀ i, polarity (r i)) ∧ (∀ e, polarity (x' e)) ∧ (∀ e, polarity (y' e)) ∧
      Identity T a z P r x' y' ∧
      rows (incidence T a z x' y') = rows (incidence T a z x y) := by
  let w := weight P x y valid
  have hw : ∀ t, polarity (w t) := sign P x y valid hx hy
  let X (e : E) := w (a e) * x e
  let Y (e : E) := w (z e) * y e
  have sx (e) : polarity (X e) := product (hw _) (hx e)
  have sy (e) : polarity (Y e) := product (hw _) (hy e)
  let r (t : V) := if ht : t ∈ live T then
    if a (P.atEdge ⟨t,ht⟩) = t then X (P.atEdge ⟨t,ht⟩) else Y (P.atEdge ⟨t,ht⟩) else 1
  have sr (t) : polarity (r t) := by
    unfold r
    split
    · split
      · exact sx _
      exact sy _
    exact Or.inl rfl
  refine ⟨r,X,Y,sr,sx,sy,?_,preserve T a z x y w hw⟩
  intro t
  let e := P.atEdge t
  have eq : w t = -(x e * y e) * w (T.up t) := by
    unfold w
    rw [weight, dite_eq_left t.property]
  have rt : r t = if a e = t then X e else Y e := by
    unfold r
    rw [dite_eq_left t.property]
  have goal := unit T r t t.property (sr t)
  change column T r (a e) (z e) (X e) (Y e) = _
  rcases P.steps t with ⟨ha,hz⟩|⟨hz,ha⟩
  · have he : a e = t := ha
    rw [ite_eq_left he] at rt
    have opp : Y e = -(X e) := by
      unfold X Y
      rw [he,show z e = T.up t from hz,eq]
      rcases hx e with h|h <;> rw [h] <;> ring
    rw [he,show z e = T.up t from hz,opp,← rt]
    exact goal
  have he : a e = T.up t := ha
  have ne : a e ≠ t := fun h ↦ (ne_of_lt (valid.2 t t.property)) (congrArg T.ht (he.symm.trans h))
  rw [ite_eq_right ne] at rt
  have opp : X e = -(Y e) := by
    unfold X Y
    rw [he,show z e = t from hz,eq]
    rcases hy e with h|h <;> rw [h] <;> ring
  rw [he,show z e = t from hz,opp,← rt,column,add_comm]
  exact goal

end PivotSwitch

theorem switchSigns : Switch := by
  intro V E _ T a z P x y valid hx hy
  exact PivotSwitch.build P x y valid hx hy

end GroupOptimization.GeneralDeltaIP.ForestLift
