import GeneralDeltaIP.FlowSeries.Coordinates

/-! # Pricing each active occurrence by its corresponding root move -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

def toll (D : J.Series I) (l : I) :=
  J.q.scale * D.pay l - J.q.price ⬝ᵥ D.delta l

structure Index (D : J.Series I) (S : Finset I) (R : J.Roots E) where
  ref : ↥(D.active S) → E
  slot : ∀ l, R.table (ref l) = D.slot l
  step : ∀ l, rootKey (R.plus (ref l)) (R.minus (ref l)) = D.step l
  price : ∀ l, R.w (ref l) - 2 * J.q.loss (R.table (ref l)) ≤ D.toll l

theorem Tight.lookup (h : D.Tight S z) (ok : J.Ready r) (full : R.Full) :
    Nonempty (Index D S R) := by
  obtain ⟨w,hw⟩ := h.directions
  have one (l : ↥(D.active S)) : ∃ u, R.table u = D.slot l ∧
      rootKey (R.plus u) (R.minus u) = D.step l ∧
      R.w u - 2 * J.q.loss (R.table u) ≤ D.toll l := by
    obtain ⟨j,k,le⟩ := h.offered.single ok l
    obtain ⟨a,b,ne,q⟩ := root_of_unit (hw l).1 (mem_filter.mp l.property).2
    obtain ⟨u,same,v,ea,eb⟩ := full _ _ a b ne (k.trans q)
    refine ⟨u,same,by rw [ea,eb,q],?_⟩
    have weak (i : Fin J.s) (t : Fin (J.T i).size) (e : i = D.slot l) (v : t.val = j.val) :
        J.weight i t - 2 * J.q.loss i ≤ D.toll l := by
      subst i
      obtain rfl := Fin.ext v
      simp only [weight,toll,delta,contrib,k,add_sub_cancel_right]
      exact sub_le_sub (mul_le_mul_of_nonneg_left le ok.quoted.pos.le) le_rfl
    exact weak _ _ same v
  choose m hm using one
  exact ⟨m,fun l ↦ (hm l).1,fun l ↦ (hm l).2.1,fun l ↦ (hm l).2.2⟩

variable (p : Index D S R)

omit [AddCommGroup G] in
theorem Index.val (p : Index D S R) (l : ↥(D.active S)) :
    (R.dart (p.ref l)).val = D.delta l := by
  change Values R.dart (p.ref l) = _
  rw [← R.contrib_eq,contrib,R.key,p.step,p.slot]
  rfl

end Series

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
