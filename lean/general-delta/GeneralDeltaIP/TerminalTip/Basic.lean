import GeneralDeltaChallenges.TerminalTip
import GeneralDeltaIP.TerminalPivot.Basic
import GeneralDeltaIP.Binary.Metric

/-! # Projection along a tip fixes the complementary columns -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Tip

open Binary Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S X : Set K} {Q : Submodule (ZMod 2) K} {p : K →ₗ[ZMod 2] K} {c : K}

theorem map_insert (zero : p c = 0) (fix : ∀ x ∈ X, p x = x) :
    (lin (insert c X)).map p = lin X := by
  have eq : p '' X = X := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rwa [fix x hx]
    exact fun x hx ↦ ⟨x,hx,fix x hx⟩
  rw [lin, Submodule.map_span, Set.image_insert_eq, zero, Submodule.span_insert_zero, eq]

theorem map_whole (Q : Submodule (ZMod 2) K) (hc : c ∈ S) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) :
    (whole S Q).map p = whole (S \ {c}) (Q.map p) := by
  have eq : insert c (S \ {c}) = S := by
    ext x
    by_cases h : x = c <;> simp [h,hc]
  have col := map_insert zero fix
  rw [eq] at col
  rw [whole, Submodule.map_sup, col]
  rfl

theorem rank [Fintype K] (hc : c ∈ outside S Q) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) (ker : LinearMap.ker p ≤ lin {c}) :
    rk (whole (S \ {c}) (Q.map p)) + 1 = rk (whole S Q) := by
  have ne : c ≠ 0 := fun eq ↦ hc.2 (eq.symm ▸ Q.zero_mem)
  have eq : whole S Q ⊓ LinearMap.ker p = lin {c} := by
    refine le_antisymm (inf_le_right.trans ker) (Submodule.span_le.mpr ?_)
    exact Set.singleton_subset_iff.mpr ⟨Near.member hc.1, LinearMap.mem_ker.mpr zero⟩
  have dim := finrank_map_add_finrank_inf_ker (whole S Q) p
  rw [map_whole Q hc.1 zero fix, eq, lin, finrank_span_singleton ne] at dim
  exact dim

theorem strong [Fintype K] (hc : c ∈ S) (st : Strong S Q) (zero : p c = 0)
    (fix : ∀ x ∈ S \ {c}, p x = x) : Strong (S \ {c}) (Q.map p) := by
  intro X sub gap
  have cx : c ∈ S \ X := ⟨hc, fun h ↦ (sub h).2 rfl⟩
  have rest : (whole (S \ X) Q).map p = whole ((S \ {c}) \ X) (Q.map p) := by
    rw [map_whole Q cx zero (fun x hx ↦ fix x ⟨hx.1.1,hx.2⟩)]
    rw [show (S \ X) \ {c} = (S \ {c}) \ X by ext; simp; tauto]
  have proper : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    rw [eq, map_whole Q hc zero fix] at rest
    exact gap rest.symm
  have fixes : lin X ≤ LinearMap.ker (p - LinearMap.id) := by
    refine Submodule.span_le.mpr fun x hx ↦ LinearMap.mem_ker.mpr ?_
    exact sub_eq_zero.mpr (fix x (sub hx))
  refine (st X (sub.trans Set.sdiff_subset) proper).trans (Submodule.finrank_mono ?_)
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [← rest]
  exact ⟨x,hx.2,sub_eq_zero.mp (LinearMap.mem_ker.mp (fixes hx.1))⟩

end GroupOptimization.GeneralDeltaIP.Terminal.Tip
