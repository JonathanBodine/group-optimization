import GeneralDeltaChallenges.TerminalTriple
import GeneralDeltaIP.TerminalDelete.Basic

/-! # Rank estimates for restoring three outside points -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.TriangleWeak

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {S U V : Set K} {Q H A : Submodule (ZMod 2) K}

theorem total (tr : Triple S Q H) : whole (replaceThree S H) Q = H := by
  refine le_antisymm (sup_le tr.public_le (Submodule.span_le.mpr ?_)) ?_
  · rintro _ (h | h) <;> exact h.2
  exact tr.span.ge.trans (sup_le_sup le_rfl (Submodule.span_mono Set.subset_union_left))

theorem side (fail : Fails (replaceThree S H) Q U V) :
    rim S H ≤ lin U ∨ rim S H ≤ whole V Q := by
  have cover (x) (hx : x ∈ rim S H) : x ∈ lin U ∨ x ∈ whole V Q := by
    by_cases hu : x ∈ U
    · exact .inl (Submodule.subset_span hu)
    have hv : x ∈ V := by rw [fail.rest]; exact ⟨.inr hx, hu⟩
    exact .inr (Submodule.mem_sup_right (Submodule.subset_span hv))
  by_cases left : rim S H ≤ lin U
  · exact .inl left
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (rim S H : Set K) ⊆ (lin U : Set K) from left)
  have vx := (cover x hx).resolve_left nx
  right
  intro y hy
  rcases cover y hy with uy | vy
  · rcases cover _ ((rim S H).add_mem hx hy) with uxy | vxy
    · exact (nx (((lin U).add_mem_iff_left uy).mp uxy)).elim
    exact ((whole V Q).add_mem_iff_right vx).mp vxy
  exact vy

theorem restrict {x : K} (incl : rim S H ≤ A) (le : A ≤ H)
    (hx : x ∈ H) (mem : x ∈ lin (outside S H) ⊔ A) : x ∈ A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp mem
  exact A.add_mem (incl ⟨ha,(H.add_mem_iff_left (le hb)).mp hx⟩) hb

variable [Fintype K]

theorem mono {B : Submodule (ZMod 2) K} (h : A ≤ B) : rk A ≤ rk B :=
  Submodule.finrank_mono h

theorem extra (tr : Triple S Q H) (incl : rim S H ≤ A) :
    rk (lin (outside S H) ⊔ A) ≤ rk A + 1 := by
  have sub : rim S H ≤ lin (outside S H) ⊓ A := le_inf inf_le_left incl
  have bound := mono sub
  have plane := tr.plane
  have rank := tr.rank
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (lin (outside S H)) A
  unfold rk at *
  omega

theorem gap (tr : Triple S Q H) (fail : Fails (replaceThree S H) Q U V) :
    whole V Q ≤ H ∧ rk (whole V Q) < rk H := by
  have sub : V ⊆ replaceThree S H := by rw [fail.rest]; exact Set.sdiff_subset
  have le : whole V Q ≤ H := (show whole V Q ≤ whole (replaceThree S H) Q from
    sup_le_sup le_rfl (Submodule.span_mono sub)).trans (total tr).le
  refine ⟨le, lt_of_not_ge fun h ↦ fail.gap ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le le h).trans (total tr).symm

end GroupOptimization.GeneralDeltaIP.Terminal.TriangleWeak
