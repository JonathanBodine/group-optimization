import GeneralDeltaChallenges.TerminalNeighbors
import GeneralDeltaIP.TerminalTranslate.Results
import GeneralDeltaIP.CellOrder.Parity

/-! # The boundary of a cut is supported on its common vertices -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Function Relations

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {M V : Type} {S X : Set K} {Q : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {x : K}

theorem support_lin {f : K →ₗ[ZMod 2] Bits V} (hx : x ∈ lin X) :
    support (f x) ⊆ covered X f := by
  intro v hv
  by_contra miss
  let read : K →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj v).comp f
  have sub : lin X ≤ LinearMap.ker read := by
    apply Submodule.span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ miss ⟨y,hy,ne⟩)
  exact hv (LinearMap.mem_ker.mp (sub hx))

private theorem support_side (d : Sketch S Q t h) (hx : x ∈ whole X Q) :
    support (h x) ⊆ covered X h ∪ roots M V := by
  obtain ⟨q,hq,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,d.acts q hq]
  rintro (i|v) hi
  · exact .inr ⟨i,rfl⟩
  refine .inl (support_lin hy ?_)
  change 0 + h y (.inr v) ≠ 0 at hi
  rwa [zero_add] at hi

theorem support_whole (d : Sketch S Q t h) (hx : x ∈ whole S Q) :
    support (h x) ⊆ covered S h ∪ roots M V :=
  support_side d hx

theorem boundarySupport : BoundarySupport := by
  intro K _ _ _ M V _ _ S Q t h d X sub Z cover
  let B := boundary X (S \ X) Q
  have inj : Injective (h.domRestrict B) := by
    have le : B ≤ whole S Q := inf_le_left.trans ((Submodule.span_mono sub).trans le_sup_right)
    exact fun x y eq ↦ Subtype.ext (d.inj (le x.property) (le y.property) eq)
  have rank := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at rank
  have supp : Pair.Supported (B.map h) Z := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.subset_inter (support_lin hx.1) (support_side d hx.2)).trans cover
  have ev : lin X ≤ (even (M ⊕ V)).comap h :=
    Submodule.span_le.mpr fun y hy ↦ (d.edges y (sub hy)).mem_even
  change finrank (ZMod 2) B ≤ _
  rw [← rank,← Nat.card_coe_set_eq]
  apply supp.finrank_even_le
  rintro _ ⟨x,hx,rfl⟩
  have eq : parity Set.univ (h x) = 0 := LinearMap.mem_ker.mp (ev hx.1)
  simpa [parity] using eq

theorem neighbors : Neighbors := by
  intro K _ _ _ M V _ _ S Q t h d strong U sub ne
  let X := incident S h U
  have xs : X ⊆ S := fun _ hx ↦ hx.1
  have exclude (u) (hu : u ∈ U) : u ∉ covered (S \ X) h ∪ roots M V := by
    rintro (⟨x,hx,hit⟩ | root)
    · exact hx.2 ⟨hx.1,u,hu,hit⟩
    exact (sub hu).2 root
  have proper : whole (S \ X) Q ≠ whole S Q := by
    intro eq
    obtain ⟨u,hu⟩ := ne
    obtain ⟨x,hx,hit⟩ := (sub hu).1
    have mem : x ∈ whole (S \ X) Q := by
      rw [eq]
      exact Submodule.mem_sup_right (Submodule.subset_span hx)
    exact exclude u hu (support_side d mem hit)
  have bound := boundarySupport S Q t h d X xs (gate S h U)
    (fun u hu ↦ ⟨hu.1, fun hit ↦ exclude u hit hu.2⟩)
  have low : 3 ≤ rk (boundary X (S \ X) Q) := strong X xs proper
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
